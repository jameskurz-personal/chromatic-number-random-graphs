module

public import ChiGnpE2E.V3Assemble
public import ChiGnpE2E.V3FirstUpperBound
public import ChiGnpE2E.V3FarNumerics
public import ChiGnpE2E.V3FiberLower
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Tools for the conditional second-moment test

The best number of removed sets, the first moment from below, mask counts,
and the geometry of cores. The test itself is in `V3UpperTestMain`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- Choosing the best number of removed sets. -/
theorem v3_best_count {α : Type*} [DecidableEq α] (F : Finset α) (f : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h1 : 1 ≤ F.card → f 0 - K ≤ f 1) :
    ∃ r ≤ F.card, (1 ≤ F.card → 1 ≤ r) ∧
      ∑ S ∈ F.powerset, Real.exp (f S.card) ≤ (F.card + 1) * Real.exp K * ((F.card.choose r : ℝ) * Real.exp (f r)) := by
  have hsum : ∑ S ∈ F.powerset, Real.exp (f S.card) = ∑ r ∈ range (F.card + 1), (F.card.choose r : ℝ) * Real.exp (f r) := by
    rw [sum_powerset_apply_card (fun r => Real.exp (f r))]
    exact sum_congr rfl fun r _ => nsmul_eq_mul _ _
  obtain ⟨r, hr, hmax⟩ := exists_max_image (range (F.card + 1)) (fun r => (F.card.choose r : ℝ) * Real.exp (f r)) ⟨0, by simp⟩
  have hbound : ∑ S ∈ F.powerset, Real.exp (f S.card) ≤ (F.card + 1) * ((F.card.choose r : ℝ) * Real.exp (f r)) := by
    rw [hsum]
    refine (sum_le_card_nsmul _ _ _ hmax).trans_eq ?_
    rw [card_range, nsmul_eq_mul]; push_cast; ring
  have hKe := Real.one_le_exp hK
  have hrF : r ≤ F.card := Nat.lt_succ_iff.mp (mem_range.mp hr)
  by_cases h : 1 ≤ F.card ∧ r = 0
  · obtain ⟨hF, rfl⟩ := h
    refine ⟨1, hF, fun _ => le_rfl, hbound.trans ?_⟩
    rw [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : Real.exp (f 0) ≤ Real.exp K * Real.exp (f 1) := by
      rw [← Real.exp_add, Real.exp_le_exp]; linarith only [h1 hF]
    have h3 : (1 : ℝ) ≤ F.card := by exact_mod_cast hF
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ Real.exp K * Real.exp (f 1) by positivity)
    linarith only [h2, h4]
  · refine ⟨r, hrF, fun hF => ?_, hbound.trans ?_⟩
    · by_contra h2; exact h ⟨hF, by omega⟩
    · have h3 := mul_le_mul_of_nonneg_right hKe (show 0 ≤ ((F.card : ℝ) + 1) * ((F.card.choose r : ℝ) * Real.exp (f r)) by positivity)
      linarith only [h3]

/-- Final arithmetic of the second-moment test. -/
theorem v3_second_final {e δ Tot KN B E C₀ C₁ X S W D R : ℝ} (he0 : 0 < e) (heδ : 40 * e ≤ δ) (he1 : e ≤ 1 / 40)
    (hTot : 0 < Tot) (hC₁ : 0 < C₁) (hX : 0 < X) (hD0 : 0 ≤ D)
    (hB : B = 1 + e) (hKN : (1 - e) * KN ≤ Tot) (hE : E * (C₀ / C₁) ≤ e * Tot)
    (hS : S ≤ C₀ * ((1 + e) * X)) (hW : Tot * C₁ * ((1 - e) * X) ≤ W)
    (hD : D * C₀ ≤ C₁ ^ 2 * R * ((1 + e) * X)) (hR : R ≤ Tot * (KN * B + E * (C₀ / C₁))) :
    S * D ≤ (1 + δ) * W ^ 2 := by
  have h1 : KN ≤ Tot * (1 + 2 * e) := by
    have h2 : (1 - e) * KN ≤ (1 - e) * (Tot * (1 + 2 * e)) := by
      refine hKN.trans ?_
      have h3 : 1 ≤ (1 - e) * (1 + 2 * e) := by nlinarith only [he0, he1]
      have := mul_le_mul_of_nonneg_left h3 hTot.le
      linarith only [this]
    exact le_of_mul_le_mul_left h2 (by linarith only [he1])
  have h2 : R ≤ Tot ^ 2 * (1 + 5 * e) := by
    have h3 : KN * B ≤ Tot * (1 + 2 * e) * (1 + e) := by
      rw [hB]; exact mul_le_mul_of_nonneg_right h1 (by linarith only [he0])
    have h4 : KN * B + E * (C₀ / C₁) ≤ Tot * (1 + 5 * e) := by
      have h5 : (1 + 2 * e) * (1 + e) + e ≤ 1 + 5 * e := by nlinarith only [he0, he1]
      have h6 := mul_le_mul_of_nonneg_left h5 hTot.le
      linarith only [h3, h6, hE]
    refine hR.trans ((mul_le_mul_of_nonneg_left h4 hTot.le).trans_eq (by ring))
  have h3 : S * D ≤ (1 + e) * X * (C₁ ^ 2 * (Tot ^ 2 * (1 + 5 * e)) * ((1 + e) * X)) := by
    have h4 := mul_le_mul_of_nonneg_right hS hD0
    have h5 := mul_le_mul_of_nonneg_left hD (show 0 ≤ (1 + e) * X by positivity)
    have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1 + e) * X * C₁ ^ 2 * ((1 + e) * X) by positivity)
    linarith only [h4, h5, h6]
  have h7 : 0 ≤ Tot * C₁ * ((1 - e) * X) := by
    have : 0 < 1 - e := by linarith only [he1]
    positivity
  have h8 := pow_le_pow_left₀ h7 hW 2
  have h9 : (1 + e) ^ 2 * (1 + 5 * e) ≤ (1 + δ) * (1 - e) ^ 2 := by
    have h10 : (1 + 40 * e) * (1 - e) ^ 2 ≤ (1 + δ) * (1 - e) ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [heδ]) (sq_nonneg _)
    refine le_trans ?_ h10
    nlinarith only [he0, he1, mul_pos he0 he0, mul_pos he0 (mul_pos he0 he0)]
  have h10 := mul_le_mul_of_nonneg_right h9 (show 0 ≤ (Tot * C₁ * X) ^ 2 by positivity)
  have h11 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 1 + δ by linarith only [he0, heδ])
  linarith only [h3, h10, h11]

/-- Lower bound for the expected number of colourings with a saddle profile. -/
theorem v3_first_lower {ε : ℝ} (hε : 0 < ε) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p → ∀ U M : ℕ, V3Dens n p U M →
    ∀ A₀ : ℕ, A₀ = v3ACut n p ∨ A₀ = v3ACut n p - 1 →
    ∀ X : Finset (Fin n), (n : ℝ) - Real.sqrt n / 2 ≤ X.card → ∀ l (b : Fin l → ℕ), V3Prof n p A₀ X.card l b → 1 ≤ l →
    |(X.card : ℝ) / l - v3S0 n p| ≤ 1 →
    (profileStabilizer b).card * Real.exp (v3SInt A₀ (v3q p) X.card l - v3J0 n p - ε * v3D n p) ≤
      (v3PC X b).card * (((U - ∑ i, (b i).choose 2).choose M : ℝ) / (U.choose M : ℝ)) := by
  obtain ⟨Λ₀, h0, hJ⟩ := v3_J0_compare (show 0 < ε / 2 by positivity)
  obtain ⟨Λ₁, _, hΛ₁⟩ := v3_poly_exp 4 100 (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨max Λ₀ (max Λ₁ (100 / ε)), h0.trans (le_max_left _ _), fun n p h U M hU A₀ hA X hX l b hb hl hs => ?_⟩
  have hP := hΛ₁ _ (((le_max_left _ _).trans (le_max_right _ _)).trans h.big)
  have hLε : 100 / ε ≤ v3L n := ((le_max_right _ _).trans (le_max_right _ _)).trans h.big
  rw [div_le_iff₀ hε] at hLε
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have hq0 := h.q0
  have hsq : Real.sqrt n = Real.exp (1 / 2 * v3L n) := by
    conv_lhs => rw [h.nexp, ← Real.exp_half]
    congr 1; ring
  rw [← hsq] at hP
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hpow : ∀ i j : ℕ, i ≤ j → v3L n ^ i ≤ v3L n ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hL4]) hij
  have hl0 : 0 < (l : ℝ) := by positivity
  have hXn : (X.card : ℝ) ≤ n := by
    have := card_le_univ X; rw [Fintype.card_fin] at this; exact_mod_cast this
  obtain ⟨u1, u2⟩ := abs_le.mp hs
  set v := X.card
  have hsum : ∑ i, (b i : ℝ) = v := by exact_mod_cast hb.sum
  set G := ∑ i, (b i).choose 2 with hG
  have hsn : v3S0 n p * Real.sqrt n ≤ n := by
    have h1 := mul_le_mul_of_nonneg_right (h.s2.trans (show 2 * v3L n ^ 2 ≤ Real.sqrt n by
      linarith only [hP, hpow 2 4 (by norm_num), show 0 ≤ v3L n ^ 4 by positivity])) hsq0.le
    rwa [hss] at h1
  have hGlow : (n : ℝ) * (v3S0 n p - 4) / 2 ≤ G := by
    have h1 : (v : ℝ) * ((v : ℝ) / l - 1) / 2 ≤ G := by
      have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin l))) (f := fun i => (b i : ℝ))
      rw [hsum, card_univ, Fintype.card_fin] at h2
      rw [hG]; push_cast; simp_rw [choose_two_cast]
      rw [← sum_div]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have h3 : ∑ i, (b i : ℝ) * ((b i : ℝ) - 1) = ∑ i, (b i : ℝ) ^ 2 - v := by
        rw [← hsum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
      have h4 : (v : ℝ) * (v / l) ≤ ∑ i, (b i : ℝ) ^ 2 := by rw [← mul_div_assoc, div_le_iff₀ hl0]; linarith only [h2]
      rw [h3]; linarith only [h4]
    refine le_trans ?_ h1
    have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
    have h2 := mul_le_mul_of_nonneg_left (show v3S0 n p - 2 ≤ (v : ℝ) / l - 1 by linarith only [u1]) hv0
    have hs2 : 2 ≤ v3S0 n p := by nlinarith only [h.s1, hL4]
    have h3 := mul_le_mul_of_nonneg_right hX (show 0 ≤ v3S0 n p - 2 by linarith only [hs2])
    linarith only [h2, h3, hsn, hsq0, hn]
  have hGup : (G : ℝ) ≤ n * (v3S0 n p + 4 * v3L n) / 2 := by
    have hAa : (A₀ : ℝ) ≤ v3ACut n p := by rcases hA with rfl | rfl; exacts [le_rfl, by exact_mod_cast Nat.sub_le _ _]
    have h1 : ∀ i, ((b i).choose 2 : ℝ) ≤ b i * (((A₀ : ℝ) - 1) / 2) := by
      intro i
      rw [choose_two_cast, mul_div_assoc]
      have h3 : (b i : ℝ) ≤ A₀ := by exact_mod_cast hb.hi i
      exact mul_le_mul_of_nonneg_left (by linarith only [h3]) (Nat.cast_nonneg _)
    have h2 : (G : ℝ) ≤ v * (((A₀ : ℝ) - 1) / 2) := by
      rw [hG]; push_cast
      refine (sum_le_sum fun i _ => h1 i).trans_eq ?_
      rw [← sum_mul, hsum]
    have hA1 : (0 : ℝ) ≤ (A₀ : ℝ) - 1 := by
      have : 1 ≤ A₀ := by have := h.a100; rcases hA with rfl | rfl <;> omega
      have : (1 : ℝ) ≤ A₀ := by exact_mod_cast this
      linarith only [this]
    have h3 := mul_le_mul hXn (show ((A₀ : ℝ) - 1) / 2 ≤ (v3S0 n p + 4 * v3L n) / 2 by linarith only [hAa, h.a2, h.H2, hL4]) (by linarith only [hA1]) hn.le
    linarith only [h2, h3]
  have hr := (hJ n p (h.mono (le_max_left _ _)) U M hU G hGlow hGup).1
  let i₀ : Fin l := ⟨0, hl⟩
  have hNb : ((v3PC X b).card : ℝ) * ∏ i, ((b i).factorial : ℝ) = v.factorial := by exact_mod_cast v3PC_card_mul X i₀ b hb.sum
  have hprod : (0 : ℝ) < ∏ i, ((b i).factorial : ℝ) := prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hN0 : (0 : ℝ) < (v3PC X b).card := by
    have h1 : (0 : ℝ) < v.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [← hNb] at h1; exact pos_of_mul_pos_left h1 hprod.le
  have hstab : (0 : ℝ) < (profileStabilizer b).card := by
    have : Equiv.refl (Fin l) ∈ profileStabilizer b := mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨_, this⟩)
  have hent := hb.ent
  have hlogN : Real.log ((v3PC X b).card : ℝ) = Real.log (v.factorial : ℝ) - ∑ i, Real.log ((b i).factorial : ℝ) := by
    rw [← hNb, Real.log_mul hN0.ne' hprod.ne', Real.log_prod (fun i _ => (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne')]; ring
  have h10 : 10 * v3L n ^ 2 ≤ ε / 2 * v3D n p := by
    have h1 := mul_le_mul_of_nonneg_left h.D1 hε.le
    have h2 := mul_le_mul_of_nonneg_right hLε (sq_nonneg (v3L n))
    linarith only [h1, h2, sq_nonneg (v3L n), show v3L n * ε * v3L n ^ 2 = ε * v3L n ^ 3 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr hN0.le)
  rw [← Real.exp_log hstab, ← Real.exp_log hN0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hlogN]
  linarith only [hent, h10]

/-- Mask counts as counts of edge sets with a conditional probability. -/
theorem v3_mask_count {n a M : ℕ} {F : Finset (Finset (Fin n))} (hF : F ⊆ univ.powersetCard a) (B : Finset (Sym2 (Fin n))) :
    v3MaskCount ((graphsWithEdges n M).filter (fun G => v3Family G a = F)) B =
      ((edgePairs n \ (F.biUnion indepEdges ∪ B)).card.choose M : ℝ) *
        fixedCardProb (edgePairs n \ (F.biUnion indepEdges ∪ B)) M (v3Hit n a F) := v3_mask_formula hF B

theorem v3_mask_empty {n : ℕ} (S : Finset (SimpleGraph (Fin n))) : v3MaskCount S ∅ = S.card := by
  unfold v3MaskCount; simp

/-- The log of the removal ratio is at least `-5 ln n`. -/
theorem v3_log_rho_ge : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p → v3Mu n p (v3ACut n p) ≤ Real.sqrt n → ∀ k : ℕ, 0 < k →
    |(n : ℝ) / k - v3S0 n p| ≤ 2 → -(5 * v3L n) ≤ Real.log (v3TildeRhoInt n p k) := by
  obtain ⟨Λ, h1, hwin⟩ := v3_window_pi (show (0 : ℝ) < 1 by norm_num) le_rfl
  refine ⟨Λ, h1, fun n p h hμ k hk hs => ?_⟩
  obtain ⟨hs0, hsH, hA1, _, _, hπ⟩ := hwin n p h (v3ACut n p - 1) (Or.inr rfl) _ hs
  have hL := h.L0
  have hL4 := h.L4
  have hH0 := h.H0
  have hq0 := h.q0
  have hn := h.n0
  have hmu := h.mu0
  have hk0 : 0 < (k : ℝ) := by positivity
  obtain ⟨hν, _⟩ := v3SaddleNu_spec hA1 (v3q p) hs0 (by linarith only [hsH, hH0])
  have hπ0 : 0 < v3PiExtrap (v3ACut n p - 1) (v3q p) ((n : ℝ) / k) (v3ACut n p) := div_pos (tiltedWeight_pos hν _ _) (tiltedZ_pos _ hν _)
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  set s := (n : ℝ) / k
  set a := v3ACut n p
  have h2 := (abs_le.mp (hπ a (by rw [abs_le]; constructor <;> linarith only [h.a1, h.a2, hs1, hs2, h.H2, hL4, hH0]))).1
  have h3 : Real.log (2 * Real.pi / v3q p) ≤ v3L n := by
    have h4 : 2 * Real.pi / v3q p ≤ 8 * v3L n := by
      rw [div_le_iff₀ hq0]; have := Real.pi_lt_four; linarith only [this, h.q1]
    refine (Real.log_le_log (by positivity) h4).trans ?_
    have h5 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (8 * v3L n) by positivity)
    have h6 : Real.log (8 * v3L n) = 2 * Real.log (Real.sqrt (8 * v3L n)) := by rw [Real.log_sqrt (by positivity)]; ring
    have h7 : Real.sqrt (8 * v3L n) ≤ v3L n / 2 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hL4]
    linarith only [h5, h6, h7]
  have h4 : ((a : ℝ) - s) ^ 2 ≤ (2 * v3H p + 6) ^ 2 := by
    refine pow_le_pow_left₀ (by linarith only [h.a1, hs2, h.H1, hL4]) (by linarith only [h.a2, hs1]) 2
  have h5 : (v3q p + 1 / s) / 2 * ((a : ℝ) - s) ^ 2 ≤ 2 * v3H p + 50 := by
    have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (v3q p + 1 / s) / 2 by positivity)
    refine h6.trans ?_
    have h7 : v3q p / 2 * (2 * v3H p + 6) ^ 2 = 2 * v3H p + 12 + 18 * v3q p := by linear_combination (2 * v3H p + 12) * h.qH
    have h8 : 1 / s / 2 * (2 * v3H p + 6) ^ 2 ≤ 20 := by
      have h9 : (2 * v3H p + 6) ^ 2 ≤ (3 * v3L n) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [h.H2, hL4]) 2
      have h10 : v3L n ^ 2 ≤ 4 * s := by nlinarith only [h.s1, hs1, hL4]
      have h11 : 1 / s / 2 ≤ 2 / v3L n ^ 2 := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [h10]
      refine (mul_le_mul h11 h9 (sq_nonneg _) (by positivity)).trans ?_
      have h12 : 2 / v3L n ^ 2 * (3 * v3L n) ^ 2 = 18 := by field_simp; norm_num
      rw [h12]; norm_num
    linarith only [h7, h8, h.q_small, show (v3q p + 1 / s) / 2 * (2 * v3H p + 6) ^ 2 = v3q p / 2 * (2 * v3H p + 6) ^ 2 + 1 / s / 2 * (2 * v3H p + 6) ^ 2 by ring]
  have h6 : Real.log (v3Mu n p a) ≤ v3L n := by
    refine Real.log_le_log hmu (hμ.trans ?_)
    rw [Real.sqrt_le_left hn.le]
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by have := h.n2; omega : 1 ≤ n)
    nlinarith only [this]
  have h7 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  change _ ≤ Real.log (k * v3PiExtrap (a - 1) (v3q p) s a / v3Mu n p a)
  rw [Real.log_div (mul_pos hk0 hπ0).ne' hmu.ne', Real.log_mul hk0.ne' hπ0.ne']
  linarith only [h2, h3, h5, h6, h7, h.H2, hL4, show -((v3q p + 1 / s) / 2) * ((a : ℝ) - s) ^ 2 = -((v3q p + 1 / s) / 2 * ((a : ℝ) - s) ^ 2) by ring]

/-- Cores of two removed families are band points. -/
theorem v3_core_point {n a r v l U M I : ℕ} {p : ℝ} (hn2 : 2 ≤ n) (ha : 2 ≤ a) {F : Finset (Finset (Fin n))} (hI : F.card = I)
    (hF : ∀ L ∈ F, L.card = a) (hd : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id)
    (hL1 : 1 ≤ v3L n) (haI : (a * I : ℝ) ≤ Real.sqrt n / 100) (hr1 : 1 ≤ I → 1 ≤ r) (hv : v = n - a * r) (hl : 1 ≤ l)
    (hU : (U : ℕ) + a.choose 2 * I = n.choose 2) (hU1 : (n : ℝ) ^ 2 / 5 ≤ U) (hUM : 2 * M ≤ U)
    (hdens : |(M : ℝ) / U - p| ≤ v3L n / n) (hband : |(v : ℝ) / l - v3S0 n p| ≤ 1 / 2)
    {S₁ S₂ : Finset (Finset (Fin n))} (h₁ : S₁ ∈ F.powersetCard r) (h₂ : S₂ ∈ F.powersetCard r) :
    V3CorePt n p v l (v3Rest S₁ ∩ v3Rest S₂).card U M := by
  obtain ⟨hs1, hc1⟩ := mem_powersetCard.mp h₁
  obtain ⟨hs2, hc2⟩ := mem_powersetCard.mp h₂
  have hn0 : (0 : ℝ) < n := by positivity
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hinter : v3Rest S₁ ∩ v3Rest S₂ = v3Rest (S₁ ∪ S₂) := by
    ext x; simp only [mem_inter, mem_v3Rest, mem_union]
    exact ⟨fun h L hL => hL.elim (h.1 L) (h.2 L), fun h => ⟨fun L hL => h L (Or.inl hL), fun L hL => h L (Or.inr hL)⟩⟩
  have hsub : S₁ ∪ S₂ ⊆ F := union_subset hs1 hs2
  have hcard := v3Rest_card hsub hF hd
  rw [hinter, hcard]
  set w := (S₁ ∪ S₂).card
  have hrw : r ≤ w := hc1 ▸ card_le_card subset_union_left
  have hwI : w ≤ I := hI ▸ card_le_card hsub
  have haw : (a * w : ℝ) ≤ Real.sqrt n / 100 := le_trans (by exact_mod_cast Nat.mul_le_mul_left a hwI) haI
  have hsn : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_left hn0.le]; nlinarith only [show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)]
  have hawn : a * w ≤ n := by
    have : ((a * w : ℕ) : ℝ) ≤ n := by push_cast; linarith only [haw, hsn, hn0]
    exact_mod_cast this
  have hrwm : a * r ≤ a * w := Nat.mul_le_mul_left a hrw
  refine { l1 := hl, vn := by omega, vv := by omega, gap := ?_, band := hband, U1 := hU1, U2 := ?_, Uv := ?_, UM := hUM, dens := hdens }
  · rw [Nat.cast_sub hawn]; push_cast
    have h1 : Real.sqrt n * 1 ≤ Real.sqrt n * v3L n ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) hsq0.le
    linarith only [h1, haw, hsq0]
  · have h1 := (v3_choose_two_bounds hn2).2
    have h2 : (U : ℝ) ≤ n.choose 2 := by exact_mod_cast (by omega : U ≤ n.choose 2)
    linarith only [h1, h2]
  · rcases Nat.eq_zero_or_pos I with h0 | hpos
    · have hw0 : w = 0 := by omega
      have hUe : U = n.choose 2 := by rw [h0] at hU; simpa using hU
      rw [hw0, Nat.mul_zero, Nat.sub_zero, hUe]
    · have hw1 : 1 ≤ w := (hr1 hpos).trans hrw
      have h1 : (n - a * w).choose 2 ≤ (n - a).choose 2 := Nat.choose_le_choose 2 (by have := Nat.mul_le_mul_left a hw1; omega)
      refine h1.trans ?_
      have han : a ≤ n := by have := Nat.mul_le_mul_left a hw1; omega
      have h2 : ((n - a).choose 2 : ℝ) ≤ U := by
        have h3 : (U : ℝ) = n.choose 2 - a.choose 2 * I := by
          have : ((U + a.choose 2 * I : ℕ) : ℝ) = n.choose 2 := by exact_mod_cast hU
          push_cast at this; linarith only [this]
        rw [h3, choose_two_cast, choose_two_cast, choose_two_cast, Nat.cast_sub han]
        have ha0 : (2 : ℝ) ≤ a := by exact_mod_cast ha
        have h4 : (a : ℝ) * I ≤ n / 100 := haI.trans (div_le_div_of_nonneg_right hsn (by norm_num))
        have h5 : (a : ℝ) ≤ n / 100 := by
          have h6 : (1 : ℝ) ≤ I := by exact_mod_cast hpos
          have h7 := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ a by linarith only [ha0])
          linarith only [h4, h7]
        have h6 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ a by linarith only [ha0])
        have h7 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ a by linarith only [ha0])
        have h8 : (0 : ℝ) ≤ a * I := by positivity
        have h9 : (0 : ℝ) < a * n := by positivity
        have h10 := mul_le_mul_of_nonneg_right ha0 hn0.le
        nlinarith only [h6, h7, h8, h9, h10]
      exact_mod_cast h2

end ChiGnpE2E
