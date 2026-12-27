module

public import ChiGnpE2E.V3UpperTest
import Mathlib.Tactic

/-!
# The conditional second-moment test, main statement

For every small disjoint family `F` whose potential at `j` is at least `η D`,
a set of colourings with `j` colours passes the second-moment test on the
fibre of graphs with family `F`. The pairs with different removed vertices
are handled by `v3_pair_sum`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- The expected number of colourings beats the nearly equal pairs. -/
theorem v3_beats_near {e η L stab Q₀ J D K N C₀ C₁ Tot I w W45 : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 40) (hη1 : η ≤ 1)
    (hL6 : 10 ^ 6 ≤ L) (hLη : 10 ^ 6 ≤ L * (η * e)) (hstab : 0 < stab) (hK : 0 ≤ K) (hN : 0 ≤ N) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hI : I + 1 ≤ Real.exp L) (hw3 : w ≤ 3) (hW45 : W45 ≤ 135 * L ^ 2)
    (hKN : (1 - e) * (K * N) ≤ Tot) (hηD : 10 ^ 5 * L ^ 2 ≤ η * D)
    (hfirst : stab * Real.exp (Q₀ - J - η / 4 * D) ≤ N * (C₁ / C₀))
    (hpot : Real.exp (η * D + J) ≤ (I + 1) * Real.exp (6 * L) * (K * Real.exp Q₀)) :
    stab * Real.exp W45 * w * (C₀ / C₁) ≤ e * Tot := by
  have hL : 0 < L := by linarith only [hL6]
  have h1e : 0 < 1 - e := by linarith only [he1]
  have h7 : Real.exp (3 / 4 * (η * D)) ≤ Real.exp (7 * L) * (K * Real.exp (Q₀ - J - η / 4 * D)) := by
    have h8 := mul_le_mul_of_nonneg_right (hpot.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hI (Real.exp_pos _).le)
      (by positivity))) (Real.exp_pos (-J - η / 4 * D)).le
    rw [← Real.exp_add] at h8
    have e1 : η * D + J + (-J - η / 4 * D) = 3 / 4 * (η * D) := by ring
    have e2 : Real.exp L * Real.exp (6 * L) * (K * Real.exp Q₀) * Real.exp (-J - η / 4 * D) = Real.exp (7 * L) * (K * Real.exp (Q₀ - J - η / 4 * D)) := by
      have e3 : Real.exp (7 * L) = Real.exp L * Real.exp (6 * L) := by rw [← Real.exp_add]; congr 1; ring
      have e4 : Real.exp (Q₀ - J - η / 4 * D) = Real.exp Q₀ * Real.exp (-J - η / 4 * D) := by rw [← Real.exp_add]; congr 1; ring
      rw [e3, e4]; ring
    rwa [e1, e2] at h8
  have h10 : 6 / e * Real.exp W45 ≤ K * Real.exp (Q₀ - J - η / 4 * D) := by
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos (7 * L))
    have h11 : 6 / e ≤ Real.exp L := by
      rw [div_le_iff₀ he0]
      have h13 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp L) he0.le
      have h14 := mul_le_mul_of_nonneg_right hη1 (show 0 ≤ L * e by positivity)
      linarith only [h13, h14, hLη, he0]
    have h12 : 6 / e * Real.exp W45 * Real.exp (7 * L) ≤ Real.exp (3 / 4 * (η * D)) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h11 (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h14 := mul_le_mul_of_nonneg_right hL6 hL.le
      linarith only [h14, hηD, hW45, sq_nonneg L, hL, show L * L = L ^ 2 by ring]
    linarith only [h12, h7]
  have h11 := mul_le_mul_of_nonneg_left h10 hstab.le
  have h12 := mul_le_mul_of_nonneg_left hfirst hK
  have h13 : 6 * (stab * Real.exp W45) ≤ e * (K * (N * (C₁ / C₀))) := by
    have h14 := mul_le_mul_of_nonneg_left (h11.trans ((le_of_eq (by ring)).trans h12)) he0.le
    refine le_trans (le_of_eq ?_) h14
    field_simp
  have h15 := mul_le_mul_of_nonneg_right h13 (show 0 ≤ C₀ / C₁ by positivity)
  have h16 : e * (K * (N * (C₁ / C₀))) * (C₀ / C₁) = e * (K * N) := by field_simp
  rw [h16] at h15
  have h17 := mul_le_mul_of_nonneg_left hw3 (show 0 ≤ stab * Real.exp W45 * (C₀ / C₁) by positivity)
  have h18 := mul_le_mul_of_nonneg_left hKN he0.le
  have h19 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - e by linarith only [he1]) (show 0 ≤ e * (K * N) by positivity)
  linarith only [h15, h17, h18, h19]

/-- Mask sums over an assembled set. -/
theorem v3_test_masks {n a r l M G : ℕ} {e X : ℝ} {F : Finset (Finset (Fin n))} (hF : F ⊆ univ.powersetCard a)
    (A : Finset (Finset (Fin n)) → Finset (Fin n → Option (Fin l)))
    (hpmG : ∀ S ∈ F.powersetCard r, ∀ g ∈ A S, (v3PMono g).card = G)
    (hpmd : ∀ S ∈ F.powersetCard r, ∀ g ∈ A S, Disjoint (v3PMono g) (F.biUnion indepEdges))
    (hG : M + (G + G) ≤ (edgePairs n \ F.biUnion indepEdges).card)
    (hlow : ∀ S ∈ F.powersetCard r, ∀ g ∈ A S, (1 - e) * X ≤
      fixedCardProb (edgePairs n \ (F.biUnion indepEdges ∪ v3PMono g)) M (v3Hit n a F))
    (hup : ∀ S₁ ∈ F.powersetCard r, ∀ g₁ ∈ A S₁, ∀ S₂ ∈ F.powersetCard r, ∀ g₂ ∈ A S₂,
      fixedCardProb (edgePairs n \ (F.biUnion indepEdges ∪ (v3PMono g₁ ∪ v3PMono g₂))) M (v3Hit n a F) ≤ (1 + e) * X)
    {m : ℕ} (𝒜 : Finset (Fin n → Fin m)) (h𝒜 : ∀ Φ : Finset (Sym2 (Fin n)) → ℝ,
      ∑ f ∈ 𝒜, Φ (monoEdges f) = ∑ S ∈ F.powersetCard r, ∑ g ∈ A S, Φ (S.biUnion indepEdges ∪ v3PMono g)) :
    let U := (edgePairs n \ F.biUnion indepEdges).card
    let Sf := (graphsWithEdges n M).filter (fun G' => v3Family G' a = F)
    (∑ S ∈ F.powersetCard r, ((A S).card : ℝ)) * ((U - G).choose M : ℝ) * ((1 - e) * X) ≤ ∑ f ∈ 𝒜, v3MaskCount Sf (monoEdges f) ∧
    (∑ f ∈ 𝒜, ∑ g ∈ 𝒜, v3MaskCount Sf (monoEdges f ∪ monoEdges g)) * (U.choose M : ℝ) ≤ ((U - G).choose M : ℝ) ^ 2 *
      (∑ S₁ ∈ F.powersetCard r, ∑ g₁ ∈ A S₁, ∑ S₂ ∈ F.powersetCard r, ∑ g₂ ∈ A S₂, v3PairRatio U M G G (v3PMono g₁ ∩ v3PMono g₂).card) * ((1 + e) * X) := by
  intro U Sf
  have hpmE : ∀ g : Fin n → Option (Fin l), v3PMono g ⊆ edgePairs n := v3PMono_subset
  have hlabS : ∀ S ∈ F.powersetCard r, S.biUnion indepEdges ⊆ F.biUnion indepEdges := fun S hS =>
    biUnion_subset_biUnion_of_subset_left _ (mem_powersetCard.mp hS).1
  have hC₁ : (0 : ℝ) < ((U - G).choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  constructor
  · rw [h𝒜 (fun m => v3MaskCount Sf m), sum_mul, sum_mul]
    refine sum_le_sum fun S hS => ?_
    have h2 : ∀ g ∈ A S, ((U - G).choose M : ℝ) * ((1 - e) * X) ≤ v3MaskCount Sf (S.biUnion indepEdges ∪ v3PMono g) := by
      intro g hg
      rw [v3_mask_count hF, ← union_assoc, union_eq_left.mpr (hlabS S hS)]
      have h3 : (edgePairs n \ (F.biUnion indepEdges ∪ v3PMono g)).card = U - G := by
        rw [← sdiff_sdiff_left, card_sdiff_of_subset (subset_sdiff.mpr ⟨hpmE g, hpmd S hS g hg⟩), hpmG S hS g hg]
      rw [h3]
      exact mul_le_mul_of_nonneg_left (hlow S hS g hg) hC₁.le
    have h3 := card_nsmul_le_sum (A S) _ _ h2
    rw [nsmul_eq_mul] at h3
    rw [mul_assoc]; exact h3
  · have h2 : ∑ f ∈ 𝒜, ∑ g ∈ 𝒜, v3MaskCount Sf (monoEdges f ∪ monoEdges g) =
        ∑ S₁ ∈ F.powersetCard r, ∑ g₁ ∈ A S₁, ∑ S₂ ∈ F.powersetCard r, ∑ g₂ ∈ A S₂,
          v3MaskCount Sf ((S₁.biUnion indepEdges ∪ v3PMono g₁) ∪ (S₂.biUnion indepEdges ∪ v3PMono g₂)) := by
      rw [← h𝒜 (fun m => ∑ S₂ ∈ F.powersetCard r, ∑ g₂ ∈ A S₂, v3MaskCount Sf (m ∪ (S₂.biUnion indepEdges ∪ v3PMono g₂)))]
      exact sum_congr rfl fun f _ => h𝒜 (fun m => v3MaskCount Sf (monoEdges f ∪ m))
    rw [h2, sum_mul, mul_sum, sum_mul]
    refine sum_le_sum fun S₁ h₁ => ?_
    rw [sum_mul, mul_sum, sum_mul]
    refine sum_le_sum fun g₁ hg₁ => ?_
    rw [sum_mul, mul_sum, sum_mul]
    refine sum_le_sum fun S₂ h₂ => ?_
    rw [sum_mul, mul_sum, sum_mul]
    refine sum_le_sum fun g₂ hg₂ => ?_
    rw [v3_mask_count hF]
    have h3 : F.biUnion indepEdges ∪ ((S₁.biUnion indepEdges ∪ v3PMono g₁) ∪ (S₂.biUnion indepEdges ∪ v3PMono g₂)) =
        F.biUnion indepEdges ∪ (v3PMono g₁ ∪ v3PMono g₂) := by
      ext z
      have h3 := @hlabS S₁ h₁ z
      have h4 := @hlabS S₂ h₂ z
      rw [mem_union, mem_union, mem_union, mem_union, mem_union, mem_union]
      constructor
      · rintro (h | (h | h) | (h | h))
        exacts [Or.inl h, Or.inl (h3 h), Or.inr (Or.inl h), Or.inl (h4 h), Or.inr (Or.inr h)]
      · rintro (h | h | h)
        exacts [Or.inl h, Or.inr (Or.inl (Or.inr h)), Or.inr (Or.inr (Or.inr h))]
    rw [h3]
    have hun : (v3PMono g₁ ∪ v3PMono g₂).card = G + G - (v3PMono g₁ ∩ v3PMono g₂).card := by
      rw [card_union, hpmG S₁ h₁ g₁ hg₁, hpmG S₂ h₂ g₂ hg₂]
    have h4 : (edgePairs n \ (F.biUnion indepEdges ∪ (v3PMono g₁ ∪ v3PMono g₂))).card = U - (G + G - (v3PMono g₁ ∩ v3PMono g₂).card) := by
      rw [← sdiff_sdiff_left, card_sdiff_of_subset (subset_sdiff.mpr ⟨union_subset (hpmE _) (hpmE _),
        disjoint_union_left.mpr ⟨hpmd S₁ h₁ g₁ hg₁, hpmd S₂ h₂ g₂ hg₂⟩⟩), hun]
    have h5 : ((U - G).choose M : ℝ) ^ 2 * v3PairRatio U M G G (v3PMono g₁ ∩ v3PMono g₂).card =
        ((U - (G + G - (v3PMono g₁ ∩ v3PMono g₂).card)).choose M : ℝ) * (U.choose M : ℝ) := by
      unfold v3PairRatio; field_simp
    rw [h4, h5]
    have h6 := mul_le_mul_of_nonneg_left (hup S₁ h₁ g₁ hg₁ S₂ h₂ g₂ hg₂)
      (show 0 ≤ ((U - (G + G - (v3PMono g₁ ∩ v3PMono g₂).card)).choose M : ℝ) * (U.choose M : ℝ) by positivity)
    refine le_trans (le_of_eq (by ring)) h6

set_option maxHeartbeats 1600000 in
/-- The second-moment test on a fibre. -/
theorem v3_upper_test {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    v3Mu n p (v3ACut n p) ≤ Real.sqrt n / v3L n ^ 4 →
    ∀ F : Finset (Finset (Fin n)), F ⊆ univ.powersetCard (v3ACut n p) → Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id →
    (F.card : ℝ) ≤ Real.sqrt n / v3L n ^ 3 →
    ∀ M : ℕ, |(M : ℝ) - p * n.choose 2| ≤ v3L n * Real.sqrt (p * n.choose 2) →
    ∀ j : ℕ, |(n : ℝ) / j - v3S0 n p| ≤ 1 / 4 → η * v3D n p ≤ v3FamPot n p F j →
    ∃ A : Finset (Fin n → Fin j), let S := (graphsWithEdges n M).filter (fun G => v3Family G (v3ACut n p) = F)
      0 < ∑ f ∈ A, v3MaskCount S (monoEdges f) ∧
      S.card * (∑ f ∈ A, ∑ g ∈ A, v3MaskCount S (monoEdges f ∪ monoEdges g)) ≤ (1 + δ) * (∑ f ∈ A, v3MaskCount S (monoEdges f)) ^ 2 := by
  set e := δ / 40 with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 40 := by linarith only [he, hδ1]
  obtain ⟨Λ₁, h1, hshift⟩ := v3_shift_mean
  obtain ⟨Λ₂, _, hdens⟩ := v3_density
  obtain ⟨Λ₃, _, hup⟩ := v3_hit_upper he0
  obtain ⟨Λ₄, _, hlo⟩ := v3_hit_lower he0 (he1.trans (by norm_num))
  obtain ⟨Λ₅, _, hprof⟩ := v3_exists_profile
  obtain ⟨Λ₆, _, hadm⟩ := v3_adm_card (show 0 < e / 64 by positivity) he0
  obtain ⟨Λ₇, _, hfl⟩ := v3_first_lower (show 0 < η / 4 by positivity)
  obtain ⟨ρ₀, hρ₀, Λ₈, _, hfar⟩ := v3_far_numerics he0
  obtain ⟨Λ₉, _, hRb⟩ := v3_Rb_small hρ₀
  obtain ⟨Λ₁₀, _, hsz⟩ := v3_core_sizes (show (0 : ℝ) < 1 / 10000 by norm_num) (by norm_num)
  obtain ⟨Λ₁₁, _, hrho⟩ := v3_log_rho_ge
  obtain ⟨Λ₁₂, _, hrem⟩ := v3_removal
  obtain ⟨Λ₁₃, _, hΛ⟩ := v3_poly_exp 6 (10 ^ 6) (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨max Λ₁ (max Λ₂ (max Λ₃ (max Λ₄ (max Λ₅ (max Λ₆ (max Λ₇ (max Λ₈ (max Λ₉ (max Λ₁₀ (max Λ₁₁ (max Λ₁₂ (max Λ₁₃ (10 ^ 6 / (η * e)))))))))))))),
    h1.trans (le_max_left _ _), fun n p h hμ F hF hd hFc M hM j hj hpot => ?_⟩
  -- unpack the thresholds
  have b2 := h.mono (le_max_right _ _)
  replace hshift := hshift n p (h.mono (le_max_left _ _)) j (hj.trans (by norm_num))
  replace hdens := hdens n p (b2.mono (le_max_left _ _)) M hM F hF hd hFc
  have b3 := b2.mono (le_max_right _ _)
  replace hup := hup n p (b3.mono (le_max_left _ _))
  have b4 := b3.mono (le_max_right _ _)
  replace hlo := hlo n p (b4.mono (le_max_left _ _))
  have b5 := b4.mono (le_max_right _ _)
  replace hprof := hprof n p (b5.mono (le_max_left _ _)) (v3ACut n p - 1) (Or.inr rfl)
  have b6 := b5.mono (le_max_right _ _)
  replace hadm := hadm n p (b6.mono (le_max_left _ _))
  have b7 := b6.mono (le_max_right _ _)
  replace hfl := hfl n p (b7.mono (le_max_left _ _)) _ M hdens (v3ACut n p - 1) (Or.inr rfl)
  have b8 := b7.mono (le_max_right _ _)
  replace hfar := hfar n p (b8.mono (le_max_left _ _)) (v3ACut n p - 1) (Or.inr rfl)
  have b9 := b8.mono (le_max_right _ _)
  replace hRb := hRb n p (b9.mono (le_max_left _ _))
  have b10 := b9.mono (le_max_right _ _)
  replace hsz := hsz n p (b10.mono (le_max_left _ _)) (v3ACut n p - 1) (Or.inr rfl)
  have b11 := b10.mono (le_max_right _ _)
  replace hrho := hrho n p (b11.mono (le_max_left _ _))
  have b12 := b11.mono (le_max_right _ _)
  replace hrem := hrem n p (b12.mono (le_max_left _ _)) j (hj.trans (by norm_num))
  have b13 := b12.mono (le_max_right _ _)
  have hP := hΛ _ (b13.mono (le_max_left _ _)).big
  have hLη := (b13.mono (le_max_right _ _)).big
  clear hΛ b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have hn2 := h.n2
  have hmu := h.mu0
  have ha100 := h.a100
  have hD1 := h.D1
  have hs2' := h.s2
  have hq5 := h.q5
  have hq0 := h.q0
  have ha5 := h.a3
  have hph := h.ph
  rw [div_le_iff₀ (by positivity)] at hLη
  set a := v3ACut n p with ha
  set μ := v3Mu n p a with hμdef
  set D := v3D n p
  set I := F.card with hI
  have hpow : ∀ i j : ℕ, i ≤ j → v3L n ^ i ≤ v3L n ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hL4]) hij
  have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL4])
  have hsqe : Real.sqrt n = Real.exp (1 / 2 * v3L n) := by
    conv_lhs => rw [h.nexp, ← Real.exp_half]
    congr 1; ring
  rw [← hsqe] at hP
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsq1 : 10 ^ 6 ≤ Real.sqrt n := by linarith only [hP, hpow1 6]
  have hsn : Real.sqrt n ≤ n := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ Real.sqrt n by linarith only [hsq1]) hsq0.le
    rw [hss, one_mul] at this; exact this
  have hL6 : 10 ^ 6 ≤ v3L n := by
    have h2 : η * e ≤ 1 := by
      have := mul_le_mul hη1 he1 he0.le (by norm_num); linarith only [this]
    have := mul_le_mul_of_nonneg_left h2 hL.le; linarith only [this, hLη]
  have hμs : μ ≤ Real.sqrt n := hμ.trans (div_le_self hsq0.le (hpow1 4))
  have hFs : (I : ℝ) ≤ Real.sqrt n := hFc.trans (div_le_self hsq0.le (hpow1 3))
  have hFa : ∀ L ∈ F, L.card = a := fun L hL => (mem_powersetCard.mp (hF hL)).2
  have hne : ∀ L ∈ F, L.Nonempty := fun L hL => card_pos.mp (by rw [hFa L hL]; omega)
  obtain ⟨hB, hBc, _⟩ := v3_force_size hF hd
  set lab := F.biUnion indepEdges
  set U := (edgePairs n \ lab).card with hUdef
  have hUsum : U + a.choose 2 * I = n.choose 2 := by
    rw [hUdef, card_sdiff_of_subset hB, card_edgePairs, ← hBc]
    exact Nat.sub_add_cancel (by have := card_le_card hB; rwa [card_edgePairs] at this)
  obtain ⟨hjI, _, hjn, haI, _⟩ := hshift I hFc
  have hj0 : 0 < j := by omega
  -- the number of removed sets
  obtain ⟨hρ0, hremr, _⟩ := hrem
  have hstep0 : 1 ≤ I → v3Residual n p j 0 - 6 * v3L n ≤ v3Residual n p j 1 := by
    intro _
    have h2 := (abs_le.mp (hremr 0 (by simp))).1
    have h3 := hrho hμs j hj0 (hj.trans (by norm_num))
    have h4 : 2 * (2000 * v3L n ^ 4 / n) * ((0 : ℕ) + 1 : ℝ) ≤ v3L n := by
      push_cast
      rw [zero_add, mul_one, ← mul_div_assoc, div_le_iff₀ hn]
      have h5 := mul_le_mul_of_nonneg_right hP hsq0.le
      rw [hss] at h5
      have h6 := mul_le_mul_of_nonneg_left hsq1 (show 0 ≤ 10 ^ 6 * v3L n ^ 6 by positivity)
      have h7 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ v3L n by linarith only [hL6]) hn.le
      linarith only [h5, h6, h7, hpow 4 6 (by norm_num), hpow1 6]
    simp only [zero_add] at h2
    linarith only [h2, h3, h4]
  obtain ⟨r, hrI, hr1, hbest⟩ := v3_best_count F (v3Residual n p j) (show 0 ≤ 6 * v3L n by positivity) hstep0
  have hrI' : (r : ℝ) ≤ Real.sqrt n / v3L n ^ 3 := le_trans (by exact_mod_cast hrI) hFc
  obtain ⟨hrj, harn, _, har, hmean⟩ := hshift r hrI'
  set v := n - a * r with hv
  set l := j - r with hl
  have hl1 : 1 ≤ l := by omega
  have hvr : (v : ℝ) = n - a * r := by rw [hv, Nat.cast_sub (by omega)]; push_cast; ring
  have hiL : 1 / v3L n ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hL4])
  have hband : |(v : ℝ) / l - v3S0 n p| ≤ 1 / 2 := by
    have h2 := abs_le.mp hmean
    have h3 := abs_le.mp hj
    rw [abs_le]; constructor <;> linarith only [h2.1, h2.2, h3.1, h3.2, hiL]
  have hvn : v ≤ n := Nat.sub_le _ _
  have hnv : n ≤ 2 * v := by omega
  obtain ⟨b, hb⟩ := hprof v l hvn hnv hl1 (hband.trans (by norm_num))
  have hln : (l : ℝ) ≤ n := le_trans (by exact_mod_cast Nat.sub_le _ _) hjn
  set G := ∑ i, (b i).choose 2 with hG
  let i₀ : Fin l := ⟨0, hl1⟩
  -- core geometry
  have hU1 := hdens.U1
  have hUM := hdens.UM
  have hrL : 10 * Real.sqrt (v3L n) ≤ v3L n := by
    have h2 : Real.sqrt (v3L n) * Real.sqrt (v3L n) = v3L n := Real.mul_self_sqrt hL.le
    have h3 : 10 ≤ Real.sqrt (v3L n) := Real.le_sqrt_of_sq_le (by linarith only [hL6])
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (v3L n))
    linarith only [h2, h4]
  have hcp : ∀ S₁ ∈ F.powersetCard r, ∀ S₂ ∈ F.powersetCard r, V3CorePt n p v l (v3Rest S₁ ∩ v3Rest S₂).card U M :=
    fun S₁ h₁ S₂ h₂ => v3_core_point hn2 (by omega) rfl hFa hd (by linarith only [hL4]) haI hr1 rfl hl1 hUsum hU1 (by omega)
      (hdens.dens.trans (div_le_div_of_nonneg_right hrL hn.le)) hband h₁ h₂
  have hszB := fun S₁ (h₁ : S₁ ∈ F.powersetCard r) S₂ (h₂ : S₂ ∈ F.powersetCard r) => hsz v l b hb _ U M (hcp S₁ h₁ S₂ h₂)
  obtain ⟨S₀, hS₀⟩ : (F.powersetCard r).Nonempty := powersetCard_nonempty.mpr hrI
  have hB0 := hszB S₀ hS₀ S₀ hS₀
  have hU0 : 0 < U := by
    have : (0 : ℝ) < U := lt_of_lt_of_le (by positivity) hU1
    exact_mod_cast this
  have h8G : 8 * G ≤ U := hB0.FU
  have hGU : M + (G + G) ≤ U := by omega
  have hGn : (G : ℝ) ≤ 3 * n * v3L n ^ 2 := hB0.F
  have hRv := hRb v l hvn hnv hl1 (hband.trans (by norm_num))
  -- rest sets
  have hrest : ∀ S ∈ F.powersetCard r, (v3Rest S).card = v := fun S hS => by
    obtain ⟨h2, h3⟩ := mem_powersetCard.mp hS
    rw [v3Rest_card h2 hFa hd, h3]
  have hX : ∀ S ∈ F.powersetCard r, (n : ℝ) - Real.sqrt n / 2 ≤ (v3Rest S).card := fun S hS => by
    rw [hrest S hS, hvr]; linarith only [har, hsq0]
  let A : Finset (Finset (Fin n)) → Finset (Fin n → Option (Fin l)) := fun S => v3Adm p (e / 64) F (v3Rest S) b
  have hAsub : ∀ S ∈ F.powersetCard r, A S ⊆ v3PC (v3Rest S) b := fun S _ => filter_subset _ _
  set N := (v3PC (v3Rest S₀) b).card with hNdef
  have hN : ∀ S ∈ F.powersetCard r, (v3PC (v3Rest S) b).card = N := by
    intro S hS
    have hp : 0 < ∏ i, (b i).factorial := prod_pos fun i _ => Nat.factorial_pos _
    refine Nat.eq_of_mul_eq_mul_right hp ?_
    rw [v3PC_card_mul _ i₀ b (by rw [hrest S hS]; exact hb.sum), hNdef, v3PC_card_mul _ i₀ b (by rw [hrest S₀ hS₀]; exact hb.sum), hrest S hS, hrest S₀ hS₀]
  have hAcard : ∀ S ∈ F.powersetCard r, (1 - e) * (N : ℝ) ≤ (A S).card := by
    intro S hS
    have h2 := hadm hμs F hF hd hFc haI (v3Rest S) (hX S hS) l b (by rw [hrest S hS]; exact hb)
      (by rw [hrest S hS]; exact hband.trans (by norm_num)) hln
    rwa [hN S hS] at h2
  -- the assembled set
  obtain ⟨𝒜, h𝒜⟩ := v3_assemble (r := r) hd hne (by omega) A (fun S hS g hg => (mem_v3PC.mp (hAsub S hS hg)).1)
  have hlr : l + r = j := by omega
  -- the pair sum
  have hq1pU : 0 < 1 - (M : ℝ) / U := by
    have h2 : (4 : ℝ) * M ≤ U := by exact_mod_cast hUM
    have h3 : (0 : ℝ) < U := by exact_mod_cast hU0
    rw [sub_pos, div_lt_one h3]; linarith only [h2, h3, Nat.cast_nonneg (α := ℝ) M]
  set w := (3 / (l : ℝ)) ^ (a / 2) with hw
  have hl4 : 10 ^ 6 * Real.sqrt n ≤ l := by
    have h2 := hB0.geo.l2
    have h3 : 6 * v3L n ^ 2 * (10 ^ 4 * Real.sqrt n) ≤ 6 * v3L n ^ 2 * l := by
      have h4 := mul_le_mul_of_nonneg_right hP hsq0.le
      rw [hss] at h4
      have h5 := mul_le_mul_of_nonneg_right (hpow 2 6 (by norm_num)) hsq0.le
      have h6 : 0 ≤ v3L n ^ 6 * Real.sqrt n := by positivity
      linarith only [h2, h4, h5, h6]
    have h4 : 10 ^ 4 * Real.sqrt n ≤ l := le_of_mul_le_mul_left h3 (by positivity)
    -- improve the constant
    have h5 : 6 * v3L n ^ 2 * (10 ^ 6 * Real.sqrt n) ≤ 6 * v3L n ^ 2 * l := by
      have h6 := mul_le_mul_of_nonneg_right hP hsq0.le
      rw [hss] at h6
      have h7 : v3L n ^ 2 * 10 ^ 6 ≤ v3L n ^ 6 := by
        have h8 := mul_le_mul_of_nonneg_left (show (10 : ℝ) ^ 6 ≤ v3L n ^ 4 by linarith only [hL6, hpow 1 4 (by norm_num), pow_one (v3L n)]) (sq_nonneg (v3L n))
        linarith only [h8, show v3L n ^ 2 * v3L n ^ 4 = v3L n ^ 6 by ring]
      have h8 := mul_le_mul_of_nonneg_right h7 hsq0.le
      have h9 : 0 ≤ v3L n ^ 6 * Real.sqrt n := by positivity
      linarith only [h2, h6, h8, h9]
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hl0 : 0 < (l : ℝ) := by linarith only [hl4, hsq0]
  have h3l : 3 / (l : ℝ) ≤ 1 / Real.sqrt n := by
    rw [div_le_div_iff₀ hl0 hsq0]; linarith only [hl4, hsq0]
  have h3l1 : 3 / (l : ℝ) ≤ 1 := h3l.trans (by rw [div_le_one hsq0]; linarith only [hsq1])
  have h3l0 : 0 ≤ 3 / (l : ℝ) := by positivity
  have hw0 : 0 ≤ w := pow_nonneg h3l0 _
  have hw1 : w ≤ 3 / (l : ℝ) := by
    rw [hw]; exact pow_le_of_le_one h3l0 h3l1 (by omega)
  have hzw : (3 / (l : ℝ)) ^ a ≤ w ^ 2 := by
    rw [hw, ← pow_mul]; exact pow_le_pow_of_le_one h3l0 h3l1 (by omega)
  have hwI : (1 + w) ^ I ≤ 3 := by
    have h2 : (1 + w) ^ I ≤ Real.exp (I * w) := by
      rw [Real.exp_natCast_mul]; exact pow_le_pow_left₀ (by linarith only [hw0]) (by linarith only [Real.add_one_le_exp w]) _
    refine h2.trans ((Real.exp_le_exp.mpr (show (I : ℝ) * w ≤ 1 from ?_)).trans (Real.exp_one_lt_d9.le.trans (by norm_num)))
    refine (mul_le_mul hFs (hw1.trans h3l) hw0 hsq0.le).trans_eq (by field_simp)
  set stab : ℝ := ((profileStabilizer b).card : ℝ)
  set E := stab * Real.exp (45 * ((v : ℝ) / l)) with hE
  have hpair := v3_pair_sum (r := r) (b := b) hFa hd i₀ A hAsub (fun S _ g hg i => (mem_filter.mp hg).2.1 i)
    (U := U) (M := M) (m₂ := v3Cut v l) (G := G) (N := N) (B := 1 + e) (E := E) (w := w) (q := -Real.log (1 - (M : ℝ) / U))
    (by linarith only [he0]) (by positivity) hw0 (by
      have : (3 : ℝ) ≤ l := by linarith only [hl4, hsq1, hsq0]
      exact_mod_cast this) hzw hN rfl hGU hU0
    (fun d => by rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hq1pU])
    (fun S₁ h₁ S₂ h₂ g₁ hg₁ c hc1 _ τ₀ hτ₀ => hfar v l b hb _ U M (hcp S₁ h₁ S₂ h₂) hRv _ (fun i => by
      have hg := hAsub S₁ h₁ hg₁
      rw [v3Pull_card (v3Off_core inter_subset_left (mem_v3PC.mp hg).1) i₀, v3Off_cls, ← (mem_v3PC.mp hg).2 i]
      exact card_le_card Finset.sdiff_subset) c hc1 τ₀ hτ₀)
    (fun S₁ h₁ S₂ h₂ g₁ hg₁ A' hA' hnear => v3_near_numerics le_rfl hL6 hq5 hq0 i₀ hb hszB h₁ h₂ rfl rfl rfl
      (hAsub S₁ h₁ hg₁) ((mem_filter.mp hg₁).2.1) A' (hA'.trans (hAsub S₂ h₂)) (fun g hg => (mem_filter.mp (hA' hg)).2.1) hnear)
  -- masks
  have hpmG : ∀ S ∈ F.powersetCard r, ∀ g ∈ A S, (v3PMono g).card = G := fun S hS g hg => v3PMono_card (hAsub S hS hg)
  have hpmd : ∀ S ∈ F.powersetCard r, ∀ g ∈ A S, Disjoint (v3PMono g) lab := fun S _ g hg => (mem_filter.mp hg).2.2.1
  have hlabn : (lab.card : ℝ) ≤ n := by
    rw [hBc]; push_cast
    have h2 := mul_le_mul h.choose2_le hFc (Nat.cast_nonneg _) (by positivity)
    have h3 : 25 * v3L n ^ 4 * (Real.sqrt n / v3L n ^ 3) = 25 * v3L n * Real.sqrt n := by field_simp
    have h4 := mul_le_mul_of_nonneg_right (show 25 * v3L n ≤ Real.sqrt n by linarith only [hP, hpow 1 6 (by norm_num), pow_one (v3L n), hpow1 6]) hsq0.le
    rw [hss] at h4
    linarith only [h2, h3, h4]
  have hmaskn : ∀ m : ℕ, (m : ℝ) ≤ n + 6 * n * v3L n ^ 2 → (m : ℝ) ≤ n * v3L n ^ 3 := by
    intro m hm
    have h2 := mul_le_mul_of_nonneg_left (show 1 + 6 * v3L n ^ 2 ≤ v3L n ^ 3 by
      have h3 := mul_le_mul_of_nonneg_right (show 7 ≤ v3L n by linarith only [hL6]) (sq_nonneg (v3L n))
      linarith only [h3, hpow1 2, show v3L n * v3L n ^ 2 = v3L n ^ 3 by ring]) hn.le
    linarith only [hm, h2]
  have hMw : |(M : ℝ) - p * n.choose 2| ≤ Real.exp (4 / 3 * v3L n) := by
    refine hM.trans ?_
    have h2 : Real.sqrt (p * n.choose 2) ≤ n := by
      rw [Real.sqrt_le_left hn.le]
      have h3 := (v3_choose_two_bounds hn2).2
      nlinarith only [h3, hph, h.p0, sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) (n.choose 2)]
    have h3 : v3L n ≤ Real.exp (1 / 3 * v3L n) := by
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 1 / 3 * v3L n by positivity)
      nlinarith only [this, hL6]
    have h4 : Real.exp (4 / 3 * v3L n) = Real.exp (1 / 3 * v3L n) * n := by
      conv_rhs => rw [h.nexp, ← Real.exp_add]
      congr 1; ring
    rw [h4]; exact mul_le_mul h3 h2 (Real.sqrt_nonneg _) (Real.exp_pos _).le
  set Sf := (graphsWithEdges n M).filter (fun G' => v3Family G' a = F) with hSf
  set C₀ : ℝ := (U.choose M : ℝ) with hC₀
  set C₁ : ℝ := ((U - G).choose M : ℝ) with hC₁
  have hC₀p : 0 < C₀ := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hC₁p : 0 < C₁ := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  set X := Real.exp (-μ)
  have hS : (Sf.card : ℝ) ≤ C₀ * ((1 + e) * X) := by
    have h2 := v3_mask_count (M := M) hF ∅
    rw [v3_mask_empty, union_empty] at h2
    rw [h2]
    exact mul_le_mul_of_nonneg_left (hup hμs M hMw F hF hFs lab hB (hmaskn _ (by linarith only [hlabn, show 0 ≤ 6 * n * v3L n ^ 2 by positivity]))) hC₀p.le
  have hpmE : ∀ g : Fin n → Option (Fin l), v3PMono g ⊆ edgePairs n := v3PMono_subset
  have hnL0 : 0 ≤ (n : ℝ) * v3L n ^ 2 := by positivity
  have hlowf : ∀ S ∈ F.powersetCard r, ∀ g ∈ A S, (1 - e) * X ≤ fixedCardProb (edgePairs n \ (lab ∪ v3PMono g)) M (v3Hit n a F) := by
    intro S hS g hg
    refine hlo hμs M hM F hF hFs (lab ∪ v3PMono g) (union_subset hB (hpmE g)) (hmaskn _ ?_) (mem_filter.mp hg).2.2.2
    have h4 : ((lab ∪ v3PMono g).card : ℝ) ≤ lab.card + G := by
      have := card_union_le lab (v3PMono g); rw [hpmG S hS g hg] at this; exact_mod_cast this
    linarith only [h4, hlabn, hGn, hnL0]
  have hupf : ∀ S₁ ∈ F.powersetCard r, ∀ g₁ ∈ A S₁, ∀ S₂ ∈ F.powersetCard r, ∀ g₂ ∈ A S₂,
      fixedCardProb (edgePairs n \ (lab ∪ (v3PMono g₁ ∪ v3PMono g₂))) M (v3Hit n a F) ≤ (1 + e) * X := by
    intro S₁ h₁ g₁ hg₁ S₂ h₂ g₂ hg₂
    refine hup hμs M hMw F hF hFs (lab ∪ (v3PMono g₁ ∪ v3PMono g₂)) (union_subset hB (union_subset (hpmE _) (hpmE _))) (hmaskn _ ?_)
    have h5 : ((lab ∪ (v3PMono g₁ ∪ v3PMono g₂)).card : ℝ) ≤ lab.card + (G + G) := by
      have h6 := card_union_le lab (v3PMono g₁ ∪ v3PMono g₂)
      have h7 := card_union_le (v3PMono g₁) (v3PMono g₂)
      rw [hpmG S₁ h₁ g₁ hg₁, hpmG S₂ h₂ g₂ hg₂] at h7
      exact_mod_cast h6.trans (Nat.add_le_add_left h7 _)
    linarith only [h5, hlabn, hGn]
  -- totals
  set Tot := ∑ S ∈ F.powersetCard r, ((A S).card : ℝ) with hTot
  set K : ℝ := ((F.powersetCard r).card : ℝ) with hK
  have hKN : (1 - e) * (K * N) ≤ Tot := by
    have h2 := card_nsmul_le_sum (F.powersetCard r) (fun S => ((A S).card : ℝ)) _ hAcard
    rw [nsmul_eq_mul] at h2; linarith only [h2]
  -- the first moment beats the near pairs
  have hstab0 : 0 < stab := by
    have : Equiv.refl (Fin l) ∈ profileStabilizer b := mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨_, this⟩)
  have hfirst : stab * Real.exp (v3SInt (a - 1) (v3q p) v l - v3J0 n p - η / 4 * D) ≤ N * (C₁ / C₀) := by
    have h2 := hfl (v3Rest S₀) (hX S₀ hS₀) l b (by rw [hrest S₀ hS₀]; exact hb) hl1 (by rw [hrest S₀ hS₀]; exact hband.trans (by norm_num))
    rwa [hrest S₀ hS₀] at h2
  have hKch : K = (I.choose r : ℝ) := by rw [hK, card_powersetCard]
  have hpotK : Real.exp (η * D + v3J0 n p) ≤ (I + 1) * Real.exp (6 * v3L n) * (K * Real.exp (v3SInt (a - 1) (v3q p) v l)) := by
    have hpos : 0 < ∑ S ∈ F.powerset, Real.exp (v3Residual n p j S.card) := sum_pos (fun _ _ => Real.exp_pos _) ⟨∅, empty_mem_powerset F⟩
    have h2 : Real.exp (η * D + v3J0 n p) ≤ ∑ S ∈ F.powerset, Real.exp (v3Residual n p j S.card) := by
      rw [← Real.le_log_iff_exp_le hpos]; unfold v3FamPot at hpot; linarith only [hpot]
    rw [hKch]; exact h2.trans hbest
  have hηD : 10 ^ 5 * v3L n ^ 2 ≤ η * D := by
    have h2 := mul_le_mul_of_nonneg_left hD1 hη.le
    have h3 : 10 ^ 6 ≤ v3L n * η := by
      have h4 := mul_le_mul_of_nonneg_left (he1.trans (by norm_num : (1 : ℝ) / 40 ≤ 1)) (show 0 ≤ v3L n * η by positivity)
      linarith only [h4, hLη]
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (v3L n))
    linarith only [h2, h4, sq_nonneg (v3L n), show v3L n * η * v3L n ^ 2 = η * v3L n ^ 3 by ring]
  have hEtot : E * (1 + w) ^ I * (C₀ / C₁) ≤ e * Tot :=
    v3_beats_near he0 he1 hη1 hL6 hLη hstab0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hC₀p hC₁p
      (by rw [← h.nexp]; have h2 := mul_le_mul_of_nonneg_right hsq1 hsq0.le; rw [hss] at h2; linarith only [hFs, hsq1, h2])
      hwI (by linarith only [hB0.geo.sU]) hKN hηD hfirst hpotK
  have hTot0 : 0 < Tot := by
    have h2 : 0 < E * (1 + w) ^ I * (C₀ / C₁) := by positivity
    exact pos_of_mul_pos_right (h2.trans_le hEtot) he0.le
  obtain ⟨hW, hD⟩ := v3_test_masks (e := e) (X := X) hF A hpmG hpmd hGU hlowf hupf 𝒜 h𝒜
  have hfinal := v3_second_final (δ := δ) (KN := K * N) (B := 1 + e) (E := E * (1 + w) ^ I) (C₀ := C₀) (C₁ := C₁) (X := X) (S := Sf.card)
    he0 (by linarith only [he]) he1 hTot0 hC₁p (Real.exp_pos _) (sum_nonneg fun f _ => sum_nonneg fun g _ => Nat.cast_nonneg _)
    rfl hKN hEtot hS hW hD (hpair.trans_eq (by ring))
  have hWpos : 0 < ∑ f ∈ 𝒜, v3MaskCount Sf (monoEdges f) := by
    refine lt_of_lt_of_le ?_ hW
    have : 0 < 1 - e := by linarith only [he1]
    positivity
  -- transport along `l + r = j`
  revert 𝒜
  rw [hlr]
  intro 𝒜 _ _ _ h2 h3
  exact ⟨𝒜, h3, h2⟩

end ChiGnpE2E
