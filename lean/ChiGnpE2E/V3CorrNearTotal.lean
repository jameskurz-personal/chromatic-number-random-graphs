module

public import ChiGnpE2E.V3CorrNearPart
import Mathlib.Tactic

/-!
# Near Pairs: Total (`V3CorrNearTotal`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

`near_total`: for every floor `B ≥ exp(L^{10})` the near pairs contribute at most `e^{-L}` to `E[Y²]`. This is
the displayed chain at the end of the proof of Lemma 15.4 of Paper 13 v4. One reciprocal is bounded by
`1 / B`. The other increases with the edge set, so the pairs that were forced to be absent can be restored
at the density `p₊ = p + a / n`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-- Forced pairs of two full partitions, counted in two ways. -/
theorem forced_count {α : Type*} [DecidableEq α] {A₁ A₂ U₁ U₂ : Finset α} (h1 : Disjoint U₁ A₁)
    (h2 : Disjoint U₂ A₂) : (A₁ ∪ A₂).card + U₂.card
      = A₁.card + ((A₂ ∪ U₂) \ (A₁ ∪ U₁)).card + ((U₁ ∩ U₂).card + ((U₁ ∩ A₂).card + (U₂ ∩ A₁).card)) := by
  have e1 : (A₁ ∪ A₂).card = A₁.card + (A₂ \ A₁).card := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have e2 : (A₂ \ A₁).card = (A₂ \ (A₁ ∪ U₁)).card + (U₁ ∩ A₂).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      have := fun hx : x ∈ U₁ => Finset.disjoint_left.mp h1 hx
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
    · refine Finset.disjoint_left.mpr fun x hx hx' => ?_
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hx hx'; tauto
  have e3 : U₂.card = (U₂ \ (A₁ ∪ U₁)).card + ((U₁ ∩ U₂).card + (U₂ ∩ A₁).card) := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
    · refine Finset.disjoint_left.mpr fun x hx hx' => ?_
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hx hx'; tauto
    · refine Finset.disjoint_left.mpr fun x hx hx' => ?_
      have := fun hx : x ∈ U₁ => Finset.disjoint_left.mp h1 hx
      simp only [Finset.mem_inter] at hx hx'; tauto
  have e4 : ((A₂ ∪ U₂) \ (A₁ ∪ U₁)).card = (A₂ \ (A₁ ∪ U₁)).card + (U₂ \ (A₁ ∪ U₁)).card := by
    rw [Finset.union_sdiff_distrib, Finset.card_union_of_disjoint]
    exact Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right Finset.sdiff_subset h2.symm)
  omega

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- `sum_rM` at any density. -/
theorem sum_rM' {x : ℝ} (hx : x < 1) (Φ : Finset (Sym2 (Fin n)) → ℝ) :
    ∑ M ∈ Mt n p, wt n k p M * ((1 - x) ^ (matchingEdges M).card * prodExp (edgePairs n) (rM x M) Φ)
      = prodExp (edgePairs n) (fun _ => x) (fun E => Rs n k p E * Φ E) := by
  rw [Finset.sum_congr rfl fun M _ => by rw [plant_ind hx, ← pe_mul], ← pe_sum]
  refine pe_congr fun E _ => ?_
  rw [Rs_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun M _ => ?_
  split_ifs <;> ring

/-- The density `p₊`. -/
noncomputable def pp (n : ℕ) (p : ℝ) : ℝ := p + v3ACut n p / n

theorem a_div (S : SZ n k p) : 0 < (v3ACut n p : ℝ) / n ∧ (v3ACut n p : ℝ) / n ≤ 1 / 100 := by
  have hn := S.n_pos
  have ha : (0 : ℝ) < v3ACut n p := by have := S.a_nat; positivity
  refine ⟨by positivity, ?_⟩
  have h1 := S.aCut_loc.2.1
  have h2 := S.s0_sq_le
  have h3 := S.s0_big
  have h4 := S.s0_bigH
  rw [div_le_iff₀ hn]; nlinarith

theorem a_sq (S : SZ n k p) : (v3ACut n p : ℝ) ^ 2 ≤ v3L n ^ 6 := by
  calc (v3ACut n p : ℝ) ^ 2 ≤ (v3L n ^ 3) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) S.a_le_cube 2
    _ = _ := by ring

variable {M₁ M₂ : Finset (Finset (Fin n))} {f₁ : Fin (k - M₁.card) → Finset (Fin n)}
  {f₂ : Fin (k - M₂.card) → Finset (Fin n)}

/-- Pairs inside classes. -/
theorem cE_card_le (_ : SZ n k p) (H : ColF n k p M₁ f₁) : ((coloringEdges f₁).card : ℝ) ≤ n * v3ACut n p := by
  rw [card_cE H.blk]; push_cast
  have h1 : ∀ c, ((f₁ c).card.choose 2 : ℝ) ≤ v3ACut n p * (f₁ c).card := fun c => by
    rw [choose2]
    have h2 : ((f₁ c).card : ℝ) ≤ v3ACut n p := by
      exact_mod_cast (H.hi c).trans (Nat.sub_le _ _)
    have h0 : (0 : ℝ) ≤ (f₁ c).card := Nat.cast_nonneg _
    nlinarith
  refine (Finset.sum_le_sum fun c _ => h1 c).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  have h3 : ∑ c, ((f₁ c).card : ℝ) ≤ n := by
    have : ∑ c, (f₁ c).card ≤ (Vm M₁).card := sum_card_le H.blk.sub H.blk.dis
    exact_mod_cast this.trans H.vhi
  gcongr

/-- The edge factor of a pair in terms of the forced pairs. -/
theorem near_factor (S : SZ n k p) (H₁ : ColF n k p M₁ f₁) (H₂ : ColF n k p M₂ f₂) :
    (1 - p) ^ (matchingEdges M₁ ∪ matchingEdges M₂).card
        * EX p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) M₁ M₂ (coloringEdges f₁) (coloringEdges f₂)
      ≤ Real.exp (5 * v3L n ^ 6) * ((1 - p) ^ (matchingEdges M₁).card
        * (((1 - p) ^ (coloringEdges f₂).card)⁻¹ * (1 - p) ^ ((matchingEdges M₂ ∪ coloringEdges f₂)
            \ (matchingEdges M₁ ∪ coloringEdges f₁)).card)) := by
  have hn := S.n_pos
  have h1p : 0 < 1 - p := by linarith [S.hp1]
  obtain ⟨z0, z1, -⟩ := S.zq_facts
  have hρ := S.rr_facts.2.1
  obtain ⟨a0, a1, a2⟩ := S.mg_le H₁
  obtain ⟨b0, b1, b2⟩ := S.mg_le H₂
  obtain ⟨g1, -, g2⟩ := gq_facts a0 (by linarith)
  obtain ⟨g3, -, g4⟩ := gq_facts b0 (by linarith)
  obtain ⟨y0, y1⟩ := S.a_div
  set y := (v3ACut n p : ℝ) / n with hy
  have e2a : 2 * (v3ACut n p : ℝ) / n = 2 * y := by rw [hy]; ring
  rw [e2a] at a1 b1
  set x₁ := gq (mg (Vm M₁) f₁)
  set x₂ := gq (mg (Vm M₂) f₂)
  have hx10 : 0 ≤ x₁ := a0.trans g1
  have hx20 : 0 ≤ x₂ := b0.trans g3
  have hx1 : x₁ ≤ 8 / 3 * y := by linarith
  have hx2 : x₂ ≤ 8 / 3 * y := by linarith
  have hyn : y * n = v3ACut n p := by rw [hy]; field_simp
  set Ξ := Xi M₁ M₂ (coloringEdges f₁) (coloringEdges f₂) with hΞ
  have hΞle : (Ξ : ℝ) ≤ 3 * (n * v3ACut n p) := by
    have h1 : Ξ ≤ (coloringEdges f₁).card + ((coloringEdges f₁).card + (coloringEdges f₂).card) := by
      rw [hΞ]; unfold Xi
      exact add_le_add (Finset.card_le_card Finset.inter_subset_left)
        (add_le_add (Finset.card_le_card Finset.inter_subset_left) (Finset.card_le_card Finset.inter_subset_left))
    have h2 : (Ξ : ℝ) ≤ (coloringEdges f₁).card + ((coloringEdges f₁).card + (coloringEdges f₂).card) := by
      exact_mod_cast h1
    linarith [S.cE_card_le H₁, S.cE_card_le H₂]
  -- the constant part
  have hc0 : c0 p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) M₁ M₂ ≤ 3 / 2 * (v3ACut n p : ℝ) ^ 2 := by
    have hT : ((TT2 M₁ M₂).card : ℝ) ≤ n ^ 2 := by
      have h1 : (TT2 M₁ M₂).card ≤ n ^ 2 := by
        rw [card_indepEdges]
        refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ 2)
        exact (Finset.card_le_card Finset.inter_subset_left).trans H₁.vhi
      exact_mod_cast h1
    have h1 : 0 ≤ zq p * x₁ * beta M₁ M₂ := by positivity
    have h2 : 0 ≤ zq p * x₂ * beta M₂ M₁ := by positivity
    unfold c0
    calc _ ≤ zq p * x₁ * x₂ * (TT2 M₁ M₂).card := by linarith
      _ ≤ 1 / 5 * (8 / 3 * y) * (8 / 3 * y) * n ^ 2 := by gcongr
      _ = 64 / 45 * (y * n) ^ 2 := by ring
      _ ≤ _ := by rw [hyn]; have := sq_nonneg (v3ACut n p : ℝ); linarith
  have hq : (qpr p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) - v3q p) * Ξ ≤ 32 / 10 * (v3ACut n p : ℝ) ^ 2 := by
    have e : qpr p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) - v3q p = zq p * (x₁ + x₂) := by unfold qpr; ring
    rw [e]
    have h1 : zq p * (x₁ + x₂) ≤ 1 / 5 * (16 / 3 * y) := mul_le_mul z1 (by linarith) (by linarith) (by norm_num)
    calc _ ≤ 1 / 5 * (16 / 3 * y) * (3 * (n * v3ACut n p)) := by gcongr
      _ = 32 / 10 * ((y * n) * v3ACut n p) := by ring
      _ = _ := by rw [hyn]; ring
  have hEX : EX p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) M₁ M₂ (coloringEdges f₁) (coloringEdges f₂)
      ≤ Real.exp (5 * v3L n ^ 6) * Real.exp (v3q p * Ξ) := by
    unfold EX
    have t1 : Real.exp (-(zq p * x₂)) ^ (coloringEdges f₁ ∩ TT2 M₁ M₂).card ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by have := mul_nonneg z0.le hx20; linarith))
    have t2 : Real.exp (-(zq p * x₁)) ^ (coloringEdges f₂ ∩ TT2 M₁ M₂).card ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by have := mul_nonneg z0.le hx10; linarith))
    calc _ ≤ Real.exp (c0 p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) M₁ M₂)
          * Real.exp (qpr p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) * Ξ) * 1 * 1 := by gcongr
      _ = Real.exp (c0 p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) M₁ M₂ + qpr p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) * Ξ) := by
          rw [mul_one, mul_one, ← Real.exp_add]
      _ ≤ Real.exp (5 * v3L n ^ 6 + v3q p * Ξ) :=
          Real.exp_le_exp.mpr (by linarith [S.a_sq, sq_nonneg (v3ACut n p : ℝ)])
      _ = _ := Real.exp_add _ _
  have hqe : Real.exp (v3q p * Ξ) = ((1 - p) ^ Ξ)⁻¹ := by
    have : Real.exp (v3q p) = (1 - p)⁻¹ := by unfold v3q; rw [Real.exp_neg, Real.exp_log h1p]
    rw [mul_comm, Real.exp_natCast_mul, this, inv_pow]
  have hcount := forced_count (A₁ := matchingEdges M₁) (A₂ := matchingEdges M₂) (U₁ := coloringEdges f₁)
    (U₂ := coloringEdges f₂) (Finset.disjoint_left.mpr fun e he => iV_not_mE (cE_sub H₁.blk he))
    (Finset.disjoint_left.mpr fun e he => iV_not_mE (cE_sub H₂.blk he))
  have hpow : (1 - p) ^ (matchingEdges M₁ ∪ matchingEdges M₂).card * ((1 - p) ^ Ξ)⁻¹
      = (1 - p) ^ (matchingEdges M₁).card * (((1 - p) ^ (coloringEdges f₂).card)⁻¹
        * (1 - p) ^ ((matchingEdges M₂ ∪ coloringEdges f₂) \ (matchingEdges M₁ ∪ coloringEdges f₁)).card) := by
    have h1 : (1 - p) ^ (matchingEdges M₁ ∪ matchingEdges M₂).card * (1 - p) ^ (coloringEdges f₂).card
        = (1 - p) ^ (matchingEdges M₁).card * (1 - p) ^ ((matchingEdges M₂ ∪ coloringEdges f₂)
          \ (matchingEdges M₁ ∪ coloringEdges f₁)).card * (1 - p) ^ Ξ := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1
    have h2 : (1 - p) ^ Ξ ≠ 0 := (pow_pos h1p _).ne'
    have h3 : (1 - p) ^ (coloringEdges f₂).card ≠ 0 := (pow_pos h1p _).ne'
    field_simp
    linarith
  calc _ ≤ (1 - p) ^ (matchingEdges M₁ ∪ matchingEdges M₂).card * (Real.exp (5 * v3L n ^ 6) * Real.exp (v3q p * Ξ)) :=
        mul_le_mul_of_nonneg_left hEX (pow_pos h1p _).le
    _ = Real.exp (5 * v3L n ^ 6) * ((1 - p) ^ (matchingEdges M₁ ∪ matchingEdges M₂).card * ((1 - p) ^ Ξ)⁻¹) := by
        rw [hqe]; ring
    _ = _ := by rw [hpow]

/-- One near pair. -/
theorem near_term (S : SZ n k p) (H₁ : ColF n k p M₁ f₁) (H₂ : ColF n k p M₂ f₂) {B : ℝ} (hB : 0 < B) :
    EE n p (fun E => wgt p M₁ f₁ E * wgt p M₂ f₂ E * (pI n k p E * Kt n k p B 2 E))
      ≤ (B⁻¹ * Real.exp (5 * v3L n ^ 6) * ((1 - p) ^ (matchingEdges M₁).card
          * prodExp (edgePairs n) (rM (pp n p) M₁) (Kt n k p B 1)))
        * (((1 - p) ^ (coloringEdges f₂).card)⁻¹ * (1 - p) ^ ((matchingEdges M₂ ∪ coloringEdges f₂)
            \ (matchingEdges M₁ ∪ coloringEdges f₁)).card) := by
  have hn := S.n_pos
  have h1p : 0 < 1 - p := by linarith [S.hp1]
  have hp0 := S.hp0
  have hp6 := S.p_le_sixth
  have O₁ := S.pairOK H₁
  have O₂ := S.pairOK H₂
  obtain ⟨N0, N1⟩ := pair_le S.hp0 S.p_le_sixth O₁ O₂
  obtain ⟨y0, y1⟩ := S.a_div
  have hppd : pp n p = p + v3ACut n p / n := rfl
  have hpp : 0 ≤ pp n p ∧ pp n p ≤ 1 := by rw [hppd]; constructor <;> linarith
  unfold EE
  rw [pair_meas S.hp0 S.p_le_sixth O₁ O₂]
  set r := rb p M₁ M₂ (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) with hr
  have hr01 : Prob01 (edgePairs n) r := fun e _ => ⟨(S.rb_ur H₁ H₂ e).1, by linarith [(S.rb_ur H₁ H₂ e).2.1]⟩
  set U := coloringEdges f₁ ∪ coloringEdges f₂
  have hKt : ∀ E, Kt n k p B 2 E ≤ B⁻¹ * Kt n k p B 1 E := fun E => by
    have hR := S.Rs_pos E
    unfold Kt
    rw [pow_one, pow_two, mul_inv]
    have h1 : 0 < (Rs n k p E + B)⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hB (by linarith)) h1.le
  have s1 : prodExp (edgePairs n) r (fun E => pI n k p (E \ U) * Kt n k p B 2 (E \ U))
      ≤ B⁻¹ * prodExp (edgePairs n) r (Kt n k p B 1) := by
    rw [← pe_mul]
    refine pe_mono hr01 fun E _ => ?_
    calc _ ≤ 1 * Kt n k p B 2 (E \ U) := mul_le_mul_of_nonneg_right (pI_mem _).2 (S.Kt_pos hB 2 _).le
      _ ≤ B⁻¹ * Kt n k p B 1 (E \ U) := by rw [one_mul]; exact hKt _
      _ ≤ _ := mul_le_mul_of_nonneg_left (S.Kt_mono hB 1 Finset.sdiff_subset) (by positivity)
  have s2 : prodExp (edgePairs n) r (Kt n k p B 1) ≤ prodExp (edgePairs n) (rM (pp n p) M₁) (Kt n k p B 1) := by
    refine pe_mono_r hr01 (fun e _ => ?_) fun e _ => Or.inr ⟨?_, fun Y _ => S.Kt_mono hB 1 (Finset.subset_insert _ _)⟩
    · unfold rM; split_ifs
      · norm_num
      · exact hpp
    · rw [hr]; unfold rb rM
      by_cases h1 : e ∈ matchingEdges M₁
      · rw [ite_eq_left (Finset.mem_union_left _ h1), ite_eq_left h1]
      · rw [ite_eq_right h1]
        by_cases h2 : e ∈ matchingEdges M₁ ∪ matchingEdges M₂
        · rw [ite_eq_left h2]; exact hpp.1
        · rw [ite_eq_right h2]
          have G1 := ge_mem O₁ e
          have G2 := ge_mem O₂ e
          have bd : ∀ {M : Finset (Finset (Fin n))} {f : Fin (k - M.card) → Finset (Fin n)}, ColF n k p M f →
              ge (Vm M) (mg (Vm M) f) e ≤ 8 / 3 * ((v3ACut n p : ℝ) / n) := fun {M f} H => by
            obtain ⟨a0, a1, a2⟩ := S.mg_le H
            obtain ⟨-, -, g2⟩ := gq_facts a0 (S.mg_small H)
            have e2a : 2 * (v3ACut n p : ℝ) / n = 2 * (v3ACut n p / n) := by ring
            rw [e2a] at a1
            unfold ge; split_ifs
            · linarith
            · positivity
          have B1 := bd H₁
          have B2 := bd H₂
          set g₁ := ge (Vm M₁) (mg (Vm M₁) f₁) e
          set g₂ := ge (Vm M₂) (mg (Vm M₂) f₂) e
          set y := (v3ACut n p : ℝ) / n
          have hz0 := S.zq_facts.1
          have hd : 1 ≤ 1 + zq p * g₁ * g₂ := by
            have := mul_nonneg (mul_nonneg hz0.le G1.1) G2.1; linarith
          have hnum : 0 ≤ p * (1 + g₁) * (1 + g₂) :=
            mul_nonneg (mul_nonneg hp0.le (by linarith [G1.1])) (by linarith [G2.1])
          refine (div_le_self hnum hd).trans ?_
          rw [hppd]
          have q1 : (1 + g₁) * (1 + g₂) ≤ 1 + 6 * y := by
            have : (1 + g₁) * (1 + g₂) ≤ (1 + 8 / 3 * y) * (1 + 8 / 3 * y) :=
              mul_le_mul (by linarith) (by linarith) (by linarith [G2.1]) (by linarith)
            nlinarith
          have q2 : p * ((1 + g₁) * (1 + g₂)) ≤ p * (1 + 6 * y) := mul_le_mul_of_nonneg_left q1 hp0.le
          have q3 : p * (6 * y) ≤ 1 / 6 * (6 * y) := mul_le_mul_of_nonneg_right hp6 (by linarith)
          linarith
  have hK0 : 0 ≤ prodExp (edgePairs n) (rM (pp n p) M₁) (Kt n k p B 1) := pe_nonneg (fun e _ => by
    unfold rM; split_ifs
    · norm_num
    · exact hpp) fun E _ => (S.Kt_pos hB 1 E).le
  have s3 := s1.trans (mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ B⁻¹))
  have s4 := S.near_factor H₁ H₂
  have hEX0 : 0 ≤ prodExp (edgePairs n) r (fun E => pI n k p (E \ U) * Kt n k p B 2 (E \ U)) :=
    pe_nonneg hr01 fun E _ => mul_nonneg (pI_mem _).1 (S.Kt_pos hB 2 _).le
  calc _ ≤ (Real.exp (5 * v3L n ^ 6) * ((1 - p) ^ (matchingEdges M₁).card
        * (((1 - p) ^ (coloringEdges f₂).card)⁻¹ * (1 - p) ^ ((matchingEdges M₂ ∪ coloringEdges f₂)
            \ (matchingEdges M₁ ∪ coloringEdges f₁)).card)))
        * (B⁻¹ * prodExp (edgePairs n) (rM (pp n p) M₁) (Kt n k p B 1)) :=
        mul_le_mul (N1.trans s4) s3 hEX0 (by positivity)
    _ = _ := by ring

end SZ

end ChiGnpE2E.Corr
