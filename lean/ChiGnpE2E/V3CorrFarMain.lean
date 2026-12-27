module

public import ChiGnpE2E.V3CorrFarSum
import Mathlib.Tactic

/-!
# Far Pairs (`V3CorrFarMain`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

`far_pair`: the bound (174) of Paper 13 v4. Over a passing graph, the average over two independent
colorings that are far from each other, of the edge factor (168) times the reciprocal, is at most
`1 + n^{-0.1}` times the average of the reciprocal under independent bits.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

namespace SZ

variable {n k : ℕ} {p : ℝ} {M₁ M₂ : Finset (Finset (Fin n))} {f₁ : Fin (k - M₁.card) → Finset (Fin n)}
  {f₂ : Fin (k - M₂.card) → Finset (Fin n)}

/-- Pairs of common uncovered vertices. -/
noncomputable abbrev TT2 {n : ℕ} (M₁ M₂ : Finset (Finset (Fin n))) : Finset (Sym2 (Fin n)) :=
  indepEdges (Vm M₁ ∩ Vm M₂)

/-- Number of pairs of `V₁` inside labels of `M₂`. -/
noncomputable def beta {n : ℕ} (M₁ M₂ : Finset (Finset (Fin n))) : ℕ :=
  (indepEdges (Vm M₁) ∩ matchingEdges M₂).card

/-- The constant part of the exponent. -/
noncomputable def c0 (p φ₁ φ₂ : ℝ) {n : ℕ} (M₁ M₂ : Finset (Finset (Fin n))) : ℝ :=
  zq p * gq φ₁ * gq φ₂ * (TT2 M₁ M₂).card - zq p * gq φ₁ * beta M₁ M₂ - zq p * gq φ₂ * beta M₂ M₁

/-- The upper bound for the edge factor of a pair. -/
noncomputable def EX (p φ₁ φ₂ : ℝ) {n : ℕ} (M₁ M₂ : Finset (Finset (Fin n))) (U₁ U₂ : Finset (Sym2 (Fin n))) : ℝ :=
  Real.exp (c0 p φ₁ φ₂ M₁ M₂) * Real.exp (qpr p φ₁ φ₂ * (Xi M₁ M₂ U₁ U₂ : ℕ))
    * Real.exp (-(zq p * gq φ₂)) ^ (U₁ ∩ TT2 M₁ M₂).card * Real.exp (-(zq p * gq φ₁)) ^ (U₂ ∩ TT2 M₁ M₂).card

/-- The two full partitions are near. -/
def nr (k : ℕ) {n l₁ l₂ : ℕ} (M₁ M₂ : Finset (Finset (Fin n))) (C₁ : Fin l₁ → Finset (Fin n))
    (C₂ : Fin l₂ → Finset (Fin n)) : Prop :=
  (9 / 10 : ℝ) * n < (bm (85 / 100 * ((n : ℝ) / k)) (famOf M₁ C₁) (famOf M₂ C₂) : ℝ)

theorem card_common (S : SZ n k p) (H₁ : ColF n k p M₁ f₁) (H₂ : ColF n k p M₂ f₂) :
    (n : ℝ) - 2 / 1000 * n / v3H p ≤ ((Vm M₁ ∩ Vm M₂).card : ℝ) := by
  have h1 := Finset.card_union_add_card_inter (Vm M₁) (Vm M₂)
  have h2 : (Vm M₁ ∪ Vm M₂).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have h3 : ((Vm M₁).card : ℝ) + (Vm M₂).card ≤ n + ((Vm M₁ ∩ Vm M₂).card : ℝ) := by
    exact_mod_cast (by omega : (Vm M₁).card + (Vm M₂).card ≤ n + (Vm M₁ ∩ Vm M₂).card)
  have h4 := H₁.vH
  have h5 := H₂.vH
  have h6 : 0 ≤ (n : ℝ) / v3H p := by have := S.H_pos; positivity
  have e1 : 99 / 100000 * (n : ℝ) / v3H p = 99 / 100000 * (n / v3H p) := by ring
  have e2 : 2 / 1000 * (n : ℝ) / v3H p = 2 / 1000 * (n / v3H p) := by ring
  rw [e1] at h4 h5
  rw [e2]; linarith

theorem lab_le (hM : M₁ ∈ Mt n p) (V : Finset (Fin n)) (U : Lb M₁) : (Lp V M₁ U).card ≤ v3ACut n p :=
  (Finset.card_le_card Finset.inter_subset_right).trans
    (card_le_of_mem_labels ((mem_matchingsIn_iff.mp hM).1 U.mem))

/-- Data of a pair. -/
theorem pd_pair (S : SZ n k p) (hM₁ : M₁ ∈ Mt n p) (hM₂ : M₂ ∈ Mt n p) (H₁ : ColF n k p M₁ f₁)
    (H₂ : ColF n k p M₂ f₂) :
    PD n k p (qpr p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂)) (Vm M₁ ∩ Vm M₂).card (Vm M₁).card (Vm M₂).card
      (fun c => (f₁ c).card) (fun c => (f₂ c).card) (fun U => (Lp (Vm M₁) M₂ U).card)
      (fun U => (Lp (Vm M₂) M₁ U).card) := by
  have hkn : k ≤ n := by
    have h3 := S.s_bounds.1
    have h4 := S.s0_big
    have h5 := S.k_pos
    have h6 : (1 : ℝ) ≤ (n : ℝ) / k := by linarith
    rw [le_div_iff₀ h5] at h6
    exact_mod_cast (by linarith : (k : ℝ) ≤ n)
  obtain ⟨a0, -, a2⟩ := S.mg_le H₁
  obtain ⟨b0, -, b2⟩ := S.mg_le H₂
  obtain ⟨z0, z1, -⟩ := S.zq_facts
  obtain ⟨ρ0, ρ1, ρ2⟩ := S.rr_facts
  obtain ⟨g1, -, g2⟩ := gq_facts a0 (by linarith)
  obtain ⟨g3, -, g4⟩ := gq_facts b0 (by linarith)
  have hg0 : 0 ≤ gq (mg (Vm M₁) f₁) + gq (mg (Vm M₂) f₂) := by linarith
  refine ⟨(Nat.sub_le _ _).trans hkn, (Nat.sub_le _ _).trans hkn, ?_, ?_, H₁.hi, H₂.hi, lab_le hM₂ _, lab_le hM₁ _,
    ⟨?_, ?_⟩, Finset.card_le_card Finset.inter_subset_left, Finset.card_le_card Finset.inter_subset_right,
    H₁.vhi, H₂.vhi, S.card_common H₁ H₂⟩
  · rw [card_Lb]; exact H₁.lek.trans hkn
  · rw [card_Lb]; exact H₂.lek.trans hkn
  · unfold qpr; linarith [mul_nonneg z0.le hg0]
  · have e : qpr p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) - v3q p
        = zq p * (gq (mg (Vm M₁) f₁) + gq (mg (Vm M₂) f₂)) := by unfold qpr; ring
    rw [e]
    have hL := S.L_pos
    have h1 : zq p * (gq (mg (Vm M₁) f₁) + gq (mg (Vm M₂) f₂)) ≤ 1 * rr n :=
      mul_le_mul (by linarith) (by linarith) hg0 zero_le_one
    calc _ ≤ Real.exp (v3L n / 10 ^ 20) * (1 * Real.exp (-(999 / 1000) * v3L n)) := by
          refine mul_le_mul (S.apow (by norm_num)) (h1.trans (by gcongr)) (mul_nonneg z0.le hg0) (Real.exp_pos _).le
      _ = Real.exp (v3L n / 10 ^ 20 + -(999 / 1000) * v3L n) := by rw [one_mul, ← Real.exp_add]
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)

/-- The scale `s = n / k` satisfies the numerical conditions of the cell sums. -/
theorem s_conds (S : SZ n k p) : 4 / 5 * v3S0 n p ≤ 85 / 100 * ((n : ℝ) / k) ∧
    85 / 100 * ((n : ℝ) / k) ≤ 87 / 100 * v3S0 n p ∧ (cap n p : ℝ) < 17 / 10 * ((n : ℝ) / k) ∧ 3 < (n : ℝ) / k := by
  obtain ⟨h1, h2⟩ := S.s_bounds
  have h3 := S.s0_big
  have h4 := S.cap_cast
  have h5 := S.aCut_loc.2.1
  have h6 := S.s0_bigH
  have h7 := S.hH
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The tilts. -/
theorem tilt_facts (S : SZ n k p) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ rr n / 4) :
    0 < Real.exp (-(zq p * gq φ)) ∧ Real.exp (-(zq p * gq φ)) ≤ 1 ∧ 1 - Real.exp (-(zq p * gq φ)) ≤ rr n := by
  obtain ⟨z0, z1, -⟩ := S.zq_facts
  obtain ⟨ρ0, ρ1, -⟩ := S.rr_facts
  obtain ⟨g1, -, g2⟩ := gq_facts h0 (by linarith)
  have hg0 : 0 ≤ gq φ := h0.trans g1
  have h2 := mul_nonneg z0.le hg0
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith), ?_⟩
  have h3 := Real.add_one_le_exp (-(zq p * gq φ))
  have h4 : zq p * gq φ ≤ 1 * rr n := mul_le_mul (by linarith) (by linarith) hg0 zero_le_one
  linarith

/-- **Expansion of a far pair** into small and large specifications. -/
theorem far_expand (S : SZ n k p) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (hP : Pass n k p E)
    (hM₁ : M₁ ∈ Mt n p) (hM₂ : M₂ ∈ Mt n p) (H₁ : ColF n k p M₁ f₁) (H₂ : ColF n k p M₂ f₂) {B : ℝ} (hB : 0 < B)
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ₁ : φ₁ = mg (Vm M₁) f₁) (hφ₂ : φ₂ = mg (Vm M₂) f₂)
    (hθ₁ : θ₁ = Real.exp (-(zq p * gq φ₂))) (hθ₂ : θ₂ = Real.exp (-(zq p * gq φ₁))) :
    pavg ∅ (fun π₁ : Equiv.Perm (Nm (Vm M₁)) => pavg ∅ (fun π₂ : Equiv.Perm (Nm (Vm M₂)) =>
        if nr k M₁ M₂ (Cl f₁ π₁) (Cl f₂ π₂) then 0 else
          EX p φ₁ φ₂ M₁ M₂ (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂))
            * Ka n k p E B 2 (coloringEdges (Cl f₁ π₁) ∪ coloringEdges (Cl f₂ π₂))))
      ≤ Real.exp (c0 p φ₁ φ₂ M₁ M₂) * ((1 + Real.exp (-(2 / 10) * v3L n)) ^ 3
          * Real.exp (IC (qpr p φ₁ φ₂) (Vm M₁ ∩ Vm M₂).card (Vm M₁).card (Vm M₂).card
              (fun c => (f₁ c).card) (fun c => (f₂ c).card) (fun U => (Lp (Vm M₁) M₂ U).card)
              (fun U => (Lp (Vm M₂) M₁ U).card))
          * Jb n k p E B (TT2 M₁ M₂) θ₁ θ₂ (rate (Vm M₁) φ₁) (rate (Vm M₂) φ₂)
        + Real.exp (-(th p * Real.exp (1 / 10 * v3L n)) + Real.exp (1 / 1000 * v3L n)) * Ka n k p E B 2 ∅) := by
  have D := S.pd_pair hM₁ hM₂ H₁ H₂
  rw [← hφ₁, ← hφ₂] at D
  obtain ⟨s1, s2, s3, s4⟩ := S.s_conds
  have hq0 : 0 ≤ qpr p φ₁ φ₂ := S.q_pos.le.trans D.hq.1
  have K := S.Ka_mixed E hB one_le_two le_rfl
  have dM₁ := (mem_matchingsIn_iff.mp hM₁).2.1
  have dM₂ := (mem_matchingsIn_iff.mp hM₂).2.1
  have a1 := S.mg_le H₁
  have a2 := S.mg_le H₂
  rw [← hφ₁] at a1
  rw [← hφ₂] at a2
  obtain ⟨t10, t11, t12⟩ := S.tilt_facts a2.1 a2.2.2
  obtain ⟨t20, t21, t22⟩ := S.tilt_facts a1.1 a1.2.2
  rw [← hθ₁] at t10 t11 t12
  rw [← hθ₂] at t20 t21 t22
  set q' := qpr p φ₁ φ₂ with hq'
  set s := (n : ℝ) / k with hs
  set t₁ : Fin (k - M₁.card) → ℕ := fun c => (f₁ c).card with ht₁
  set t₂ : Fin (k - M₂.card) → ℕ := fun c => (f₂ c).card with ht₂
  set 𝒯 : Finset (Cell (k - M₁.card) (k - M₂.card) (Lb M₁) (Lb M₂) → Finset (Fin n)) := Finset.univ.filter (Adm (Vm M₁ ∩ Vm M₂) (Lp (Vm M₁) M₂) (Lp (Vm M₂) M₁) s (9 / 10 * n) t₁) with h𝒯
  set J := JJ n k p E B (TT2 M₁ M₂) θ₁ θ₂ with hJ
  set m := Real.exp (1 / 10 * v3L n) with hm
  have hJ0 : ∀ A B', 0 ≤ J A B' := fun A B' => by
    simp only [hJ, JJ]; have := (K.pos (A ∪ B')).le; positivity
  have hJ1 : ∀ A B', J A B' ≤ Ka n k p E B 2 ∅ := fun A B' => by
    simp only [hJ, JJ]
    have h1 := (K.pos (A ∪ B')).le
    have h2 : θ₁ ^ (A ∩ TT2 M₁ M₂).card ≤ 1 := pow_le_one₀ t10.le t11
    have h3 : θ₂ ^ (B' ∩ TT2 M₁ M₂).card ≤ 1 := pow_le_one₀ t20.le t21
    calc _ ≤ Ka n k p E B 2 (A ∪ B') * 1 * 1 := by gcongr
      _ ≤ _ := by rw [mul_one, mul_one]; exact K.anti_sub (Finset.empty_subset _)
  have hw0 : ∀ T : Cell (k - M₁.card) (k - M₂.card) (Lb M₁) (Lb M₂) → Finset (Fin n), 0 ≤ ∏ x, cw s q' x (T x).card :=
    fun T => Finset.prod_nonneg fun x _ => cw_nonneg hq0 _ _
  -- pointwise expansion
  have step1 : ∀ (π₁ : Equiv.Perm (Nm (Vm M₁))) (π₂ : Equiv.Perm (Nm (Vm M₂))),
      (if nr k M₁ M₂ (Cl f₁ π₁) (Cl f₂ π₂) then 0 else
          EX p φ₁ φ₂ M₁ M₂ (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂))
            * Ka n k p E B 2 (coloringEdges (Cl f₁ π₁) ∪ coloringEdges (Cl f₂ π₂)))
        ≤ Real.exp (c0 p φ₁ φ₂ M₁ M₂) * ∑ T ∈ 𝒯, (∏ x, cw s q' x (T x).card)
          * (realE f₁ yr₁ (Tr₁ T) π₁ * realE f₂ yr₂ (Tr₂ T) π₂
            * J (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂))) := by
    intro π₁ π₂
    have hR0 : 0 ≤ Real.exp (c0 p φ₁ φ₂ M₁ M₂) * ∑ T ∈ 𝒯, (∏ x, cw s q' x (T x).card)
          * (realE f₁ yr₁ (Tr₁ T) π₁ * realE f₂ yr₂ (Tr₂ T) π₂
            * J (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂))) :=
      mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun T _ => mul_nonneg (hw0 T)
        (mul_nonneg (mul_nonneg (realE_nonneg _ _ _ _) (realE_nonneg _ _ _ _)) (hJ0 _ _)))
    split_ifs with hnr
    · exact hR0
    · have hfar := not_lt.mp hnr
      have B₁ := blk_Cl H₁.blk π₁
      have B₂ := blk_Cl H₂.blk π₂
      have hA := adm_Sc dM₁ dM₂ B₁ B₂ (by linarith : 0 < s) hfar
      have ht : (fun c => (Cl f₁ π₁ c).card) = t₁ := funext fun c => card_Cl H₁.blk π₁ c
      rw [ht] at hA
      have hpt := spec_pointwise hq0 hA
      rw [xi_eq dM₁ dM₂ B₁ B₂] at hpt
      have hJv := hJ0 (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂))
      have hEX : EX p φ₁ φ₂ M₁ M₂ (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂))
            * Ka n k p E B 2 (coloringEdges (Cl f₁ π₁) ∪ coloringEdges (Cl f₂ π₂))
          = Real.exp (c0 p φ₁ φ₂ M₁ M₂) * (Real.exp (q' * ((Xi M₁ M₂ (coloringEdges (Cl f₁ π₁))
              (coloringEdges (Cl f₂ π₂)) : ℕ) : ℝ)) * J (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂))) := by
        simp only [hJ, JJ, EX, hθ₁, hθ₂, hq']; ring
      rw [hEX]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine (mul_le_mul_of_nonneg_right hpt hJv).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun T _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hJv) (hw0 T)
      exact real_split T π₁ π₂
  -- one specification
  set Φ : (Cell (k - M₁.card) (k - M₂.card) (Lb M₁) (Lb M₂) → ℕ) → ℝ := Ph s q' (Vm M₁).card (Vm M₂).card t₁ t₂ with hΦ
  have hΦ0 : ∀ h, 0 ≤ Φ h := fun h => Ph_nonneg hq0 _ _ _ _ _
  set Jv := Jb n k p E B (TT2 M₁ M₂) θ₁ θ₂ (rate (Vm M₁) φ₁) (rate (Vm M₂) φ₂) with hJv
  have hJv0 : 0 ≤ Jv := by
    have p1 := S.rate_prob H₁
    have p2 := S.rate_prob H₂
    rw [← hφ₁] at p1
    rw [← hφ₂] at p2
    exact pe_nonneg p1 fun b₁ _ => pe_nonneg p2 fun b₂ _ => hJ0 _ _
  set δ := 1 + Real.exp (-(2 / 10) * v3L n) with hδ
  have step2 : ∀ T ∈ 𝒯, (∏ x, cw s q' x (T x).card) * pavg ∅ (fun π₁ : Equiv.Perm (Nm (Vm M₁)) =>
        pavg ∅ (fun π₂ : Equiv.Perm (Nm (Vm M₂)) => realE f₁ yr₁ (Tr₁ T) π₁ * realE f₂ yr₂ (Tr₂ T) π₂
          * J (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂))))
      ≤ Φ (fun x => (T x).card) * ((if ((∑ x, (T x).card : ℕ) : ℝ) ≤ m then δ ^ 2 * Jv else 0)
        + Real.exp (-(th p * m)) * Ka n k p E B 2 ∅ * Real.exp (th p) ^ (∑ x, (T x).card)) := by
    intro T hT
    have A := (Finset.mem_filter.mp hT).2
    have hprob := prob_spec H₁.blk H₂.blk (s := s) hq0 A.dis
    set G₁ := pavg ∅ (realE (V := Vm M₁) f₁ yr₁ (Tr₁ T)) with hG₁
    set G₂ := pavg ∅ (realE (V := Vm M₂) f₂ yr₂ (Tr₂ T)) with hG₂
    have hG10 : 0 ≤ G₁ := pavg_nonneg fun π _ => realE_nonneg _ _ _ _
    have hG20 : 0 ≤ G₂ := pavg_nonneg fun π _ => realE_nonneg _ _ _ _
    have hKe := (K.pos ∅).le
    have hexp0 : 0 ≤ Real.exp (-(th p * m)) * Ka n k p E B 2 ∅ * Real.exp (th p) ^ (∑ x, (T x).card) := by
      positivity
    by_cases hsm : ((∑ x, (T x).card : ℕ) : ℝ) ≤ m
    · rw [ite_eq_left hsm]
      have hc1 : ((Finset.univ.biUnion (Tr₁ T)).card : ℝ) ≤ m := by
        refine le_trans (Nat.cast_le.mpr (Finset.card_biUnion_le.trans ?_)) hsm
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [Tr₁]; omega
      have hc2 : ((Finset.univ.biUnion (Tr₂ T)).card : ℝ) ≤ m := by
        refine le_trans (Nat.cast_le.mpr (Finset.card_biUnion_le.trans ?_)) hsm
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [Tr₂]; omega
      have h2 := S.two_events hE hP H₁ H₂ hB (TT2 M₁ M₂) t10 t11 t12 t20 t21 t22 hc1 hc2
        (realE_nonneg f₁ yr₁ (Tr₁ T)) (realE_nonneg f₂ yr₂ (Tr₂ T)) (realE_local f₁ yr₁ (Tr₁ T))
        (realE_local f₂ yr₂ (Tr₂ T))
      rw [← hφ₁, ← hφ₂] at h2
      calc _ ≤ (∏ x, cw s q' x (T x).card) * (δ ^ 2 * (G₁ * G₂) * Jv) := mul_le_mul_of_nonneg_left h2 (hw0 T)
        _ = ((∏ x, cw s q' x (T x).card) * (G₁ * G₂)) * (δ ^ 2 * Jv) := by ring
        _ ≤ Φ (fun x => (T x).card) * (δ ^ 2 * Jv) := mul_le_mul_of_nonneg_right hprob (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (hΦ0 _)
    · rw [ite_eq_right hsm, zero_add]
      have h3 : pavg ∅ (fun π₁ : Equiv.Perm (Nm (Vm M₁)) =>
          pavg ∅ (fun π₂ : Equiv.Perm (Nm (Vm M₂)) => realE f₁ yr₁ (Tr₁ T) π₁ * realE f₂ yr₂ (Tr₂ T) π₂
          * J (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂)))) ≤ G₁ * G₂ * Ka n k p E B 2 ∅ := by
        calc _ ≤ pavg ∅ (fun π₁ : Equiv.Perm (Nm (Vm M₁)) => pavg ∅ (fun π₂ : Equiv.Perm (Nm (Vm M₂)) =>
              (Ka n k p E B 2 ∅ * realE f₁ yr₁ (Tr₁ T) π₁) * realE f₂ yr₂ (Tr₂ T) π₂)) := by
              refine pavg_mono fun π₁ _ => pavg_mono fun π₂ _ => ?_
              refine (mul_le_mul_of_nonneg_left (hJ1 _ _) (mul_nonneg (realE_nonneg _ _ _ _)
                (realE_nonneg _ _ _ _))).trans (le_of_eq (by ring))
          _ = pavg ∅ (fun π₁ : Equiv.Perm (Nm (Vm M₁)) => (Ka n k p E B 2 ∅ * G₂) * realE f₁ yr₁ (Tr₁ T) π₁) :=
              pavg_congr fun π₁ _ => by rw [pavg_const_mul, hG₂]; ring
          _ = _ := by rw [pavg_const_mul, hG₁]; ring
      have h4 : 1 ≤ Real.exp (-(th p * m)) * Real.exp (th p) ^ (∑ x, (T x).card) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have := mul_le_mul_of_nonneg_left (not_le.mp hsm).le S.th_pos.le
        linarith
      calc _ ≤ (∏ x, cw s q' x (T x).card) * (G₁ * G₂ * Ka n k p E B 2 ∅) := mul_le_mul_of_nonneg_left h3 (hw0 T)
        _ = ((∏ x, cw s q' x (T x).card) * (G₁ * G₂)) * Ka n k p E B 2 ∅ := by ring
        _ ≤ Φ (fun x => (T x).card) * Ka n k p E B 2 ∅ := mul_le_mul_of_nonneg_right hprob hKe
        _ ≤ Φ (fun x => (T x).card) * (Ka n k p E B 2 ∅
              * (Real.exp (-(th p * m)) * Real.exp (th p) ^ (∑ x, (T x).card))) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hKe h4) (hΦ0 _)
        _ = _ := by ring
  -- the sums over specifications
  set w := (Vm M₁ ∩ Vm M₂).card with hw
  have hJ₁ : (Finset.univ.biUnion (Lp (Vm M₁) M₂)).card ≤ (Vm M₁).card - w := by
    have h1 : Finset.univ.biUnion (Lp (Vm M₁) M₂) ⊆ Vm M₁ \ (Vm M₁ ∩ Vm M₂) := by
      refine Finset.biUnion_subset.mpr fun U _ x hx => ?_
      obtain ⟨h2, h3⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_sdiff.mpr ⟨h2, fun h4 => Finset.disjoint_left.mp (lab_disj U.mem) h3 (Finset.mem_inter.mp h4).2⟩
    exact (Finset.card_le_card h1).trans (by rw [Finset.card_sdiff_of_subset Finset.inter_subset_left])
  have hJ₂ : (Finset.univ.biUnion (Lp (Vm M₂) M₁)).card ≤ (Vm M₂).card - w := by
    have h1 : Finset.univ.biUnion (Lp (Vm M₂) M₁) ⊆ Vm M₂ \ (Vm M₁ ∩ Vm M₂) := by
      refine Finset.biUnion_subset.mpr fun U _ x hx => ?_
      obtain ⟨h2, h3⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_sdiff.mpr ⟨h2, fun h4 => Finset.disjoint_left.mp (lab_disj U.mem) h3 (Finset.mem_inter.mp h4).1⟩
    exact (Finset.card_le_card h1).trans (by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right])
  have hMom : Mom k n p t₁ := fun τ hτ => H₁.mom τ hτ
  have sumS := S.small_spec D (B := 9 / 10 * n) s4 ((Vm M₁).card - w) ((Vm M₂).card - w)
  have sumL := S.large_spec D hMom (Nat.sub_le _ _) s1 s2 s3 (le_refl (9 / 10 * (n : ℝ)))
  have psiS := phi_sum (W := Vm M₁ ∩ Vm M₂) (B₁ := Lp (Vm M₁) M₂) (B₂ := Lp (Vm M₂) M₁) (s := s) (B := 9 / 10 * n)
    (t₁ := t₁) (t₂ := t₂) (v₁ := (Vm M₁).card) (v₂ := (Vm M₂).card) hq0 hJ₁ hJ₂
    (ψ := fun j => if (j : ℝ) ≤ m then 1 else 0) (fun j => by split_ifs <;> norm_num)
  have psiL := phi_sum (W := Vm M₁ ∩ Vm M₂) (B₁ := Lp (Vm M₁) M₂) (B₂ := Lp (Vm M₂) M₁) (s := s) (B := 9 / 10 * n)
    (t₁ := t₁) (t₂ := t₂) (v₁ := (Vm M₁).card) (v₂ := (Vm M₂).card) hq0 hJ₁ hJ₂
    (ψ := fun j => Real.exp (th p) ^ j) (fun j => by positivity)
  have psiS' : ∑ T ∈ 𝒯, Φ (fun x => (T x).card) * (if ((∑ x, (T x).card : ℕ) : ℝ) ≤ m then 1 else 0)
      ≤ δ * Real.exp (IC q' w (Vm M₁).card (Vm M₂).card t₁ t₂ (fun U => (Lp (Vm M₁) M₂ U).card)
              (fun U => (Lp (Vm M₂) M₁ U).card)) := by
    refine psiS.trans (le_trans (le_of_eq ?_) sumS)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs
    · rw [mul_one]
    · rw [mul_zero, zero_mul]
  have hKe := (K.pos ∅).le
  -- conclusion
  have hswap : pavg ∅ (fun π₁ : Equiv.Perm (Nm (Vm M₁)) => pavg ∅ (fun π₂ : Equiv.Perm (Nm (Vm M₂)) =>
        Real.exp (c0 p φ₁ φ₂ M₁ M₂) * ∑ T ∈ 𝒯, (∏ x, cw s q' x (T x).card)
          * (realE f₁ yr₁ (Tr₁ T) π₁ * realE f₂ yr₂ (Tr₂ T) π₂
            * J (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂)))))
      = Real.exp (c0 p φ₁ φ₂ M₁ M₂) * ∑ T ∈ 𝒯, (∏ x, cw s q' x (T x).card) * pavg ∅
        (fun π₁ : Equiv.Perm (Nm (Vm M₁)) => pavg ∅ (fun π₂ : Equiv.Perm (Nm (Vm M₂)) =>
          realE f₁ yr₁ (Tr₁ T) π₁ * realE f₂ yr₂ (Tr₂ T) π₂
          * J (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂)))) := by
    simp_rw [pavg_const_mul, pavg_sum, pavg_const_mul]
  refine (pavg_mono fun π₁ _ => pavg_mono fun π₂ _ => step1 π₁ π₂).trans ?_
  rw [hswap]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum step2).trans ?_) (Real.exp_pos _).le
  have e5 : ∀ T : Cell (k - M₁.card) (k - M₂.card) (Lb M₁) (Lb M₂) → Finset (Fin n),
      Φ (fun x => (T x).card) * ((if ((∑ x, (T x).card : ℕ) : ℝ) ≤ m then δ ^ 2 * Jv else 0)
        + Real.exp (-(th p * m)) * Ka n k p E B 2 ∅ * Real.exp (th p) ^ (∑ x, (T x).card))
      = (δ ^ 2 * Jv) * (Φ (fun x => (T x).card) * (if ((∑ x, (T x).card : ℕ) : ℝ) ≤ m then 1 else 0))
        + (Real.exp (-(th p * m)) * Ka n k p E B 2 ∅)
          * (Φ (fun x => (T x).card) * Real.exp (th p) ^ (∑ x, (T x).card)) := fun T => by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun T _ => e5 T, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hδ0 : 0 ≤ δ := by positivity
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left psiS' (by positivity)).trans (le_of_eq (by ring))
  · refine (mul_le_mul_of_nonneg_left (psiL.trans sumL) (by positivity)).trans (le_of_eq ?_)
    rw [Real.exp_add]; ring

end SZ

end ChiGnpE2E.Corr
