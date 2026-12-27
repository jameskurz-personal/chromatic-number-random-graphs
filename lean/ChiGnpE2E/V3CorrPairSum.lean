module

public import ChiGnpE2E.V3CorrPairMeas
import Mathlib.Tactic

/-!
# The Second Moment over Far Pairs (`V3CorrPairSum`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

`far_total`: the far pairs contribute at most `(1 + n^{-0.05}) E[U²]` to `E[Y²]`. The sum over all pairs of
matchings is `R²` in the graph with independent pairs, by `sum_pairs`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

section Pair

variable {n l₁ l₂ : ℕ} {p : ℝ} {M₁ M₂ : Finset (Finset (Fin n))} {f₁ : Fin l₁ → Finset (Fin n)}
  {f₂ : Fin l₂ → Finset (Fin n)}

/-- **Change of measure for a pair.** -/
theorem pair_meas (hp0 : 0 < p) (hp1 : p ≤ 1 / 6) (H₁ : PairOK n p M₁ f₁) (H₂ : PairOK n p M₂ f₂)
    (Φ : Finset (Sym2 (Fin n)) → ℝ) :
    prodExp (edgePairs n) (fun _ => p) (fun E => wgt p M₁ f₁ E * wgt p M₂ f₂ E * Φ E)
      = (∏ e ∈ edgePairs n, Nn p M₁ M₂ f₁ f₂ e)
        * prodExp (edgePairs n) (rb p M₁ M₂ (mg (Vm M₁) f₁) (mg (Vm M₂) f₂))
          (fun E => Φ (E \ (coloringEdges f₁ ∪ coloringEdges f₂))) := by
  have hN := fun e => Nn_facts hp0 hp1 H₁ H₂ e
  unfold wgt
  simp_rw [lik_mul]
  rw [pe_lik (N := Nn p M₁ M₂ f₁ f₂) (fun e _ => rfl) (fun e _ => (hN e).1.ne') Φ, pe_del]
  congr 1
  refine pe_congr_r (fun e _ => ?_) Φ
  have h1p : 1 - p ≠ 0 := by linarith
  have a1 := aP_eq (by linarith [H₁.g1]) e (M := M₁) (f := f₁)
  have a2 := aP_eq (by linarith [H₂.g1]) e (M := M₂) (f := f₂)
  by_cases hU : e ∈ coloringEdges f₁ ∪ coloringEdges f₂
  · rw [ite_eq_left hU]
    have : aP M₁ f₁ e * aP M₂ f₂ e = 0 := by
      rcases Finset.mem_union.mp hU with h | h
      · rw [a1]; split_ifs <;> simp
      · rw [a2]; split_ifs <;> simp
    rw [this]; simp
  · rw [ite_eq_right hU]
    rw [Finset.mem_union, not_or] at hU
    unfold rb
    by_cases hB : e ∈ matchingEdges M₁ ∪ matchingEdges M₂
    · rw [ite_eq_left hB]
      have : aP M₁ f₁ e * aP M₂ f₂ e = 0 := by
        rcases Finset.mem_union.mp hB with h | h
        · rw [a1, ite_eq_left h]; simp
        · rw [a2, ite_eq_left h]; simp
      rw [this]; simp
    · rw [ite_eq_right hB]
      rw [Finset.mem_union, not_or] at hB
      have b1 := bP_eq (by linarith : p < 1) (by linarith [H₁.g1]) e (M := M₁) (f := f₁)
      have b2 := bP_eq (by linarith : p < 1) (by linarith [H₂.g1]) e (M := M₂) (f := f₂)
      rw [ite_eq_right hB.1, ite_eq_right hU.1] at a1 b1
      rw [ite_eq_right hB.2, ite_eq_right hU.2] at a2 b2
      have hNe : Nn p M₁ M₂ f₁ f₂ e = 1 + zq p * ge (Vm M₁) (mg (Vm M₁) f₁) e * ge (Vm M₂) (mg (Vm M₂) f₂) e := by
        unfold Nn; rw [a1, a2, b1, b2]; unfold zq; field_simp; ring
      rw [hNe, a1, a2]
      congr 1; ring

/-- **The edge factor of a pair**, Lemma 14.6. -/
theorem pair_le (hp0 : 0 < p) (hp1 : p ≤ 1 / 6) (H₁ : PairOK n p M₁ f₁) (H₂ : PairOK n p M₂ f₂) :
    0 < ∏ e ∈ edgePairs n, Nn p M₁ M₂ f₁ f₂ e ∧
    ∏ e ∈ edgePairs n, Nn p M₁ M₂ f₁ f₂ e ≤ (1 - p) ^ (matchingEdges M₁ ∪ matchingEdges M₂).card
      * SZ.EX p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) M₁ M₂ (coloringEdges f₁) (coloringEdges f₂) := by
  have hN := fun e => Nn_facts hp0 hp1 H₁ H₂ e
  refine ⟨Finset.prod_pos fun e _ => (hN e).1, ?_⟩
  refine (Finset.prod_le_prod₀ (fun e _ => (hN e).1.le) fun e _ => (hN e).2).trans (le_of_eq ?_)
  have hU1 : coloringEdges f₁ ⊆ edgePairs n := coloringEdges_subset_edgePairs f₁
  have hU2 : coloringEdges f₂ ⊆ edgePairs n := coloringEdges_subset_edgePairs f₂
  have hB : matchingEdges M₁ ∪ matchingEdges M₂ ⊆ edgePairs n := Finset.union_subset (mE_sub _) (mE_sub _)
  have e0 : ∏ e ∈ edgePairs n, (if e ∈ matchingEdges M₁ ∪ matchingEdges M₂ then 1 - p else 1)
      = (1 - p) ^ (matchingEdges M₁ ∪ matchingEdges M₂).card := by
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 2; ext e; simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hB h, h⟩⟩
  simp only [Finset.prod_mul_distrib]
  rw [e0, prod_exp_ind (Finset.inter_subset_left.trans hU1), prod_exp_ind (Finset.inter_subset_left.trans hU1),
    prod_exp_ind (Finset.inter_subset_left.trans hU2), prod_exp_ind (iE_sub _),
    prod_exp_ind (Finset.inter_subset_left.trans hU1), prod_exp_ind (Finset.inter_subset_left.trans hU2),
    prod_exp_ind (Finset.inter_subset_left.trans (iE_sub _)), prod_exp_ind (Finset.inter_subset_left.trans (iE_sub _))]
  congr 1
  unfold SZ.EX SZ.c0 SZ.beta Xi
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
  simp only [← Real.exp_add]
  congr 1
  push_cast; ring

end Pair

theorem pavg_avgHC {n l : ℕ} {α : Type*} [Fintype α] (P : Finset (α × α)) {V : Finset (Fin n)} {supp : Finset ℕ}
    {m : ℕ → ℕ} (F : Equiv.Perm α → (Fin l → Finset (Fin n)) → ℝ) :
    pavg P (fun π => avgHC V l supp m (F π)) = avgHC V l supp m (fun f => pavg P (fun π => F π f)) := by
  unfold pavg avgHC
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun π _ => by rw [div_right_comm]

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- Averages over two colorings as averages over two permutations. -/
theorem avM_two (M₁ M₂ : Finset (Finset (Fin n))) (Ψ : (Fin (k - M₁.card) → Finset (Fin n)) →
    (Fin (k - M₂.card) → Finset (Fin n)) → ℝ) :
    avM n k p M₁ (fun f₁ => avM n k p M₂ (fun f₂ => Ψ f₁ f₂))
      = avM n k p M₁ (fun f₁ => avM n k p M₂ (fun f₂ => pavg ∅ (fun π₁ : Equiv.Perm (Nm (Vm M₁)) =>
          pavg ∅ (fun π₂ : Equiv.Perm (Nm (Vm M₂)) => Ψ (Cl f₁ π₁) (Cl f₂ π₂))))) := by
  unfold avM
  rw [avgHC_perm]
  refine avgHC_congr fun f₁ _ => ?_
  rw [← pavg_avgHC]
  exact pavg_congr fun π₁ _ => avgHC_perm _ _ _

/-- Sums over pairs of matchings. -/
theorem sum_pairs (S : SZ n k p) (Φ : Finset (Sym2 (Fin n)) → ℝ) :
    ∑ M₁ ∈ Mt n p, ∑ M₂ ∈ Mt n p, wt n k p M₁ * wt n k p M₂
        * ((1 - p) ^ (matchingEdges M₁ ∪ matchingEdges M₂).card * prodExp (edgePairs n) (rM p (M₁ ∪ M₂)) Φ)
      = EE n p (fun E => Rs n k p E ^ 2 * Φ E) := by
  have h1 : ∀ M₁ M₂ : Finset (Finset (Fin n)), matchingEdges M₁ ∪ matchingEdges M₂ = matchingEdges (M₁ ∪ M₂) :=
    fun M₁ M₂ => by unfold matchingEdges; rw [Finset.union_biUnion]
  have h2 : ∀ M₁ M₂ : Finset (Finset (Fin n)), wt n k p M₁ * wt n k p M₂
        * ((1 - p) ^ (matchingEdges M₁ ∪ matchingEdges M₂).card * prodExp (edgePairs n) (rM p (M₁ ∪ M₂)) Φ)
      = EE n p (fun E => ((if Disjoint E (matchingEdges M₁) then wt n k p M₁ else 0)
          * (if Disjoint E (matchingEdges M₂) then wt n k p M₂ else 0)) * Φ E) := fun M₁ M₂ => by
    rw [h1, plant_ind S.hp1, ← pe_mul]
    refine pe_congr fun E _ => ?_
    rw [← h1]
    simp only [Finset.disjoint_union_right]
    by_cases a : Disjoint E (matchingEdges M₁) <;> by_cases b : Disjoint E (matchingEdges M₂) <;> simp [a, b]
  simp_rw [h2]
  unfold EE
  simp_rw [← pe_sum]
  refine pe_congr fun E _ => ?_
  rw [Rs_sum, pow_two, Finset.sum_mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun M₁ _ => by rw [Finset.sum_mul]

variable {M₁ M₂ : Finset (Finset (Fin n))} {f₁ : Fin (k - M₁.card) → Finset (Fin n)}
  {f₂ : Fin (k - M₂.card) → Finset (Fin n)}

theorem pairOK (S : SZ n k p) (H₁ : ColF n k p M₁ f₁) : PairOK n p M₁ f₁ :=
  ⟨H₁.blk, (S.mg_le H₁).1, S.mg_small H₁⟩

/-- After both sets of bits the density is at most `p`. -/
theorem rb_ur (S : SZ n k p) (H₁ : ColF n k p M₁ f₁) (H₂ : ColF n k p M₂ f₂) (e : Sym2 (Fin n)) :
    0 ≤ rb p M₁ M₂ (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) e ∧ rb p M₁ M₂ (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) e ≤ 1 / 3 ∧
      rb p M₁ M₂ (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) e
        * (1 - ur (rate (Vm M₁) (mg (Vm M₁) f₁)) (rate (Vm M₂) (mg (Vm M₂) f₂)) e) ≤ rM p (M₁ ∪ M₂) e := by
  have hp0 := S.hp0
  have hp1 := S.p_le_sixth
  obtain ⟨z0, z1, -⟩ := S.zq_facts
  have G1 := ge_mem (S.pairOK H₁) e
  have G2 := ge_mem (S.pairOK H₂) e
  have R1 := S.rate_le H₁ e
  have R2 := S.rate_le H₂ e
  have hρ := S.rr_facts.2.1
  have hB : e ∈ matchingEdges (M₁ ∪ M₂) ↔ e ∈ matchingEdges M₁ ∪ matchingEdges M₂ := by
    unfold matchingEdges; rw [Finset.union_biUnion]
  have key : ∀ {M : Finset (Finset (Fin n))} {f : Fin (k - M.card) → Finset (Fin n)}, ColF n k p M f →
      (1 + ge (Vm M) (mg (Vm M) f) e) * (1 - rate (Vm M) (mg (Vm M) f) e) = 1 := fun {M f} H => by
    have h1 := S.mg_small H
    have h2 : 1 - mg (Vm M) f ≠ 0 := by linarith
    unfold ge rate gq
    split_ifs
    · field_simp; ring
    · ring
  have k1 := key H₁
  have k2 := key H₂
  unfold rb rM ur
  by_cases h : e ∈ matchingEdges M₁ ∪ matchingEdges M₂
  · rw [ite_eq_left h, ite_eq_left (hB.mpr h)]; norm_num
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hB.mp h')]
    set g₁ := ge (Vm M₁) (mg (Vm M₁) f₁) e
    set g₂ := ge (Vm M₂) (mg (Vm M₂) f₂) e
    set r₁ := rate (Vm M₁) (mg (Vm M₁) f₁) e
    set r₂ := rate (Vm M₂) (mg (Vm M₂) f₂) e
    have hz : 0 ≤ zq p * g₁ * g₂ := mul_nonneg (mul_nonneg z0.le G1.1) G2.1
    have hd : 0 < 1 + zq p * g₁ * g₂ := by linarith
    have hnum : 0 ≤ p * (1 + g₁) * (1 + g₂) :=
      mul_nonneg (mul_nonneg hp0.le (by linarith [G1.1])) (by linarith [G2.1])
    refine ⟨div_nonneg hnum hd.le, ?_, ?_⟩
    · rw [div_le_iff₀ hd]
      have a1 : p * (1 + g₁) ≤ 1 / 6 * (4 / 3) := mul_le_mul hp1 (by linarith [G1.2]) (by linarith [G1.1]) (by norm_num)
      have a2 : p * (1 + g₁) * (1 + g₂) ≤ 1 / 6 * (4 / 3) * (4 / 3) :=
        mul_le_mul a1 (by linarith [G2.2]) (by linarith [G2.1]) (by norm_num)
      linarith
    · have e1 : p * (1 + g₁) * (1 + g₂) / (1 + zq p * g₁ * g₂) * (1 - (1 - (1 - r₁) * (1 - r₂)))
          = p / (1 + zq p * g₁ * g₂) := by
        have : p * (1 + g₁) * (1 + g₂) * (1 - (1 - (1 - r₁) * (1 - r₂)))
            = p * (((1 + g₁) * (1 - r₁)) * ((1 + g₂) * (1 - r₂))) := by ring
        rw [div_mul_eq_mul_div, this, k1, k2]; ring
      rw [e1]
      exact div_le_self hp0.le (by linarith)

/-- One far pair. -/
theorem far_term (S : SZ n k p) (hM₁ : M₁ ∈ Mt n p) (hM₂ : M₂ ∈ Mt n p) (H₁ : ColF n k p M₁ f₁)
    (H₂ : ColF n k p M₂ f₂) {B : ℝ} (hB : 0 < B) :
    pavg ∅ (fun π₁ : Equiv.Perm (Nm (Vm M₁)) => pavg ∅ (fun π₂ : Equiv.Perm (Nm (Vm M₂)) =>
        if nr k M₁ M₂ (Cl f₁ π₁) (Cl f₂ π₂) then 0 else
          EE n p (fun E => wgt p M₁ (Cl f₁ π₁) E * wgt p M₂ (Cl f₂ π₂) E * (pI n k p E * Kt n k p B 2 E))))
      ≤ (1 + Real.exp (-(5 / 100) * v3L n)) * ((1 - p) ^ (matchingEdges M₁ ∪ matchingEdges M₂).card
          * prodExp (edgePairs n) (rM p (M₁ ∪ M₂)) (Kt n k p B 2)) := by
  have h1p : 0 < 1 - p := by linarith [S.hp1]
  set P := (1 - p) ^ (matchingEdges M₁ ∪ matchingEdges M₂).card with hPdef
  have hP0 : 0 < P := pow_pos h1p _
  set r := rb p M₁ M₂ (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) with hr
  have hr01 : Prob01 (edgePairs n) r := fun e _ => ⟨(S.rb_ur H₁ H₂ e).1, by linarith [(S.rb_ur H₁ H₂ e).2.1]⟩
  -- pointwise bound
  have step1 : ∀ (π₁ : Equiv.Perm (Nm (Vm M₁))) (π₂ : Equiv.Perm (Nm (Vm M₂))),
      (if nr k M₁ M₂ (Cl f₁ π₁) (Cl f₂ π₂) then 0 else
          EE n p (fun E => wgt p M₁ (Cl f₁ π₁) E * wgt p M₂ (Cl f₂ π₂) E * (pI n k p E * Kt n k p B 2 E)))
      ≤ prodExp (edgePairs n) r (fun E => P * (pI n k p E * (if nr k M₁ M₂ (Cl f₁ π₁) (Cl f₂ π₂) then 0 else
          EX p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) M₁ M₂ (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂))
            * Ka n k p E B 2 (coloringEdges (Cl f₁ π₁) ∪ coloringEdges (Cl f₂ π₂))))) := by
    intro π₁ π₂
    split_ifs with hnr
    · simp only [mul_zero]; rw [pe_const]
    · have O₁ := S.pairOK (colF_Cl H₁ π₁)
      have O₂ := S.pairOK (colF_Cl H₂ π₂)
      unfold EE
      rw [pair_meas S.hp0 S.p_le_sixth O₁ O₂, mg_Cl H₁, mg_Cl H₂]
      obtain ⟨N0, N1⟩ := pair_le S.hp0 S.p_le_sixth O₁ O₂
      rw [mg_Cl H₁, mg_Cl H₂] at N1
      rw [← hr]
      set N := ∏ e ∈ edgePairs n, Nn p M₁ M₂ (Cl f₁ π₁) (Cl f₂ π₂) e
      set X := EX p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) M₁ M₂ (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂))
      have hX0 : 0 ≤ X := by simp only [X, EX]; positivity
      rw [← pe_mul]
      refine pe_mono hr01 fun E hE => ?_
      set U := coloringEdges (Cl f₁ π₁) ∪ coloringEdges (Cl f₂ π₂)
      have c1 := S.Ka_ge hE hB 2 U
      have c2 : pI n k p (E \ U) ≤ pI n k p E := by
        unfold pI
        by_cases hq : Pass n k p (E \ U)
        · rw [ite_eq_left hq, ite_eq_left (S.pass_mono Finset.sdiff_subset hq)]
        · rw [ite_eq_right hq]; split_ifs <;> norm_num
      have c3 := (S.Kt_pos hB 2 (E \ U)).le
      have c4 : 0 ≤ pI n k p (E \ U) := (pI_mem _).1
      have c5 : pI n k p (E \ U) * Kt n k p B 2 (E \ U) ≤ pI n k p E * Ka n k p E B 2 U :=
        mul_le_mul c2 c1 c3 (pI_mem _).1
      calc _ ≤ (P * X) * (pI n k p E * Ka n k p E B 2 U) :=
            mul_le_mul N1 c5 (mul_nonneg c4 c3) (mul_nonneg hP0.le hX0)
        _ = _ := by ring
  refine (pavg_mono fun π₁ _ => pavg_mono fun π₂ _ => step1 π₁ π₂).trans ?_
  simp_rw [pavg_pe]
  -- the far bound for passing graphs
  have step2 : prodExp (edgePairs n) r (fun E => pavg ∅ (fun π₁ : Equiv.Perm (Nm (Vm M₁)) =>
        pavg ∅ (fun π₂ : Equiv.Perm (Nm (Vm M₂)) => P * (pI n k p E * (if nr k M₁ M₂ (Cl f₁ π₁) (Cl f₂ π₂) then 0
          else EX p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) M₁ M₂ (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂))
            * Ka n k p E B 2 (coloringEdges (Cl f₁ π₁) ∪ coloringEdges (Cl f₂ π₂)))))))
      ≤ prodExp (edgePairs n) r (fun E => (P * (1 + Real.exp (-(5 / 100) * v3L n)))
          * prodExp (edgePairs n) (ur (rate (Vm M₁) (mg (Vm M₁) f₁)) (rate (Vm M₂) (mg (Vm M₂) f₂)))
            (fun D => Kt n k p B 2 (E \ D))) := by
    refine pe_mono hr01 fun E hE => ?_
    simp_rw [pavg_const_mul]
    have hQ : 0 ≤ prodExp (edgePairs n) (ur (rate (Vm M₁) (mg (Vm M₁) f₁)) (rate (Vm M₂) (mg (Vm M₂) f₂)))
            (fun D => Kt n k p B 2 (E \ D)) :=
      pe_nonneg (fun e _ => ⟨(S.ur_le H₁ H₂ e).1, (S.ur_le H₁ H₂ e).2.trans S.rr_facts.2.1⟩)
        fun D _ => (S.Kt_pos hB 2 _).le
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hP0.le
    by_cases hP : Pass n k p E
    · have : pI n k p E = 1 := ite_eq_left hP
      rw [this, one_mul]
      exact S.far_pair hE hP hM₁ hM₂ H₁ H₂ hB
    · have : pI n k p E = 0 := ite_eq_right hP
      rw [this, zero_mul]
      exact mul_nonneg (by positivity) hQ
  refine step2.trans ?_
  rw [pe_mul, pe_thin2]
  have step3 : prodExp (edgePairs n) (fun e => r e * (1 - ur (rate (Vm M₁) (mg (Vm M₁) f₁))
      (rate (Vm M₂) (mg (Vm M₂) f₂)) e)) (Kt n k p B 2) ≤ prodExp (edgePairs n) (rM p (M₁ ∪ M₂)) (Kt n k p B 2) := by
    refine pe_mono_r (fun e he => ?_) (fun e _ => ?_) fun e _ => Or.inr ⟨(S.rb_ur H₁ H₂ e).2.2, fun Y _ =>
      S.Kt_mono hB 2 (Finset.subset_insert _ _)⟩
    · have u1 := S.ur_le H₁ H₂ e
      have u2 := hr01 e he
      have u3 := S.rr_facts.2.1
      constructor
      · exact mul_nonneg u2.1 (by linarith)
      · exact (mul_le_mul u2.2 (by linarith : _ ≤ (1 : ℝ)) (by linarith) zero_le_one).trans (le_of_eq (one_mul 1))
    · unfold rM; have := S.hp0; have := S.hp1
      split_ifs <;> constructor <;> linarith
  refine (mul_le_mul_of_nonneg_left step3 (by positivity)).trans (le_of_eq (by ring))

/-- The far part of `E[Z² 1_{pass} (R + B)^{-2}]`. -/
noncomputable def FarS (n k : ℕ) (p B : ℝ) : ℝ :=
  ∑ M₁ ∈ Mt n p, ∑ M₂ ∈ Mt n p, wt n k p M₁ * wt n k p M₂ * avM n k p M₁ (fun f₁ => avM n k p M₂ (fun f₂ =>
    if nr k M₁ M₂ f₁ f₂ then 0 else
      EE n p (fun E => wgt p M₁ f₁ E * wgt p M₂ f₂ E * (pI n k p E * Kt n k p B 2 E))))

/-- The near part. -/
noncomputable def NearS (n k : ℕ) (p B : ℝ) : ℝ :=
  ∑ M₁ ∈ Mt n p, ∑ M₂ ∈ Mt n p, wt n k p M₁ * wt n k p M₂ * avM n k p M₁ (fun f₁ => avM n k p M₂ (fun f₂ =>
    if nr k M₁ M₂ f₁ f₂ then
      EE n p (fun E => wgt p M₁ f₁ E * wgt p M₂ f₂ E * (pI n k p E * Kt n k p B 2 E)) else 0))

/-- **Far pairs.** -/
theorem far_total (S : SZ n k p) {B : ℝ} (hB : 0 < B) :
    FarS n k p B ≤ (1 + Real.exp (-(5 / 100) * v3L n)) * EE n p (fun E => UU n k p B E ^ 2) := by
  have e1 : EE n p (fun E => UU n k p B E ^ 2) = EE n p (fun E => Rs n k p E ^ 2 * Kt n k p B 2 E) := by
    refine pe_congr fun E _ => ?_
    unfold UU Kt; rw [div_pow, div_eq_mul_inv]
  rw [e1, ← S.sum_pairs, Finset.mul_sum]
  unfold FarS
  refine Finset.sum_le_sum fun M₁ hM₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun M₂ hM₂ => ?_
  have hw : 0 ≤ wt n k p M₁ * wt n k p M₂ := (mul_pos (wt_pos _ _ _ _) (wt_pos _ _ _ _)).le
  rw [avM_two]
  have h1 := avgHC_mono (V := Vm M₁) (l := k - M₁.card) (supp := Finset.Icc 1 (cap n p)) (m := hm n k p M₁)
    (Φ := fun f₁ => avM n k p M₂ (fun f₂ => pavg ∅ (fun π₁ : Equiv.Perm (Nm (Vm M₁)) =>
      pavg ∅ (fun π₂ : Equiv.Perm (Nm (Vm M₂)) => if nr k M₁ M₂ (Cl f₁ π₁) (Cl f₂ π₂) then 0 else
        EE n p (fun E => wgt p M₁ (Cl f₁ π₁) E * wgt p M₂ (Cl f₂ π₂) E * (pI n k p E * Kt n k p B 2 E))))))
    (Ψ := fun _ => (1 + Real.exp (-(5 / 100) * v3L n)) * ((1 - p) ^ (matchingEdges M₁ ∪ matchingEdges M₂).card
          * prodExp (edgePairs n) (rM p (M₁ ∪ M₂)) (Kt n k p B 2))) fun f₁ hf₁ => by
      refine (avgHC_mono fun f₂ hf₂ => S.far_term hM₁ hM₂ (S.hcm_facts hM₁ hf₁) (S.hcm_facts hM₂ hf₂) hB).trans ?_
      exact le_of_eq (avgHC_const (S.hcm_count hM₂).1 _)
  have h2 := h1.trans (le_of_eq (avgHC_const (S.hcm_count hM₁).1 _))
  refine (mul_le_mul_of_nonneg_left h2 hw).trans (le_of_eq (by ring))

/-- `E[Y²]` splits into the far and the near part. -/
theorem second_split (B : ℝ) : EE n p (fun E => YY n k p B 1 E ^ 2) = FarS n k p B + NearS n k p B := by
  have e1 : (fun E => YY n k p B 1 E ^ 2) = fun E => ∑ M₁ ∈ Mt n p, ∑ M₂ ∈ Mt n p, wt n k p M₁ * wt n k p M₂
      * avM n k p M₁ (fun f₁ => avM n k p M₂ (fun f₂ =>
        wgt p M₁ f₁ E * wgt p M₂ f₂ E * (pI n k p E * Kt n k p B 2 E))) := by
    funext E
    have h1 : YY n k p B 1 E ^ 2 = (YZ n k p E * YZ n k p E) * (pI n k p E * Kt n k p B 2 E) := by
      unfold YY pI Kt; split_ifs
      · rw [pow_one, mul_pow, inv_pow]; ring
      · ring
    rw [h1]
    conv_lhs => unfold YZ
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun M₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun M₂ _ => ?_
    have h2 : avM n k p M₁ (fun f₁ => avM n k p M₂ (fun f₂ =>
          wgt p M₁ f₁ E * wgt p M₂ f₂ E * (pI n k p E * Kt n k p B 2 E)))
        = avM n k p M₁ (fun f => wgt p M₁ f E) * avM n k p M₂ (fun f => wgt p M₂ f E)
          * (pI n k p E * Kt n k p B 2 E) := by
      have h3 : ∀ f₁ : Fin (k - M₁.card) → Finset (Fin n), avM n k p M₂ (fun f₂ => wgt p M₁ f₁ E * wgt p M₂ f₂ E * (pI n k p E * Kt n k p B 2 E))
          = (avM n k p M₂ (fun f => wgt p M₂ f E) * (pI n k p E * Kt n k p B 2 E)) * wgt p M₁ f₁ E := fun f₁ => by
        have : (fun f₂ : Fin (k - M₂.card) → Finset (Fin n) =>
              wgt p M₁ f₁ E * wgt p M₂ f₂ E * (pI n k p E * Kt n k p B 2 E))
            = fun f₂ => (wgt p M₁ f₁ E * (pI n k p E * Kt n k p B 2 E)) * wgt p M₂ f₂ E := by funext f₂; ring
        rw [this]; unfold avM; rw [avgHC_mul]; ring
      have h4 : avM n k p M₁ (fun f₁ => avM n k p M₂ (fun f₂ =>
          wgt p M₁ f₁ E * wgt p M₂ f₂ E * (pI n k p E * Kt n k p B 2 E)))
          = avM n k p M₁ (fun f₁ => (avM n k p M₂ (fun f => wgt p M₂ f E) * (pI n k p E * Kt n k p B 2 E))
            * wgt p M₁ f₁ E) := avgHC_congr fun f₁ _ => h3 f₁
      rw [h4]; unfold avM; rw [avgHC_mul]; ring
    rw [h2]; ring
  rw [e1]
  unfold EE FarS NearS
  rw [pe_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M₁ _ => ?_
  rw [pe_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M₂ _ => ?_
  rw [pe_mul, ← mul_add]
  congr 1
  unfold avM
  rw [← avgHC_pe]
  have h4 : ∀ Φ Ψ : (Fin (k - M₁.card) → Finset (Fin n)) → ℝ, avM n k p M₁ (fun f => Φ f + Ψ f)
      = avM n k p M₁ Φ + avM n k p M₁ Ψ := fun Φ Ψ => by
    unfold avM avgHC; rw [Finset.sum_add_distrib, add_div]
  have h5 : ∀ Φ Ψ : (Fin (k - M₂.card) → Finset (Fin n)) → ℝ, avM n k p M₂ (fun f => Φ f + Ψ f)
      = avM n k p M₂ Φ + avM n k p M₂ Ψ := fun Φ Ψ => by
    unfold avM avgHC; rw [Finset.sum_add_distrib, add_div]
  rw [← h4]
  refine avgHC_congr fun f₁ _ => ?_
  rw [← avgHC_pe, ← h5]
  refine avgHC_congr fun f₂ _ => ?_
  split_ifs <;> simp

end SZ

end ChiGnpE2E.Corr
