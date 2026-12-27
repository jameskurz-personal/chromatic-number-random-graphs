module

public import ChiGnpE2E.V3CorrGood
import Mathlib.Tactic

/-!
# First Moment, Assembly (`V3CorrFirst`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Summation of the one-coloring bounds of `V3CorrGood` over all colorings and matchings.

* `first_upper`, `first_lower`: Lemma 14.5 for every floor `B > 0` and `i ∈ {1, 2}`.
* `YY_mul_U`: `E[Y(B) U] ≥ E[U²] - 2 ε` with `U = R / (R + B)`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

variable {n k : ℕ} {p : ℝ}

/-- The expectation in `G(n, p)`, on edge sets. -/
noncomputable abbrev EE (n : ℕ) (p : ℝ) (F : Finset (Sym2 (Fin n)) → ℝ) : ℝ :=
  prodExp (edgePairs n) (fun _ => p) F

/-- `U = R / (R + B)`. -/
noncomputable def UU (n k : ℕ) (p B : ℝ) (E : Finset (Sym2 (Fin n))) : ℝ := Rs n k p E / (Rs n k p E + B)

namespace SZ

theorem ee_prob (S : SZ n k p) : Prob01 (edgePairs n) (fun _ => p) := fun _ _ => ⟨S.hp0.le, S.hp1.le⟩

/-- Expansion of the expectation of `Z F` over matchings and colorings. -/
theorem YZ_exp (S : SZ n k p) (F : Finset (Sym2 (Fin n)) → ℝ) :
    EE n p (fun E => YZ n k p E * F E) = ∑ M ∈ Mt n p, wt n k p M * avM n k p M (fun f =>
      (1 - p) ^ (matchingEdges M).card * pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) =>
        prodExp (edgePairs n) (r0 p M (mg (Vm M) f)) (fun E => F (E \ coloringEdges (Cl f π))))) := by
  have e1 : (fun E => YZ n k p E * F E) = fun E => ∑ M ∈ Mt n p, wt n k p M
      * avM n k p M (fun f => wgt p M f E * F E) := by
    funext E; unfold YZ
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [mul_assoc]; congr 1
    unfold avM avgHC
    rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [e1]
  unfold EE
  rw [pe_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [pe_mul]; congr 1
  unfold avM
  rw [← avgHC_pe, avgHC_perm]
  refine avgHC_congr fun f hf => ?_
  have H := S.hcm_facts hM hf
  have hm := S.mg_small H
  rw [← pavg_const_mul]
  refine pavg_congr fun π _ => ?_
  rw [plant_one S.hp1 (by rw [mg_Cl H]; linarith), mg_Cl H]

/-- Comparison of the expansion with a bound for every coloring. -/
theorem YZ_le (S : SZ n k p) {F : Finset (Sym2 (Fin n)) → ℝ} {c : ℝ} {G : Finset (Sym2 (Fin n)) → ℝ}
    (h : ∀ M ∈ Mt n p, ∀ f, ColF n k p M f → pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) =>
        prodExp (edgePairs n) (r0 p M (mg (Vm M) f)) (fun E => F (E \ coloringEdges (Cl f π))))
      ≤ c * prodExp (edgePairs n) (rM p M) G) :
    EE n p (fun E => YZ n k p E * F E) ≤ c * EE n p (fun E => Rs n k p E * G E) := by
  rw [S.YZ_exp]; unfold EE; rw [← S.sum_rM, Finset.mul_sum]
  refine Finset.sum_le_sum fun M hM => ?_
  have hp := pow_nonneg (show 0 ≤ 1 - p by linarith [S.hp1]) (matchingEdges M).card
  have h1 : avM n k p M (fun f => (1 - p) ^ (matchingEdges M).card * pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) =>
        prodExp (edgePairs n) (r0 p M (mg (Vm M) f)) (fun E => F (E \ coloringEdges (Cl f π)))))
      ≤ (1 - p) ^ (matchingEdges M).card * (c * prodExp (edgePairs n) (rM p M) G) := by
    refine (avgHC_mono fun f hf => mul_le_mul_of_nonneg_left (h M hM f (S.hcm_facts hM hf)) hp).trans ?_
    exact le_of_eq (avgHC_const (S.hcm_count hM).1 _)
  calc _ ≤ wt n k p M * ((1 - p) ^ (matchingEdges M).card * (c * prodExp (edgePairs n) (rM p M) G)) :=
        mul_le_mul_of_nonneg_left h1 (wt_pos n k p M).le
    _ = _ := by ring

theorem YZ_ge (S : SZ n k p) {F : Finset (Sym2 (Fin n)) → ℝ} {c : ℝ} {G : Finset (Sym2 (Fin n)) → ℝ}
    (h : ∀ M ∈ Mt n p, ∀ f, ColF n k p M f → c * prodExp (edgePairs n) (rM p M) G
      ≤ pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) =>
        prodExp (edgePairs n) (r0 p M (mg (Vm M) f)) (fun E => F (E \ coloringEdges (Cl f π))))) :
    c * EE n p (fun E => Rs n k p E * G E) ≤ EE n p (fun E => YZ n k p E * F E) := by
  rw [S.YZ_exp]; unfold EE; rw [← S.sum_rM, Finset.mul_sum]
  refine Finset.sum_le_sum fun M hM => ?_
  have hp := pow_nonneg (show 0 ≤ 1 - p by linarith [S.hp1]) (matchingEdges M).card
  have h1 : (1 - p) ^ (matchingEdges M).card * (c * prodExp (edgePairs n) (rM p M) G)
      ≤ avM n k p M (fun f => (1 - p) ^ (matchingEdges M).card * pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) =>
        prodExp (edgePairs n) (r0 p M (mg (Vm M) f)) (fun E => F (E \ coloringEdges (Cl f π))))) := by
    refine le_trans (le_of_eq (avgHC_const (S.hcm_count hM).1 _).symm) ?_
    exact avgHC_mono fun f hf => mul_le_mul_of_nonneg_left (h M hM f (S.hcm_facts hM hf)) hp
  calc _ = wt n k p M * ((1 - p) ^ (matchingEdges M).card * (c * prodExp (edgePairs n) (rM p M) G)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (wt_pos n k p M).le

theorem YY_eq (B : ℝ) (i : ℕ) (E : Finset (Sym2 (Fin n))) :
    YY n k p B i E = YZ n k p E * (pI n k p E * Kt n k p B i E) := by
  unfold YY pI; split_ifs <;> ring

variable {M : Finset (Finset (Fin n))} {f : Fin (k - M.card) → Finset (Fin n)}

theorem r0_prob (S : SZ n k p) (H : ColF n k p M f) : Prob01 (edgePairs n) (r0 p M (mg (Vm M) f)) :=
  S.pld_prob (S.r0_pld (S.mg_le H).1 (S.mg_small H) M)

theorem pI_mem (E : Finset (Sym2 (Fin n))) : 0 ≤ pI n k p E ∧ pI n k p E ≤ 1 := by
  unfold pI; split_ifs <;> norm_num

/-- **First moment, upper bound**, for every floor. -/
theorem first_upper (S : SZ n k p) {B : ℝ} (hB : 0 < B) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) :
    EE n p (YY n k p B i)
      ≤ (1 + Real.exp (-(1 / 10) * v3L n)) * EE n p (fun E => Rs n k p E * Kt n k p B i E) := by
  have e1 : YY n k p B i = fun E => YZ n k p E * (pI n k p E * Kt n k p B i E) := funext (YY_eq B i)
  rw [e1]
  refine S.YZ_le (G := Kt n k p B i) fun M hM f H => ?_
  have hr := S.r0_prob H
  have hm := S.mg_small H
  rw [pavg_pe, ← plant_bits (φ := mg (Vm M) f) (by linarith), ← pe_mul]
  refine pe_mono hr fun E hE => ?_
  have hQ := (S.Qt_pos hB i H E).le
  have hc : 0 ≤ 1 + Real.exp (-(1 / 10) * v3L n) := by positivity
  by_cases hP : Pass n k p E
  · refine le_trans (pavg_mono fun π _ => ?_) (S.row_up hE hP hB hi1 hi2 H)
    exact mul_le_of_le_one_left (S.Kt_pos hB i _).le (pI_mem _).2
  · have h0 : ∀ π : Equiv.Perm (Nm (Vm M)), pI n k p (E \ coloringEdges (Cl f π)) = 0 := fun π =>
      ite_eq_right fun h => hP (S.pass_mono Finset.sdiff_subset h)
    rw [pavg_congr (g := fun _ => (0 : ℝ)) fun π _ => by rw [h0 π, zero_mul], pavg_const compat_empty]
    exact mul_nonneg hc hQ

/-- Failure against a monotone reciprocal, by Harris' inequality. -/
theorem fail_fkg (S : SZ n k p) {𝒜 : Finset (Finset (Fin n))} (F : Fam n p 𝒜) {r : Sym2 (Fin n) → ℝ}
    (hr : PlD p 𝒜 r) {G : Finset (Sym2 (Fin n)) → ℝ} (hG : Monotone G) (hG0 : ∀ E, 0 ≤ G E) :
    (1 - Real.exp (-(4 / 1000) * v3L n)) * prodExp (edgePairs n) r G
      ≤ prodExp (edgePairs n) r (fun E => pI n k p E * G E) := by
  have h01 := S.pld_prob hr
  have h1 : (fun E => pI n k p E * G E) = fun E => G E - (if Pass n k p E then (0 : ℝ) else 1) * G E := by
    funext E; unfold pI; split_ifs <;> ring
  rw [h1, pe_sub]
  have h2 := pe_fkg_anti h01 (f := fun E => if Pass n k p E then (0 : ℝ) else 1) (g := G)
    (fun E E' h => by
      by_cases h3 : Pass n k p E
      · simp only [h3, S.pass_mono h h3, ite_true]; exact le_rfl
      · simp only [h3, ite_false]; split_ifs <;> norm_num) hG
  have h4 := mul_le_mul_of_nonneg_right (S.fail_prob (k := k) F hr) (pe_nonneg h01 (f := G) fun E _ => hG0 E)
  linarith

/-- **First moment, lower bound**, for every floor. -/
theorem first_lower (S : SZ n k p) {B : ℝ} (hB : 0 < B) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) :
    (1 - Real.exp (-(2 / 1000) * v3L n)) * EE n p (fun E => Rs n k p E * Kt n k p B i E)
      ≤ EE n p (YY n k p B i) := by
  have hL := S.L_pos
  have e1 : YY n k p B i = fun E => YZ n k p E * (pI n k p E * Kt n k p B i E) := funext (YY_eq B i)
  rw [e1]
  refine S.YZ_ge (G := Kt n k p B i) fun M hM f H => ?_
  set δ := Real.exp (-(4 / 1000) * v3L n) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : 12 * δ ≤ Real.exp (-(2 / 1000) * v3L n) := by
    calc 12 * δ ≤ Real.exp (2 / 1000 * v3L n) * δ := by
          gcongr; exact S.const_le (by norm_num) (by norm_num)
      _ = _ := by rw [hδ, ← Real.exp_add]; congr 1; ring
  have hr := S.r0_prob H
  have hpl := S.r0_pld (S.mg_le H).1 (S.mg_small H) M
  have hm := S.mg_small H
  set r := r0 p M (mg (Vm M) f) with hrdef
  set Q := Qt n k p B i (Vm M) (mg (Vm M) f) with hQ
  have hQ0 : ∀ E, 0 ≤ Q E := fun E => (S.Qt_pos hB i H E).le
  set A := prodExp (edgePairs n) r Q with hA
  have hAeq : A = prodExp (edgePairs n) (rM p M) (Kt n k p B i) := plant_bits (by linarith) _
  have hA0 : 0 ≤ A := pe_nonneg hr fun E _ => hQ0 E
  rw [← hAeq]
  -- drop the passing indicator of the planted graph
  have s1 : (1 - δ) * pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) =>
        prodExp (edgePairs n) r (fun E => Kt n k p B i (E \ coloringEdges (Cl f π))))
      ≤ pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => prodExp (edgePairs n) r
        (fun E => pI n k p (E \ coloringEdges (Cl f π)) * Kt n k p B i (E \ coloringEdges (Cl f π)))) := by
    rw [← pavg_const_mul]
    refine pavg_mono fun π _ => ?_
    have Hπ := colF_Cl H π
    have hfam := S.fam_all hM Hπ.blk Hπ.hi
    have hp2 := S.plant_pld (M := M) (S.mg_le H).1 (S.mg_small H) (Cl f π)
    have h1 := S.fail_fkg hfam hp2 (S.Kt_mono hB i) fun E => (S.Kt_pos hB i E).le
    rw [← pe_del _ _ _ (Kt n k p B i), ← pe_del _ _ _ (fun E => pI n k p E * Kt n k p B i E)] at h1
    exact h1
  -- the planted average on passing base graphs
  set X := pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) =>
    prodExp (edgePairs n) r (XD n k p (coloringEdges (Cl f π)))) with hX
  have hX1 : X ≤ Real.exp (-(35 / 100) * v3L n) := by
    refine (pavg_mono fun π _ => S.XD_mean hM (colF_Cl H π) hpl).trans (le_of_eq ?_)
    exact pavg_const compat_empty _
  have hX0 : 0 ≤ X := pavg_nonneg fun π _ => pe_nonneg hr fun E _ => S.XD_nonneg _ _
  have s2 : (1 - Real.exp (-(3 / 10) * v3L n)) * ((1 - δ) * A) - 8 * (X * A)
      ≤ pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) =>
        prodExp (edgePairs n) r (fun E => Kt n k p B i (E \ coloringEdges (Cl f π)))) := by
    set y := Real.exp (-(3 / 10) * v3L n) with hy
    have hy1 : y ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    set XE : Finset (Sym2 (Fin n)) → ℝ := fun E =>
      pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => XD n k p (coloringEdges (Cl f π)) E) with hXE
    have hXE0 : ∀ E, 0 ≤ XE E := fun E => pavg_nonneg fun π _ => S.XD_nonneg _ _
    have t1 : (1 - δ) * A ≤ prodExp (edgePairs n) r (fun E => pI n k p E * Q E) :=
      S.fail_fkg (S.fam_M hM) hpl (S.Qt_mono hB i H) hQ0
    have t2 : prodExp (edgePairs n) r (fun E => XE E * Q E) ≤ X * A := by
      have h1 := pe_fkg_anti hr (f := XE) (g := Q) (fun E E' h => pavg_mono fun π _ => S.XD_anti _ h)
        (S.Qt_mono hB i H)
      rw [hX, pavg_pe]; exact h1
    have t3 : prodExp (edgePairs n) r (fun E => (1 - y) * (pI n k p E * Q E) - 8 * (XE E * Q E))
        ≤ prodExp (edgePairs n) r (fun E => pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) =>
          Kt n k p B i (E \ coloringEdges (Cl f π)))) := by
      refine pe_mono hr fun E hE => ?_
      have hav : 0 ≤ pavg ∅ (fun π : Equiv.Perm (Nm (Vm M)) => Kt n k p B i (E \ coloringEdges (Cl f π))) :=
        pavg_nonneg fun π _ => (S.Kt_pos hB i _).le
      have h8 := mul_nonneg (hXE0 E) (hQ0 E)
      by_cases hP : Pass n k p E
      · have h1 := S.row_low hE hP hB hi1 hi2 H
        have h2 : pI n k p E = 1 := ite_eq_left hP
        rw [h2]
        refine le_trans (le_of_eq ?_) h1
        simp only [hXE, hQ]; ring
      · have h2 : pI n k p E = 0 := ite_eq_right hP
        rw [h2]; linarith
    rw [pavg_pe]
    refine le_trans ?_ t3
    rw [pe_sub, pe_mul, pe_mul]
    have := mul_le_mul_of_nonneg_left t1 (sub_nonneg.mpr hy1)
    linarith
  refine le_trans ?_ s1
  have hδ2 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left s2 (by linarith))
  have b1 : Real.exp (-(3 / 10) * v3L n) ≤ δ := Real.exp_le_exp.mpr (by linarith)
  have b2 : X ≤ δ := hX1.trans (Real.exp_le_exp.mpr (by linarith))
  have b3 : 0 < Real.exp (-(3 / 10) * v3L n) := Real.exp_pos _
  have b4 : 1 - 12 * δ ≤ (1 - δ) * ((1 - Real.exp (-(3 / 10) * v3L n)) * (1 - δ) - 8 * X) := by
    have c1 : (1 - δ) * (1 - δ) ≤ (1 - Real.exp (-(3 / 10) * v3L n)) * (1 - δ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have c2 : (1 - δ) * ((1 - δ) * (1 - δ) - 8 * δ)
        ≤ (1 - δ) * ((1 - Real.exp (-(3 / 10) * v3L n)) * (1 - δ) - 8 * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine le_trans ?_ c2
    have c3 : 0 ≤ δ * δ * (11 - δ) := mul_nonneg (mul_nonneg hδ0.le hδ0.le) (by linarith)
    nlinarith
  calc _ ≤ (1 - 12 * δ) * A := mul_le_mul_of_nonneg_right (by linarith) hA0
    _ ≤ ((1 - δ) * ((1 - Real.exp (-(3 / 10) * v3L n)) * (1 - δ) - 8 * X)) * A :=
        mul_le_mul_of_nonneg_right b4 hA0
    _ = _ := by ring

/-! ### `U` and the product `Y U` -/

theorem UU_mem (S : SZ n k p) {B : ℝ} (hB : 0 < B) (E : Finset (Sym2 (Fin n))) :
    0 ≤ UU n k p B E ∧ UU n k p B E ≤ 1 := by
  have := S.Rs_pos E
  unfold UU
  exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩

theorem Rs_Kt_one (E : Finset (Sym2 (Fin n))) (B : ℝ) : Rs n k p E * Kt n k p B 1 E = UU n k p B E := by
  unfold Kt UU; rw [pow_one, div_eq_mul_inv]

theorem Rs_Kt_two (S : SZ n k p) {B : ℝ} (hB : 0 < B) (E : Finset (Sym2 (Fin n))) :
    B * (Rs n k p E * Kt n k p B 2 E) = UU n k p B E - UU n k p B E ^ 2 := by
  have h : 0 < Rs n k p E + B := by linarith [S.Rs_pos E]
  unfold Kt UU; field_simp; ring

theorem YY_U (S : SZ n k p) {B : ℝ} (hB : 0 < B) (E : Finset (Sym2 (Fin n))) :
    YY n k p B 1 E * UU n k p B E = YY n k p B 1 E - B * YY n k p B 2 E := by
  have h : 0 < Rs n k p E + B := by linarith [S.Rs_pos E]
  unfold YY UU Kt
  split_ifs
  · field_simp; ring
  · ring

/-- `|E Y₁(B) - E U| ≤ e^{-0.002 L}` for every floor. -/
theorem first_one (S : SZ n k p) {B : ℝ} (hB : 0 < B) :
    |EE n p (YY n k p B 1) - EE n p (UU n k p B)| ≤ Real.exp (-(2 / 1000) * v3L n) := by
  have hL := S.L_pos
  have h1 := S.first_upper hB le_rfl one_le_two
  have h2 := S.first_lower hB le_rfl one_le_two
  simp_rw [Rs_Kt_one] at h1 h2
  have u0 : 0 ≤ EE n p (UU n k p B) := pe_nonneg S.ee_prob fun E _ => (S.UU_mem hB E).1
  have u1 : EE n p (UU n k p B) ≤ 1 :=
    (pe_mono S.ee_prob fun E _ => (S.UU_mem hB E).2).trans (le_of_eq (pe_const _ _ _))
  have h3 : Real.exp (-(1 / 10) * v3L n) ≤ Real.exp (-(2 / 1000) * v3L n) := Real.exp_le_exp.mpr (by linarith)
  have h4 := Real.exp_pos (-(1 / 10) * v3L n)
  rw [abs_le]; constructor <;> nlinarith

/-- **The covariance input of the `L²` upgrade**: `E[Y U] ≥ E[U²] - 2 e^{-0.002 L}`. -/
theorem YY_mul_U (S : SZ n k p) {B : ℝ} (hB : 0 < B) :
    EE n p (fun E => UU n k p B E ^ 2) - 2 * Real.exp (-(2 / 1000) * v3L n)
      ≤ EE n p (fun E => YY n k p B 1 E * UU n k p B E) := by
  have hL := S.L_pos
  have h1 := (abs_le.mp (S.first_one hB)).1
  have h2 := mul_le_mul_of_nonneg_left (S.first_upper hB one_le_two le_rfl) hB.le
  have e1 : EE n p (fun E => YY n k p B 1 E * UU n k p B E)
      = EE n p (YY n k p B 1) - B * EE n p (YY n k p B 2) := by
    unfold EE; rw [← pe_mul, ← pe_sub]; exact pe_congr fun E _ => S.YY_U hB E
  have e2 : B * EE n p (fun E => Rs n k p E * Kt n k p B 2 E)
      = EE n p (UU n k p B) - EE n p (fun E => UU n k p B E ^ 2) := by
    unfold EE; rw [← pe_mul, ← pe_sub]; exact pe_congr fun E _ => S.Rs_Kt_two hB E
  have u1 : EE n p (UU n k p B) ≤ 1 :=
    (pe_mono S.ee_prob fun E _ => (S.UU_mem hB E).2).trans (le_of_eq (pe_const _ _ _))
  have u2 : 0 ≤ EE n p (fun E => UU n k p B E ^ 2) := pe_nonneg S.ee_prob fun E _ => sq_nonneg _
  have u3 : EE n p (fun E => UU n k p B E ^ 2) ≤ EE n p (UU n k p B) := pe_mono S.ee_prob fun E _ => by
    obtain ⟨a, b⟩ := S.UU_mem hB E; nlinarith
  have h3 : Real.exp (-(1 / 10) * v3L n) ≤ Real.exp (-(2 / 1000) * v3L n) := Real.exp_le_exp.mpr (by linarith)
  have h4 := Real.exp_pos (-(1 / 10) * v3L n)
  rw [e1]
  have h5 : B * ((1 + Real.exp (-(1 / 10) * v3L n)) * EE n p (fun E => Rs n k p E * Kt n k p B 2 E))
      = (1 + Real.exp (-(1 / 10) * v3L n)) * (EE n p (UU n k p B) - EE n p (fun E => UU n k p B E ^ 2)) := by
    rw [← e2]; ring
  rw [h5] at h2
  nlinarith

end SZ

end ChiGnpE2E.Corr
