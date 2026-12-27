module

public import ChiGnpE2E.V3CorrOneRow
public import ChiGnpE2E.V3CorrDelete
import Mathlib.Tactic

/-!
# The Planted Laws of One Coloring (`V3CorrPlant`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Section 14.5 of Paper 13 v4 for one coloring. The planted law of a matching `M` and a coloring `f` of
the uncovered set `V` has no edge inside a label or a class, density `p / (1 - φ)` on the other pairs
of `V`, where `φ` is the fraction of pairs of `V` inside classes, and density `p` on all other pairs.
`wgt` is its likelihood ratio with respect to `G(n, p)` times the indicator that `M` is available.

* `plant_one`: change of measure, with the exact factor `(1 - p)^{|E(M)|}`.
* `plant_bits`: replacing the pairs inside classes by independent bits of rate `φ` gives density
  exactly `p` outside the labels.
* `YY`: the weighted count (165) with a floor `B` and an exponent `i ∈ {1, 2}`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

variable {n k l : ℕ} {p : ℝ}

/-- Factor of a present pair. -/
noncomputable def aP (M : Finset (Finset (Fin n))) (f : Fin l → Finset (Fin n)) (e : Sym2 (Fin n)) : ℝ :=
  if e ∈ matchingEdges M then 0 else if e ∈ coloringEdges f then 0
    else if e ∈ indepEdges (Vm M) then 1 / (1 - mg (Vm M) f) else 1

/-- Factor of an absent pair. -/
noncomputable def bP (p : ℝ) (M : Finset (Finset (Fin n))) (f : Fin l → Finset (Fin n))
    (e : Sym2 (Fin n)) : ℝ :=
  if e ∈ matchingEdges M then 1 else if e ∈ coloringEdges f then 1 / (1 - p)
    else if e ∈ indepEdges (Vm M) then (1 - p / (1 - mg (Vm M) f)) / (1 - p) else 1

/-- Likelihood of the planted law, times the indicator that `M` is available. -/
noncomputable def wgt (p : ℝ) (M : Finset (Finset (Fin n))) (f : Fin l → Finset (Fin n))
    (E : Finset (Sym2 (Fin n))) : ℝ := lik (edgePairs n) (aP M f) (bP p M f) E

/-- Density before the pairs inside classes are deleted. -/
noncomputable def r0 (p : ℝ) (M : Finset (Finset (Fin n))) (φ : ℝ) (e : Sym2 (Fin n)) : ℝ :=
  if e ∈ matchingEdges M then 0 else if e ∈ indepEdges (Vm M) then p / (1 - φ) else p

/-- Density `p` outside the labels. -/
noncomputable def rM (p : ℝ) (M : Finset (Finset (Fin n))) (e : Sym2 (Fin n)) : ℝ :=
  if e ∈ matchingEdges M then 0 else p

theorem iV_not_mE {M : Finset (Finset (Fin n))} {e : Sym2 (Fin n)} (h : e ∈ indepEdges (Vm M)) :
    e ∉ matchingEdges M := by
  induction e using Sym2.ind with
  | _ u v =>
    intro h2
    obtain ⟨A, hA, -, hu, -⟩ := mem_mE.mp h2
    exact (Finset.mem_sdiff.mp (mem_iE.mp h).2.1).2 (Finset.mem_biUnion.mpr ⟨A, hA, hu⟩)

theorem cE_sub {V : Finset (Fin n)} {f : Fin l → Finset (Fin n)} (B : Blk V f) :
    coloringEdges f ⊆ indepEdges V := fun e he => by
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨c, h1, h2, h3⟩ := mem_cE.mp he
    exact mem_iE.mpr ⟨h1, B.sub c h2, B.sub c h3⟩

/-- **Change of measure for one coloring.** -/
theorem plant_one (hp1 : p < 1) {M : Finset (Finset (Fin n))} {f : Fin l → Finset (Fin n)}
    (hφ : mg (Vm M) f < 1) (Φ : Finset (Sym2 (Fin n)) → ℝ) :
    prodExp (edgePairs n) (fun _ => p) (fun E => wgt p M f E * Φ E)
      = (1 - p) ^ (matchingEdges M).card
        * prodExp (edgePairs n) (r0 p M (mg (Vm M) f)) (fun E => Φ (E \ coloringEdges f)) := by
  have h1 : 1 - p ≠ 0 := by linarith
  have h2 : 1 - mg (Vm M) f ≠ 0 := by linarith
  have hN : ∀ e ∈ edgePairs n, (fun _ => p) e * aP M f e + (1 - (fun _ => p) e) * bP p M f e
      = if e ∈ matchingEdges M then 1 - p else 1 := fun e _ => by
    unfold aP bP; beta_reduce
    split_ifs <;> field_simp <;> ring
  unfold wgt
  rw [pe_lik hN (fun e _ => by split_ifs <;> [exact h1; exact one_ne_zero]) Φ, pe_del]
  congr 1
  · rw [← Finset.prod_filter, Finset.prod_const]
    congr 2
    ext e; simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mE_sub M h, h⟩⟩
  · refine pe_congr_r (fun e _ => ?_) Φ
    unfold aP r0
    by_cases a1 : e ∈ matchingEdges M
    · simp [a1]
    · by_cases a2 : e ∈ coloringEdges f
      · simp [a2]
      · by_cases a3 : e ∈ indepEdges (Vm M)
        · simp only [a1, a2, a3, ite_false, ite_true, div_one]; ring
        · simp [a1, a2, a3]

/-- Bits of rate `φ` on the pairs of `V` bring the density back to `p`. -/
theorem plant_bits {M : Finset (Finset (Fin n))} {φ : ℝ} (hφ : φ < 1) (Φ : Finset (Sym2 (Fin n)) → ℝ) :
    prodExp (edgePairs n) (r0 p M φ) (fun E => prodExp (edgePairs n) (rate (Vm M) φ) (fun b => Φ (E \ b)))
      = prodExp (edgePairs n) (rM p M) Φ := by
  have h1 : ∀ E, prodExp (edgePairs n) (rate (Vm M) φ) (fun b => Φ (E \ b))
      = powersetExp (indepEdges (Vm M)) φ (fun b => Φ (E \ b)) := fun E =>
    (pse_prod (iE_sub _) φ _).symm
  simp_rw [h1]
  rw [pe_bits]
  refine pe_congr_r (fun e _ => ?_) Φ
  have h2 : 1 - φ ≠ 0 := by linarith
  unfold r0 rM
  by_cases a1 : e ∈ indepEdges (Vm M)
  · simp only [a1, iV_not_mE a1, ite_true, ite_false]; field_simp
  · simp only [a1, ite_false]

/-- Conditioning on the availability of `M`. -/
theorem plant_ind (hp1 : p < 1) (M : Finset (Finset (Fin n))) (Φ : Finset (Sym2 (Fin n)) → ℝ) :
    (1 - p) ^ (matchingEdges M).card * prodExp (edgePairs n) (rM p M) Φ
      = prodExp (edgePairs n) (fun _ => p)
          (fun E => (if Disjoint E (matchingEdges M) then 1 else 0) * Φ E) := by
  have h1 : 1 - p ≠ 0 := by linarith
  have hN : ∀ e ∈ edgePairs n, (fun _ => p) e * (if e ∈ matchingEdges M then 0 else 1)
      + (1 - (fun _ => p) e) * (1 : ℝ) = if e ∈ matchingEdges M then 1 - p else 1 := fun e _ => by
    beta_reduce; split_ifs <;> ring
  have h2 := pe_lik (b := fun _ => (1 : ℝ)) hN
    (fun e _ => by split_ifs <;> [exact h1; exact one_ne_zero]) Φ
  have h3 : ∀ E ⊆ edgePairs n, lik (edgePairs n) (fun e => if e ∈ matchingEdges M then 0 else 1)
      (fun _ => (1 : ℝ)) E = if Disjoint E (matchingEdges M) then 1 else 0 := fun E hE => by
    rw [lik_split hE, Finset.prod_const_one, mul_one]
    split_ifs with h
    · exact Finset.prod_eq_one fun e he => ite_eq_right (Finset.disjoint_left.mp h he)
    · obtain ⟨e, h4, h5⟩ := Finset.not_disjoint_iff.mp h
      exact Finset.prod_eq_zero h4 (ite_eq_left h5)
  have h4 : prodExp (edgePairs n) (fun _ => p) (fun E => (if Disjoint E (matchingEdges M) then 1 else 0) * Φ E)
      = prodExp (edgePairs n) (fun _ => p) (fun E => lik (edgePairs n)
        (fun e => if e ∈ matchingEdges M then 0 else 1) (fun _ => (1 : ℝ)) E * Φ E) :=
    pe_congr fun E hE => by rw [h3 E hE]
  rw [h4, h2]
  congr 1
  · rw [← Finset.prod_filter, Finset.prod_const]
    congr 2
    ext e; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨mE_sub M h, h⟩, fun h => h.2⟩
  · refine pe_congr_r (fun e _ => ?_) Φ
    unfold rM; split_ifs <;> simp

/-- Average over the colorings with the histogram of `M`. -/
noncomputable abbrev avM (n k : ℕ) (p : ℝ) (M : Finset (Finset (Fin n)))
    (Φ : (Fin (k - M.card) → Finset (Fin n)) → ℝ) : ℝ :=
  avgHC (Vm M) (k - M.card) (Finset.Icc 1 (cap n p)) (hm n k p M) Φ

/-- The weighted number of colorings, (165), without the reciprocal. -/
noncomputable def YZ (n k : ℕ) (p : ℝ) (E : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ M ∈ Mt n p, wt n k p M * avM n k p M (fun f => wgt p M f E)

/-- `Y`: the weighted number of colorings of a passing graph, divided by `(R + B)^i`. -/
noncomputable def YY (n k : ℕ) (p B : ℝ) (i : ℕ) (E : Finset (Sym2 (Fin n))) : ℝ :=
  if Pass n k p E then YZ n k p E * Kt n k p B i E else 0

/-! ### Exchange of averages -/

theorem pavg_pe {α β : Type*} [Fintype α] [DecidableEq β] (P : Finset (α × α)) (D : Finset β)
    (r : β → ℝ) (F : Equiv.Perm α → Finset β → ℝ) :
    pavg P (fun π => prodExp D r (F π)) = prodExp D r (fun Y => pavg P (fun π => F π Y)) := by
  unfold pavg
  rw [← pe_sum]
  have : (fun Y => (∑ π ∈ pinned P, F π Y) / ((pinned P).card : ℝ))
      = fun Y => ((pinned P).card : ℝ)⁻¹ * ∑ π ∈ pinned P, F π Y := by funext Y; rw [div_eq_inv_mul]
  rw [this, pe_mul, div_eq_inv_mul]

theorem avgHC_pe {V : Finset (Fin n)} {supp : Finset ℕ} {m : ℕ → ℕ} {β : Type*} [DecidableEq β]
    (D : Finset β) (r : β → ℝ) (F : (Fin l → Finset (Fin n)) → Finset β → ℝ) :
    avgHC V l supp m (fun f => prodExp D r (F f)) = prodExp D r (fun Y => avgHC V l supp m (fun f => F f Y)) := by
  unfold avgHC
  rw [← pe_sum]
  have : (fun Y => (∑ f ∈ histColorings V l supp m, F f Y) / ((histColorings V l supp m).card : ℝ))
      = fun Y => ((histColorings V l supp m).card : ℝ)⁻¹ * ∑ f ∈ histColorings V l supp m, F f Y := by
    funext Y; rw [div_eq_inv_mul]
  rw [this, pe_mul, div_eq_inv_mul]

namespace SZ

theorem p_le_sixth (S : SZ n k p) : p ≤ 1 / 6 := (v3q_ge_p S.hp1).trans S.q_le

variable {M : Finset (Finset (Fin n))} {f : Fin (k - M.card) → Finset (Fin n)}

theorem mg_small (S : SZ n k p) (H : ColF n k p M f) : mg (Vm M) f ≤ 1 / 4 :=
  (S.mg_le H).2.2.trans (by linarith [S.rr_facts.2.1])

theorem p_div_le (S : SZ n k p) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1 / 4) :
    p ≤ p / (1 - φ) ∧ p / (1 - φ) ≤ 1 / 4 := by
  have := S.hp0
  have := S.p_le_sixth
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; linarith

theorem rM_pld (S : SZ n k p) (M : Finset (Finset (Fin n))) : PlD p M (rM p M) := fun e _ =>
  ⟨fun h => ite_eq_left h, fun h => by
    unfold rM; rw [ite_eq_right h]; exact ⟨le_rfl, by linarith [S.p_le_sixth]⟩⟩

theorem r0_pld (S : SZ n k p) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1 / 4) (M : Finset (Finset (Fin n))) :
    PlD p M (r0 p M φ) := fun e _ => ⟨fun h => ite_eq_left h, fun h => by
  unfold r0; rw [ite_eq_right h]
  obtain ⟨a, b⟩ := S.p_div_le h0 h1
  split_ifs
  · exact ⟨a, by linarith⟩
  · exact ⟨le_rfl, by linarith [S.p_le_sixth]⟩⟩

/-- The densities of the planted law. -/
theorem plant_pld (S : SZ n k p) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1 / 4) (f : Fin l → Finset (Fin n)) :
    PlD p (famOf M f) (fun e => if e ∈ coloringEdges f then 0 else r0 p M φ e) := fun e he => by
  rw [mE_famOf, Finset.mem_union]
  constructor
  · rintro (h | h)
    · beta_reduce; split_ifs
      · rfl
      · exact (S.r0_pld h0 h1 M e he).1 h
    · beta_reduce; rw [ite_eq_left h]
  · intro h; rw [not_or] at h
    beta_reduce; rw [ite_eq_right h.2]
    exact (S.r0_pld h0 h1 M e he).2 h.1

theorem hcm_mem (S : SZ n k p) (hM : M ∈ Mt n p)
    (hf : f ∈ histColorings (Vm M) (k - M.card) (Finset.Icc 1 (cap n p)) (hm n k p M)) :
    ColF n k p M f := S.hcm_facts hM hf

/-- The facts of a coloring are invariant under permutations. -/
theorem colF_Cl (H : ColF n k p M f) (π : Equiv.Perm (Nm (Vm M))) : ColF n k p M (Cl f π) where
  blk := blk_Cl H.blk π
  hi c := by rw [card_Cl H.blk]; exact H.hi c
  lo c := by rw [card_Cl H.blk]; exact H.lo c
  mom t ht := by simp_rw [card_Cl H.blk]; exact H.mom t ht
  vlo := H.vlo
  vH := H.vH
  vhi := H.vhi
  lek := H.lek

theorem mg_Cl (H : ColF n k p M f) (π : Equiv.Perm (Nm (Vm M))) : mg (Vm M) (Cl f π) = mg (Vm M) f := by
  unfold mg; rw [card_cE_Cl H.blk]

/-- Sum over the matchings of a conditioned average. -/
theorem sum_rM (S : SZ n k p) (Φ : Finset (Sym2 (Fin n)) → ℝ) :
    ∑ M ∈ Mt n p, wt n k p M * ((1 - p) ^ (matchingEdges M).card * prodExp (edgePairs n) (rM p M) Φ)
      = prodExp (edgePairs n) (fun _ => p) (fun E => Rs n k p E * Φ E) := by
  rw [Finset.sum_congr rfl fun M _ => by rw [plant_ind S.hp1, ← pe_mul], ← pe_sum]
  refine pe_congr fun E _ => ?_
  rw [Rs_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun M _ => ?_
  split_ifs <;> ring

end SZ

end ChiGnpE2E.Corr
