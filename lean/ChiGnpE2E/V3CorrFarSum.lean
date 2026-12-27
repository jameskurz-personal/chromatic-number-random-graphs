module

public import ChiGnpE2E.V3CorrFar
import Mathlib.Tactic

/-!
# Summation over the Specifications of a Pair (`V3CorrFarSum`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

For a fixed specification the event that it is realised splits into one event for each coloring
(`real_split`). Each has the probability used in (170) of Paper 13 v4, so the sums over specifications are
those of `V3CorrSmallSum` and `V3CorrLargeSum` (`phi_sum`).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

variable {n k : ℕ} {p : ℝ} {M₁ M₂ : Finset (Finset (Fin n))} {f₁ : Fin (k - M₁.card) → Finset (Fin n)}
  {f₂ : Fin (k - M₂.card) → Finset (Fin n)}

/-! ### Part 1: Realisation of a specification -/

/-- The sets of a specification that lie in classes of the first coloring. -/
def Tr₁ {l₁ l₂ : ℕ} {μ₁ μ₂ : Type} (T : Cell l₁ l₂ μ₁ μ₂ → Finset (Fin n)) :
    (Fin l₁ × Fin l₂) ⊕ (Fin l₁ × μ₂) → Finset (Fin n)
  | Sum.inl x => T (Sum.inl x)
  | Sum.inr x => T (Sum.inr (Sum.inl x))

/-- The sets of a specification that lie in classes of the second coloring. -/
def Tr₂ {l₁ l₂ : ℕ} {μ₁ μ₂ : Type} (T : Cell l₁ l₂ μ₁ μ₂ → Finset (Fin n)) :
    (Fin l₁ × Fin l₂) ⊕ (μ₁ × Fin l₂) → Finset (Fin n)
  | Sum.inl x => T (Sum.inl x)
  | Sum.inr x => T (Sum.inr (Sum.inr x))

/-- Classes of the first coloring. -/
def yr₁ {l₁ l₂ : ℕ} {μ₂ : Type} : (Fin l₁ × Fin l₂) ⊕ (Fin l₁ × μ₂) → Fin l₁
  | Sum.inl x => x.1
  | Sum.inr x => x.1

/-- Classes of the second coloring. -/
def yr₂ {l₁ l₂ : ℕ} {μ₁ : Type} : (Fin l₁ × Fin l₂) ⊕ (μ₁ × Fin l₂) → Fin l₂
  | Sum.inl x => x.2
  | Sum.inr x => x.2

/-- Indicator that disjoint sets lie in prescribed classes. -/
noncomputable def realE {V : Finset (Fin n)} {l : ℕ} {κ : Type} (f : Fin l → Finset (Fin n)) (y : κ → Fin l)
    (T : κ → Finset (Fin n)) (π : Equiv.Perm (Nm V)) : ℝ := if ∀ x, T x ⊆ Cl f π (y x) then 1 else 0

theorem realE_nonneg {V : Finset (Fin n)} {l : ℕ} {κ : Type} (f : Fin l → Finset (Fin n)) (y : κ → Fin l)
    (T : κ → Finset (Fin n)) (π : Equiv.Perm (Nm V)) : 0 ≤ realE f y T π := by
  unfold realE; split_ifs <;> norm_num

theorem realE_le {V : Finset (Fin n)} {l : ℕ} {κ : Type} (f : Fin l → Finset (Fin n)) (y : κ → Fin l)
    (T : κ → Finset (Fin n)) (π : Equiv.Perm (Nm V)) : realE f y T π ≤ 1 := by
  unfold realE; split_ifs <;> norm_num

theorem realE_local {V : Finset (Fin n)} {l : ℕ} {κ : Type} [Fintype κ] (f : Fin l → Finset (Fin n)) (y : κ → Fin l)
    (T : κ → Finset (Fin n)) (π π' : Equiv.Perm (Nm V))
    (h : ∀ x, x.val ∈ Finset.univ.biUnion T → π x = π' x) : realE f y T π = realE f y T π' := by
  have key : ∀ {π π' : Equiv.Perm (Nm V)}, (∀ x, x.val ∈ Finset.univ.biUnion T → π x = π' x) →
      (∀ x, T x ⊆ Cl f π (y x)) → ∀ x, T x ⊆ Cl f π' (y x) := fun {π π'} h h1 x u hu => by
    obtain ⟨h2, h3⟩ := mem_Cl.mp (h1 x hu)
    refine mem_Cl.mpr ⟨h2, ?_⟩
    rwa [← h ⟨u, h2⟩ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hu⟩)]
  have hiff : (∀ x, T x ⊆ Cl f π (y x)) ↔ ∀ x, T x ⊆ Cl f π' (y x) :=
    ⟨key h, key fun x hx => (h x hx).symm⟩
  unfold realE
  by_cases h1 : ∀ x, T x ⊆ Cl f π (y x)
  · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (hiff.mpr h2)]

/-- A realised specification is realised for both colorings. -/
theorem real_split (T : Cell (k - M₁.card) (k - M₂.card) (Lb M₁) (Lb M₂) → Finset (Fin n))
    (π₁ : Equiv.Perm (Nm (Vm M₁))) (π₂ : Equiv.Perm (Nm (Vm M₂))) :
    (if ∀ x, T x ⊆ Sc M₁ M₂ (Cl f₁ π₁) (Cl f₂ π₂) x then (1 : ℝ) else 0)
      ≤ realE f₁ yr₁ (Tr₁ T) π₁ * realE f₂ yr₂ (Tr₂ T) π₂ := by
  split_ifs with h
  · have h1 : ∀ x, Tr₁ T x ⊆ Cl f₁ π₁ (yr₁ x) := by
      rintro (x | x)
      · exact (h (Sum.inl x)).trans Finset.inter_subset_left
      · exact (h (Sum.inr (Sum.inl x))).trans Finset.inter_subset_left
    have h2 : ∀ x, Tr₂ T x ⊆ Cl f₂ π₂ (yr₂ x) := by
      rintro (x | x)
      · exact (h (Sum.inl x)).trans Finset.inter_subset_right
      · exact (h (Sum.inr (Sum.inr x))).trans Finset.inter_subset_right
    unfold realE
    rw [ite_eq_left h1, ite_eq_left h2, mul_one]
  · exact mul_nonneg (realE_nonneg _ _ _ _) (realE_nonneg _ _ _ _)

/-- Weight of a size profile. -/
noncomputable def Ph (s q' : ℝ) (v₁ v₂ : ℕ) {l₁ l₂ : ℕ} {μ₁ μ₂ : Type} [Fintype μ₁] [Fintype μ₂]
    (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ) (h : Cell l₁ l₂ μ₁ μ₂ → ℕ) : ℝ :=
  (∏ x, cw s q' x (h x) * fc t₁ t₂ x (h x))
    / ((v₁.descFactorial (oS h + mS₁ h) : ℝ) * (v₂.descFactorial (oS h + mS₂ h) : ℝ))

theorem Ph_nonneg {s q' : ℝ} (hq : 0 ≤ q') (v₁ v₂ : ℕ) {l₁ l₂ : ℕ} {μ₁ μ₂ : Type} [Fintype μ₁] [Fintype μ₂]
    (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ) (h : Cell l₁ l₂ μ₁ μ₂ → ℕ) : 0 ≤ Ph s q' v₁ v₂ t₁ t₂ h :=
  div_nonneg (Finset.prod_nonneg fun x _ => mul_nonneg (cw_nonneg hq _ _) (fc_nonneg _ _ _ _)) (by positivity)

/-- The probability of a specification, with its coefficient. -/
theorem prob_spec {l₁ l₂ : ℕ} {μ₁ μ₂ : Type} [Fintype μ₁] [Fintype μ₂] {V₁ V₂ : Finset (Fin n)}
    {f₁ : Fin l₁ → Finset (Fin n)} {f₂ : Fin l₂ → Finset (Fin n)} (B₁ : Blk V₁ f₁) (B₂ : Blk V₂ f₂) {s q' : ℝ}
    (hq : 0 ≤ q') {T : Cell l₁ l₂ μ₁ μ₂ → Finset (Fin n)} (hT : ∀ x y, x ≠ y → Disjoint (T x) (T y)) :
    (∏ x, cw s q' x (T x).card) * (pavg ∅ (realE (V := V₁) f₁ yr₁ (Tr₁ T)) * pavg ∅ (realE (V := V₂) f₂ yr₂ (Tr₂ T)))
      ≤ Ph s q' V₁.card V₂.card (fun c => (f₁ c).card) (fun c => (f₂ c).card) (fun x => (T x).card) := by
  have h1 := real_prob B₁ (yr₁ (l₂ := l₂) (μ₂ := μ₂)) (Tr₁ T) (by
    rintro (x | x) (y | y) hxy
    · exact hT _ _ fun h => hxy (by rw [Sum.inl_injective h])
    · exact hT _ _ (by simp)
    · exact hT _ _ (by simp)
    · exact hT _ _ fun h => hxy (by rw [Sum.inl_injective (Sum.inr_injective h)]))
  have h2 := real_prob B₂ (yr₂ (l₁ := l₁) (μ₁ := μ₁)) (Tr₂ T) (by
    rintro (x | x) (y | y) hxy
    · exact hT _ _ fun h => hxy (by rw [Sum.inl_injective h])
    · exact hT _ _ (by simp)
    · exact hT _ _ (by simp)
    · exact hT _ _ fun h => hxy (by rw [Sum.inr_injective (Sum.inr_injective h)]))
  have s1 : ∑ x, (Tr₁ T x).card = oS (fun x => (T x).card) + mS₁ (fun x => (T x).card) := by
    rw [Fintype.sum_sum_type]; rfl
  have s2 : ∑ x, (Tr₂ T x).card = oS (fun x => (T x).card) + mS₂ (fun x => (T x).card) := by
    rw [Fintype.sum_sum_type]; rfl
  rw [s1] at h1
  rw [s2] at h2
  replace h1 := (le_of_eq (pavg_congr (f := realE (V := V₁) f₁ yr₁ (Tr₁ T)) fun π _ => by
    unfold realE; congr)).trans h1
  replace h2 := (le_of_eq (pavg_congr (f := realE (V := V₂) f₂ yr₂ (Tr₂ T)) fun π _ => by
    unfold realE; congr)).trans h2
  have hcw : 0 ≤ ∏ x, cw s q' x (T x).card := Finset.prod_nonneg fun x _ => cw_nonneg hq _ _
  have hr2 : 0 ≤ pavg ∅ (realE (V := V₂) f₂ yr₂ (Tr₂ T)) := pavg_nonneg fun π _ => realE_nonneg _ _ _ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hr2 (by positivity)) hcw).trans (le_of_eq ?_)
  unfold Ph
  have e1 : ∏ x, (((f₁ (yr₁ (l₂ := l₂) (μ₂ := μ₂) x)).card.descFactorial (Tr₁ T x).card : ℕ) : ℝ)
      = (∏ x : Fin l₁ × Fin l₂, (((f₁ x.1).card.descFactorial (T (Sum.inl x)).card : ℕ) : ℝ))
        * ∏ x : Fin l₁ × μ₂, (((f₁ x.1).card.descFactorial (T (Sum.inr (Sum.inl x))).card : ℕ) : ℝ) :=
    Fintype.prod_sum_type _
  have e2 : ∏ x, (((f₂ (yr₂ (l₁ := l₁) (μ₁ := μ₁) x)).card.descFactorial (Tr₂ T x).card : ℕ) : ℝ)
      = (∏ x : Fin l₁ × Fin l₂, (((f₂ x.2).card.descFactorial (T (Sum.inl x)).card : ℕ) : ℝ))
        * ∏ x : μ₁ × Fin l₂, (((f₂ x.2).card.descFactorial (T (Sum.inr (Sum.inr x))).card : ℕ) : ℝ) :=
    Fintype.prod_sum_type _
  rw [Finset.prod_mul_distrib, prod_cell (fun x => fc (fun c => (f₁ c).card) (fun c => (f₂ c).card) x (T x).card),
    e1, e2]
  simp only [fc, Finset.prod_mul_distrib]
  rw [div_mul_div_comm, mul_div_assoc']
  congr 1
  ring

/-- Sums over specifications in terms of the cell weights. -/
theorem phi_sum {l₁ l₂ : ℕ} {μ₁ μ₂ : Type} [Fintype μ₁] [Fintype μ₂] {W : Finset (Fin n)}
    {B₁ : μ₂ → Finset (Fin n)} {B₂ : μ₁ → Finset (Fin n)} {s B q' : ℝ} (hq : 0 ≤ q') {t₁ : Fin l₁ → ℕ}
    {t₂ : Fin l₂ → ℕ} {v₁ v₂ J₁ J₂ : ℕ} (hJ₁ : (Finset.univ.biUnion B₁).card ≤ J₁)
    (hJ₂ : (Finset.univ.biUnion B₂).card ≤ J₂) {ψ : ℕ → ℝ} (hψ : ∀ m, 0 ≤ ψ m) :
    ∑ T ∈ Finset.univ.filter (Adm W B₁ B₂ s B t₁),
        Ph s q' v₁ v₂ t₁ t₂ (fun x => (T x).card) * ψ (∑ x, (T x).card)
      ≤ ∑ h ∈ profs (l₂ := l₂) (μ₁ := μ₁) (μ₂ := μ₂) W.card J₁ J₂ n s B t₁,
          (∏ x, yw s q' t₁ t₂ (fun c => (B₁ c).card) (fun c => (B₂ c).card) x (h x)) * ψ (∑ x, h x)
            * dn W.card v₁ v₂ h := by
  refine (spec_sum hJ₁ hJ₂ (Φ := fun h => Ph s q' v₁ v₂ t₁ t₂ h * ψ (∑ x, h x))
    fun h => mul_nonneg (Ph_nonneg hq _ _ _ _ _) (hψ _)).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun h _ => ?_
  have e : ∏ x, yw s q' t₁ t₂ (fun c => (B₁ c).card) (fun c => (B₂ c).card) x (h x)
      = (∏ x, cw s q' x (h x) * fc t₁ t₂ x (h x)) * ((∏ x : Fin l₁ × Fin l₂, ((h (Sum.inl x)).factorial : ℝ))⁻¹
        * ((∏ x : Fin l₁ × μ₂, ((B₁ x.2).card.choose (h (Sum.inr (Sum.inl x))) : ℝ))
          * ∏ x : μ₁ × Fin l₂, ((B₂ x.1).card.choose (h (Sum.inr (Sum.inr x))) : ℝ))) := by
    unfold yw
    rw [Finset.prod_mul_distrib, prod_cell (fun x => nc (fun c => (B₁ c).card) (fun c => (B₂ c).card) x (h x))]
    simp only [nc, Finset.prod_inv_distrib]
  rw [e]
  unfold Ph dn
  ring

end ChiGnpE2E.Corr
