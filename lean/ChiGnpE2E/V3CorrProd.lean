module

public import ChiGnpE2E.V3CorrDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Independent Bernoulli Coordinates with Different Means (`V3CorrProd`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

`prodExp D r f` is the expectation of `f(Y)` when each `W ∈ D` belongs to `Y` independently with
probability `r W`. All results are proved by adding one coordinate at a time.

* `pe_var_le`: the Efron-Stein inequality (185) of Paper 13 v4.
* `pe_ent_le`: tensorization of entropy, in the form used in Lemma 16.2.
* `herbst`: the bound `log E e^{t(X - E X)} ≤ v t²` for `0 ≤ t ≤ 1`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

variable {α : Type*} [DecidableEq α]

/-- Expectation over independent coordinates `W ∈ D`, present with probability `r W`. -/
noncomputable def prodExp (D : Finset α) (r : α → ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ Y ∈ D.powerset, ((∏ W ∈ Y, r W) * ∏ W ∈ D \ Y, (1 - r W)) * f Y

theorem pe_empty (r : α → ℝ) (f : Finset α → ℝ) : prodExp ∅ r f = f ∅ := by
  simp [prodExp]

theorem pe_insert {D : Finset α} {W : α} (hW : W ∉ D) (r : α → ℝ) (f : Finset α → ℝ) :
    prodExp (insert W D) r f = (1 - r W) * prodExp D r f + r W * prodExp D r (fun Y => f (insert W Y)) := by
  unfold prodExp
  rw [Finset.sum_powerset_insert hW, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have h1 : W ∉ Y := fun h => hW (Finset.mem_powerset.mp hY h)
    rw [Finset.insert_sdiff_of_notMem _ h1, Finset.prod_insert (by simp [hW])]
    ring
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have h1 : W ∉ Y := fun h => hW (Finset.mem_powerset.mp hY h)
    have h2 : insert W D \ insert W Y = D \ Y := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨h | h, h3, h4⟩
        · exact absurd h h3
        · exact ⟨h, h4⟩
      · rintro ⟨h, h4⟩; exact ⟨Or.inr h, fun h5 => hW (h5 ▸ h), h4⟩
    rw [h2, Finset.prod_insert h1]
    ring

/-- All probabilities lie in `[0, 1]`. -/
def Prob01 (D : Finset α) (r : α → ℝ) : Prop := ∀ W ∈ D, 0 ≤ r W ∧ r W ≤ 1

theorem Prob01.of_insert {D : Finset α} {W : α} {r : α → ℝ} (h : Prob01 (insert W D) r) :
    Prob01 D r ∧ 0 ≤ r W ∧ r W ≤ 1 :=
  ⟨fun V hV => h V (Finset.mem_insert_of_mem hV), h W (Finset.mem_insert_self _ _)⟩

theorem pe_mono {D : Finset α} {r : α → ℝ} (hr : Prob01 D r) {f g : Finset α → ℝ}
    (h : ∀ Y ⊆ D, f Y ≤ g Y) : prodExp D r f ≤ prodExp D r g := by
  unfold prodExp
  refine Finset.sum_le_sum fun Y hY => ?_
  have hY' := Finset.mem_powerset.mp hY
  refine mul_le_mul_of_nonneg_left (h Y hY') (mul_nonneg ?_ ?_)
  · exact Finset.prod_nonneg fun W hW => (hr W (hY' hW)).1
  · exact Finset.prod_nonneg fun W hW => by linarith [(hr W (Finset.mem_sdiff.mp hW).1).2]

theorem pe_congr {D : Finset α} {r : α → ℝ} {f g : Finset α → ℝ} (h : ∀ Y ⊆ D, f Y = g Y) :
    prodExp D r f = prodExp D r g :=
  Finset.sum_congr rfl fun Y hY => by rw [h Y (Finset.mem_powerset.mp hY)]

theorem pe_add (D : Finset α) (r : α → ℝ) (f g : Finset α → ℝ) :
    prodExp D r (fun Y => f Y + g Y) = prodExp D r f + prodExp D r g := by
  unfold prodExp; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun Y _ => by ring

theorem pe_mul (D : Finset α) (r : α → ℝ) (c : ℝ) (f : Finset α → ℝ) :
    prodExp D r (fun Y => c * f Y) = c * prodExp D r f := by
  unfold prodExp; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Y _ => by ring

theorem pe_sub (D : Finset α) (r : α → ℝ) (f g : Finset α → ℝ) :
    prodExp D r (fun Y => f Y - g Y) = prodExp D r f - prodExp D r g := by
  unfold prodExp; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun Y _ => by ring

theorem pe_const (D : Finset α) (r : α → ℝ) (c : ℝ) : prodExp D r (fun _ => c) = c := by
  induction D using Finset.induction_on with
  | empty => rw [pe_empty]
  | insert W D hW ih => rw [pe_insert hW, ih]; ring

theorem pe_sum {ι : Type*} (D : Finset α) (r : α → ℝ) (s : Finset ι) (f : ι → Finset α → ℝ) :
    prodExp D r (fun Y => ∑ i ∈ s, f i Y) = ∑ i ∈ s, prodExp D r (f i) := by
  unfold prodExp; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun Y _ => by rw [Finset.mul_sum]

theorem pe_nonneg {D : Finset α} {r : α → ℝ} (hr : Prob01 D r) {f : Finset α → ℝ}
    (h : ∀ Y ⊆ D, 0 ≤ f Y) : 0 ≤ prodExp D r f := by
  rw [← pe_const D r 0]; exact pe_mono hr h

theorem pe_pos {D : Finset α} {r : α → ℝ} (hr : Prob01 D r) {f : Finset α → ℝ}
    (h : ∀ Y, 0 < f Y) : 0 < prodExp D r f := by
  induction D using Finset.induction_on generalizing f with
  | empty => rw [pe_empty]; exact h _
  | insert W D hW ih =>
    obtain ⟨h1, h2, h3⟩ := hr.of_insert
    rw [pe_insert hW]
    have a := ih h1 h
    have b := ih h1 (f := fun Y => f (insert W Y)) fun Y => h _
    rcases lt_or_eq_of_le h3 with h4 | h4
    · have := mul_pos (show 0 < 1 - r W by linarith) a
      have := mul_nonneg h2 b.le
      linarith
    · rw [h4]; linarith

theorem pe_abs_le {D : Finset α} {r : α → ℝ} (hr : Prob01 D r) (f : Finset α → ℝ) :
    |prodExp D r f| ≤ prodExp D r (fun Y => |f Y|) := by
  rw [abs_le]
  constructor
  · have h := pe_mono hr (f := fun Y => (-1) * |f Y|) (g := f) fun Y _ => by
      linarith [neg_abs_le (f Y)]
    rw [pe_mul] at h; linarith
  · exact pe_mono hr fun Y _ => le_abs_self _

/-- A matching (or any set) `B` is contained in the random list with probability `∏ r`. -/
theorem pe_superset {D B : Finset α} (hB : B ⊆ D) (r : α → ℝ) :
    prodExp D r (fun Y => if B ⊆ Y then (1 : ℝ) else 0) = ∏ W ∈ B, r W := by
  induction D using Finset.induction_on generalizing B with
  | empty =>
    have : B = ∅ := Finset.subset_empty.mp hB
    subst this; rw [pe_empty]; simp
  | insert W D hW ih =>
    rw [pe_insert hW]
    by_cases hWB : W ∈ B
    · have h1 : prodExp D r (fun Y => if B ⊆ Y then (1 : ℝ) else 0) = 0 := by
        refine Eq.trans ?_ (pe_const D r 0)
        exact pe_congr fun Y hY => ite_eq_right fun h => hW (hY (h hWB))
      have h2 : prodExp D r (fun Y => if B ⊆ insert W Y then (1 : ℝ) else 0)
          = prodExp D r (fun Y => if B.erase W ⊆ Y then (1 : ℝ) else 0) := by
        refine pe_congr fun Y _ => ?_
        simp only [Finset.subset_insert_iff]
      have h3 : B.erase W ⊆ D := fun x hx => by
        rcases Finset.mem_insert.mp (hB (Finset.mem_of_mem_erase hx)) with h | h
        · exact absurd h (Finset.ne_of_mem_erase hx)
        · exact h
      rw [h1, h2, ih h3, mul_zero, zero_add, Finset.mul_prod_erase _ _ hWB]
    · have h3 : B ⊆ D := fun x hx => by
        rcases Finset.mem_insert.mp (hB hx) with h | h
        · exact absurd (h ▸ hx) hWB
        · exact h
      have h2 : prodExp D r (fun Y => if B ⊆ insert W Y then (1 : ℝ) else 0)
          = prodExp D r (fun Y => if B ⊆ Y then (1 : ℝ) else 0) := by
        refine pe_congr fun Y _ => ?_
        simp only [Finset.subset_insert_iff_of_notMem hWB]
      rw [h2, ih h3]; ring

/-- Splitting the coordinates into two disjoint groups. -/
theorem pe_union {D₁ D₂ : Finset α} (h : Disjoint D₁ D₂) (r : α → ℝ) (f : Finset α → ℝ) :
    prodExp (D₁ ∪ D₂) r f = prodExp D₁ r (fun X => prodExp D₂ r (fun Y => f (X ∪ Y))) := by
  induction D₁ using Finset.induction_on generalizing f with
  | empty => rw [pe_empty]; simp
  | insert W D hW ih =>
    rw [Finset.disjoint_insert_left] at h
    rw [Finset.insert_union, pe_insert (by simp [hW, h.1]), pe_insert hW, ih h.2, ih h.2]
    congr 2
    refine pe_congr fun X _ => pe_congr fun Y _ => by rw [Finset.insert_union]

/-- Expectation of a function that does not see the coordinate `W`. -/
theorem pe_erase {D : Finset α} {W : α} (hW : W ∈ D) (r : α → ℝ) (f : Finset α → ℝ) :
    prodExp D r (fun Y => f (Y.erase W)) = prodExp (D.erase W) r f := by
  have h := Finset.notMem_erase W D
  nth_rewrite 1 [← Finset.insert_erase hW]
  rw [pe_insert h]
  have h1 : prodExp (D.erase W) r (fun Y => f (Y.erase W)) = prodExp (D.erase W) r f :=
    pe_congr fun Y hY => by rw [Finset.erase_eq_of_notMem fun h' => h (hY h')]
  have h2 : prodExp (D.erase W) r (fun Y => f ((insert W Y).erase W)) = prodExp (D.erase W) r f :=
    pe_congr fun Y hY => by rw [Finset.erase_insert fun h' => h (hY h')]
  rw [h1, h2]; ring

/-- Conditioning on the absence of `W`. -/
theorem pe_absent {D : Finset α} {W : α} (hW : W ∈ D) (r : α → ℝ) (f : Finset α → ℝ) :
    prodExp D r (fun Y => if W ∈ Y then 0 else f Y)
      = (1 - r W) * prodExp D r (fun Y => f (Y.erase W)) := by
  have h := Finset.notMem_erase W D
  rw [pe_erase hW]
  nth_rewrite 1 [← Finset.insert_erase hW]
  rw [pe_insert h]
  have h1 : prodExp (D.erase W) r (fun Y => if W ∈ Y then 0 else f Y) = prodExp (D.erase W) r f :=
    pe_congr fun Y hY => ite_eq_right fun h' => h (hY h')
  have h2 : prodExp (D.erase W) r (fun Y => if W ∈ insert W Y then 0 else f (insert W Y)) = 0 := by
    refine Eq.trans ?_ (pe_const (D.erase W) r 0)
    exact pe_congr fun Y _ => ite_eq_left (Finset.mem_insert_self _ _)
  rw [h1, h2]; ring

/-- Conditioning on the presence of `W`. -/
theorem pe_present {D : Finset α} {W : α} (hW : W ∈ D) (r : α → ℝ) (f : Finset α → ℝ) :
    prodExp D r (fun Y => if W ∈ Y then f Y else 0)
      = r W * prodExp D r (fun Y => f (insert W (Y.erase W))) := by
  have h := Finset.notMem_erase W D
  rw [pe_erase hW (f := fun Y => f (insert W Y))]
  nth_rewrite 1 [← Finset.insert_erase hW]
  rw [pe_insert h]
  have h1 : prodExp (D.erase W) r (fun Y => if W ∈ Y then f Y else 0) = 0 := by
    refine Eq.trans ?_ (pe_const (D.erase W) r 0)
    exact pe_congr fun Y hY => ite_eq_right fun h' => h (hY h')
  have h2 : prodExp (D.erase W) r (fun Y => if W ∈ insert W Y then f (insert W Y) else 0)
      = prodExp (D.erase W) r (fun Y => f (insert W Y)) :=
    pe_congr fun Y _ => ite_eq_left (Finset.mem_insert_self _ _)
  rw [h1, h2]; ring

/-! ### Efron-Stein -/

/-- Variance under the product measure. -/
noncomputable def prodVar (D : Finset α) (r : α → ℝ) (f : Finset α → ℝ) : ℝ :=
  prodExp D r (fun Y => f Y ^ 2) - prodExp D r f ^ 2

theorem pe_sq_le {D : Finset α} {r : α → ℝ} (hr : Prob01 D r) (f : Finset α → ℝ) :
    prodExp D r f ^ 2 ≤ prodExp D r (fun Y => f Y ^ 2) := by
  have h := pe_nonneg hr (f := fun Y => (f Y - prodExp D r f) ^ 2) fun Y _ => sq_nonneg _
  set m := prodExp D r f with hm
  have e : prodExp D r (fun Y => (f Y - m) ^ 2) = prodExp D r (fun Y => f Y ^ 2) - m ^ 2 := by
    have : (fun Y => (f Y - m) ^ 2) = fun Y => f Y ^ 2 + (-(2 * m)) * f Y + m ^ 2 := by
      funext Y; ring
    rw [this, pe_add, pe_add, pe_mul, pe_const, ← hm]; ring
  rw [e] at h; linarith

theorem prodVar_nonneg {D : Finset α} {r : α → ℝ} (hr : Prob01 D r) (f : Finset α → ℝ) :
    0 ≤ prodVar D r f := sub_nonneg.mpr (pe_sq_le hr f)

theorem prodVar_eq {D : Finset α} {r : α → ℝ} (f : Finset α → ℝ) :
    prodVar D r f = prodExp D r (fun Y => (f Y - prodExp D r f) ^ 2) := by
  set m := prodExp D r f with hm
  have : (fun Y => (f Y - m) ^ 2) = fun Y => f Y ^ 2 + (-(2 * m)) * f Y + m ^ 2 := by
    funext Y; ring
  rw [this, pe_add, pe_add, pe_mul, pe_const, ← hm]; unfold prodVar; rw [← hm]; ring

/-- (185): the Efron-Stein inequality. -/
theorem pe_var_le {D : Finset α} {r : α → ℝ} (hr : Prob01 D r) (f : Finset α → ℝ) :
    prodVar D r f ≤ ∑ W ∈ D, r W * (1 - r W)
      * prodExp D r (fun Y => (f (insert W Y) - f (Y.erase W)) ^ 2) := by
  induction D using Finset.induction_on generalizing f with
  | empty => simp [prodVar, pe_empty]
  | insert V D hV ih =>
    obtain ⟨h1, h2, h3⟩ := hr.of_insert
    have a := ih h1 f
    have b := ih h1 (fun Y => f (insert V Y))
    unfold prodVar at a b ⊢
    set m₀ := prodExp D r f
    set m₁ := prodExp D r (fun Y => f (insert V Y))
    have hj := pe_sq_le h1 (fun Y => f (insert V Y) - f Y)
    rw [pe_sub] at hj
    have e0 : prodExp (insert V D) r (fun Y => (f (insert V Y) - f (Y.erase V)) ^ 2)
        = prodExp D r (fun Y => (f (insert V Y) - f Y) ^ 2) := by
      rw [pe_insert hV]
      have c1 : prodExp D r (fun Y => (f (insert V Y) - f (Y.erase V)) ^ 2)
          = prodExp D r (fun Y => (f (insert V Y) - f Y) ^ 2) :=
        pe_congr fun Y hY => by rw [Finset.erase_eq_of_notMem fun h => hV (hY h)]
      have c2 : prodExp D r (fun Y => (f (insert V (insert V Y)) - f ((insert V Y).erase V)) ^ 2)
          = prodExp D r (fun Y => (f (insert V Y) - f Y) ^ 2) :=
        pe_congr fun Y hY => by
          rw [Finset.erase_insert fun h => hV (hY h), Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      rw [c1, c2]; ring
    have e1 : ∀ W ∈ D, prodExp (insert V D) r (fun Y => (f (insert W Y) - f (Y.erase W)) ^ 2)
        = (1 - r V) * prodExp D r (fun Y => (f (insert W Y) - f (Y.erase W)) ^ 2)
          + r V * prodExp D r (fun Y => (f (insert V (insert W Y)) - f (insert V (Y.erase W))) ^ 2) := by
      intro W hW
      have hne : W ≠ V := fun h => hV (h ▸ hW)
      rw [pe_insert hV]
      congr 2
      refine pe_congr fun Y _ => ?_
      rw [Finset.insert_comm, Finset.erase_insert_of_ne hne.symm]
    rw [Finset.sum_insert hV, e0, pe_insert hV, pe_insert hV]
    have e2 : ∑ W ∈ D, r W * (1 - r W)
        * prodExp (insert V D) r (fun Y => (f (insert W Y) - f (Y.erase W)) ^ 2)
        = (1 - r V) * (∑ W ∈ D, r W * (1 - r W)
            * prodExp D r (fun Y => (f (insert W Y) - f (Y.erase W)) ^ 2))
          + r V * (∑ W ∈ D, r W * (1 - r W)
            * prodExp D r (fun Y => (f (insert V (insert W Y)) - f (insert V (Y.erase W))) ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun W hW => by rw [e1 W hW]; ring
    rw [e2]
    have c0 : 0 ≤ 1 - r V := by linarith
    have a' := mul_le_mul_of_nonneg_left a c0
    have b' := mul_le_mul_of_nonneg_left b h2
    have j' := mul_le_mul_of_nonneg_left hj (mul_nonneg h2 c0)
    nlinarith

/-- Chebyshev's inequality under the product measure. -/
theorem pe_chebyshev {D : Finset α} {r : α → ℝ} (hr : Prob01 D r) (f : Finset α → ℝ) {t : ℝ}
    (ht : 0 < t) :
    prodExp D r (fun Y => if t ≤ |f Y - prodExp D r f| then (1 : ℝ) else 0) ≤ prodVar D r f / t ^ 2 := by
  rw [prodVar_eq, le_div_iff₀ (by positivity), mul_comm, ← pe_mul]
  refine pe_mono hr fun Y _ => ?_
  split_ifs with h
  · rw [mul_one, ← sq_abs (f Y - _)]; exact pow_le_pow_left₀ ht.le h 2
  · rw [mul_zero]; exact sq_nonneg _

/-- Markov's inequality under the product measure. -/
theorem pe_markov {D : Finset α} {r : α → ℝ} (hr : Prob01 D r) {f : Finset α → ℝ}
    (hf : ∀ Y ⊆ D, 0 ≤ f Y) {t : ℝ} (ht : 0 < t) :
    prodExp D r (fun Y => if t ≤ f Y then (1 : ℝ) else 0) ≤ prodExp D r f / t := by
  rw [le_div_iff₀ ht, mul_comm, ← pe_mul]
  refine pe_mono hr fun Y hY => ?_
  split_ifs with h
  · linarith
  · rw [mul_zero]; exact hf Y hY

/-! ### Entropy -/

/-- `ℓ(a, b) = a log(a / b) - a + b`. -/
noncomputable def ell (a b : ℝ) : ℝ := a * (Real.log a - Real.log b) - a + b

/-- The log-sum inequality in tangent form. -/
theorem ell_ge {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a * Real.log c - c * b + b ≤ ell a b := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < a / (b * c) by positivity)
  rw [Real.log_div ha.ne' (by positivity), Real.log_mul hb.ne' hc.ne', inv_div] at h
  have h2 := mul_le_mul_of_nonneg_left h ha.le
  have e : a * (1 - b * c / a) = a - b * c := by field_simp
  rw [e] at h2
  unfold ell; nlinarith

theorem pe_ell {D : Finset α} {r : α → ℝ} (hr : Prob01 D r) {f g : Finset α → ℝ}
    (hf : ∀ Y, 0 < f Y) (hg : ∀ Y, 0 < g Y) :
    ell (prodExp D r f) (prodExp D r g) ≤ prodExp D r (fun Y => ell (f Y) (g Y)) := by
  have hm := pe_pos hr hf
  have hm' := pe_pos hr hg
  set m := prodExp D r f with hm1
  set m' := prodExp D r g with hm2
  have hc : 0 < m / m' := by positivity
  have h := pe_mono hr (f := fun Y => Real.log (m / m') * f Y + (1 - m / m') * g Y)
    (g := fun Y => ell (f Y) (g Y)) fun Y _ => by
      have := ell_ge (hf Y) (hg Y) hc; linarith
  rw [pe_add, pe_mul, pe_mul, ← hm1, ← hm2] at h
  refine le_trans (le_of_eq ?_) h
  unfold ell
  rw [Real.log_div hm.ne' hm'.ne']
  field_simp; ring

/-- Entropy of a positive function. -/
noncomputable def prodEnt (D : Finset α) (r : α → ℝ) (Z : Finset α → ℝ) : ℝ :=
  prodExp D r (fun Y => Z Y * Real.log (Z Y)) - prodExp D r Z * Real.log (prodExp D r Z)

/-- Two-point entropy against the reference value at `0`. -/
theorem two_point_ent {r a b : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    (1 - r) * (b * Real.log b) + r * (a * Real.log a)
      - ((1 - r) * b + r * a) * Real.log ((1 - r) * b + r * a) ≤ r * ell a b := by
  set m := (1 - r) * b + r * a with hm
  have hm0 : 0 < m := by
    rcases lt_or_eq_of_le h1 with h | h
    · have := mul_pos (show 0 < 1 - r by linarith) hb
      have := mul_nonneg h0 ha.le; linarith
    · rw [hm, h]; linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hm0 hb)
  rw [Real.log_div hm0.ne' hb.ne', inv_div] at h
  have h2 := mul_le_mul_of_nonneg_left h hm0.le
  have e : m * (1 - b / m) = m - b := by field_simp
  rw [e] at h2
  have e2 : m - b = r * (a - b) := by rw [hm]; ring
  unfold ell
  have e3 : m * Real.log b = (1 - r) * (b * Real.log b) + r * a * Real.log b := by rw [hm]; ring
  nlinarith

/-- Tensorization of entropy. -/
theorem pe_ent_le {D : Finset α} {r : α → ℝ} (hr : Prob01 D r) {Z : Finset α → ℝ}
    (hZ : ∀ Y, 0 < Z Y) :
    prodEnt D r Z ≤ ∑ W ∈ D, r W * prodExp D r (fun Y => ell (Z (insert W Y)) (Z (Y.erase W))) := by
  induction D using Finset.induction_on generalizing Z with
  | empty => simp [prodEnt, pe_empty]
  | insert V D hV ih =>
    obtain ⟨h1, h2, h3⟩ := hr.of_insert
    have a := ih h1 hZ
    have b := ih h1 (Z := fun Y => Z (insert V Y)) fun Y => hZ _
    unfold prodEnt at a b ⊢
    have hm0 := pe_pos h1 hZ
    have hm1 := pe_pos h1 (f := fun Y => Z (insert V Y)) fun Y => hZ _
    have hj := pe_ell h1 (f := fun Y => Z (insert V Y)) (g := Z) (fun Y => hZ _) hZ
    have ht := two_point_ent h2 h3 hm1 hm0
    have e0 : prodExp (insert V D) r (fun Y => ell (Z (insert V Y)) (Z (Y.erase V)))
        = prodExp D r (fun Y => ell (Z (insert V Y)) (Z Y)) := by
      rw [pe_insert hV]
      have c1 : prodExp D r (fun Y => ell (Z (insert V Y)) (Z (Y.erase V)))
          = prodExp D r (fun Y => ell (Z (insert V Y)) (Z Y)) :=
        pe_congr fun Y hY => by rw [Finset.erase_eq_of_notMem fun h => hV (hY h)]
      have c2 : prodExp D r (fun Y => ell (Z (insert V (insert V Y))) (Z ((insert V Y).erase V)))
          = prodExp D r (fun Y => ell (Z (insert V Y)) (Z Y)) :=
        pe_congr fun Y hY => by
          rw [Finset.erase_insert fun h => hV (hY h), Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      rw [c1, c2]; ring
    have e1 : ∀ W ∈ D, prodExp (insert V D) r (fun Y => ell (Z (insert W Y)) (Z (Y.erase W)))
        = (1 - r V) * prodExp D r (fun Y => ell (Z (insert W Y)) (Z (Y.erase W)))
          + r V * prodExp D r (fun Y => ell (Z (insert V (insert W Y))) (Z (insert V (Y.erase W)))) := by
      intro W hW
      have hne : W ≠ V := fun h => hV (h ▸ hW)
      rw [pe_insert hV]
      congr 2
      refine pe_congr fun Y _ => ?_
      rw [Finset.insert_comm, Finset.erase_insert_of_ne hne.symm]
    have e2 : ∑ W ∈ D, r W * prodExp (insert V D) r (fun Y => ell (Z (insert W Y)) (Z (Y.erase W)))
        = (1 - r V) * (∑ W ∈ D, r W * prodExp D r (fun Y => ell (Z (insert W Y)) (Z (Y.erase W))))
          + r V * (∑ W ∈ D, r W
            * prodExp D r (fun Y => ell (Z (insert V (insert W Y))) (Z (insert V (Y.erase W))))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun W hW => by rw [e1 W hW]; ring
    rw [Finset.sum_insert hV, e0, e2, pe_insert hV, pe_insert hV]
    have a' := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - r V by linarith)
    have b' := mul_le_mul_of_nonneg_left b h2
    have j' := mul_le_mul_of_nonneg_left hj h2
    linarith

theorem ell_exp_le {x δ : ℝ} (hδ : |δ| ≤ 1) :
    ell (Real.exp (x + δ)) (Real.exp x) ≤ 2 * Real.exp x * δ ^ 2 := by
  unfold ell
  rw [Real.log_exp, Real.log_exp, Real.exp_add]
  have h1 := Real.abs_exp_sub_one_sub_id_le hδ
  have h2 := Real.abs_exp_sub_one_le hδ
  have hx := Real.exp_pos x
  have h3 : Real.exp δ * δ - Real.exp δ + 1 ≤ 2 * δ ^ 2 := by
    have h4 : (Real.exp δ - 1) * δ ≤ |Real.exp δ - 1| * |δ| := by rw [← abs_mul]; exact le_abs_self _
    have h5 : |Real.exp δ - 1| * |δ| ≤ 2 * |δ| * |δ| := by gcongr
    have h6 : |δ| * |δ| = δ ^ 2 := by rw [← sq, sq_abs]
    have h7 := (abs_le.mp h1).1
    -- the sharper form of the first term is not needed
    have h8 : Real.exp δ ≥ 1 + δ := by linarith [Real.add_one_le_exp δ]
    nlinarith
  nlinarith

/-- The entropy bound of Lemma 16.2 for a function whose weighted squared increments at absent
coordinates are bounded by `v₀` for **every** list. -/
theorem ent_exp_le {D : Finset α} {r : α → ℝ} (hr : ∀ W ∈ D, 0 ≤ r W ∧ r W ≤ 1 / 2)
    {X : Finset α → ℝ} {v₀ : ℝ} (hX1 : ∀ Y ⊆ D, ∀ W ∈ D, |X (insert W Y) - X Y| ≤ 1)
    (hX2 : ∀ Y ⊆ D, ∑ W ∈ D \ Y, r W * (X (insert W Y) - X Y) ^ 2 ≤ v₀) {t : ℝ} (ht : |t| ≤ 1) :
    prodEnt D r (fun Y => Real.exp (t * X Y)) ≤ 4 * v₀ * t ^ 2 * prodExp D r (fun Y => Real.exp (t * X Y)) := by
  have hr' : Prob01 D r := fun W hW => ⟨(hr W hW).1, by linarith [(hr W hW).2]⟩
  refine (pe_ent_le hr' fun Y => Real.exp_pos _).trans ?_
  have h1 : ∀ W ∈ D, r W * prodExp D r (fun Y => ell (Real.exp (t * X (insert W Y))) (Real.exp (t * X (Y.erase W))))
      ≤ prodExp D r (fun Y => if W ∈ Y then 0 else
          4 * t ^ 2 * (r W * (X (insert W Y) - X Y) ^ 2) * Real.exp (t * X Y)) := by
    intro W hW
    obtain ⟨r0, r1⟩ := hr W hW
    have h2 : prodExp D r (fun Y => ell (Real.exp (t * X (insert W Y))) (Real.exp (t * X (Y.erase W))))
        ≤ prodExp D r (fun Y => (fun Y' => 2 * t ^ 2 * (X (insert W Y') - X Y') ^ 2
            * Real.exp (t * X Y')) (Y.erase W)) := by
      refine pe_mono hr' fun Y hY => ?_
      have h3 : insert W Y = insert W (Y.erase W) := by
        by_cases h : W ∈ Y
        · rw [Finset.insert_erase h, Finset.insert_eq_of_mem h]
        · rw [Finset.erase_eq_of_notMem h]
      have h4 := hX1 (Y.erase W) ((Finset.erase_subset _ _).trans hY) W hW
      rw [h3]
      set δ := X (insert W (Y.erase W)) - X (Y.erase W) with hδ
      have h5 : t * X (insert W (Y.erase W)) = t * X (Y.erase W) + t * δ := by rw [hδ]; ring
      have h6 : |t * δ| ≤ 1 := by
        rw [abs_mul]
        calc |t| * |δ| ≤ 1 * 1 := mul_le_mul ht h4 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      rw [h5]
      refine (ell_exp_le h6).trans (le_of_eq ?_)
      have h7 : insert W (Y.erase W) = insert W (Y.erase W) := rfl
      simp only [← hδ]; ring
    have h8 := pe_absent hW r (fun Y' => 2 * t ^ 2 * (X (insert W Y') - X Y') ^ 2 * Real.exp (t * X Y'))
    set E := prodExp D r (fun Y => (fun Y' => 2 * t ^ 2 * (X (insert W Y') - X Y') ^ 2
            * Real.exp (t * X Y')) (Y.erase W)) with hE
    have hE0 : 0 ≤ E := pe_nonneg hr' fun Y _ => by positivity
    have e : prodExp D r (fun Y => if W ∈ Y then 0 else
          4 * t ^ 2 * (r W * (X (insert W Y) - X Y) ^ 2) * Real.exp (t * X Y))
        = 2 * r W * ((1 - r W) * E) := by
      rw [hE, ← h8, ← pe_mul]
      refine pe_congr fun Y _ => ?_
      split_ifs <;> ring
    rw [e]
    have h9 := mul_le_mul_of_nonneg_left h2 r0
    have h10 : r W * E ≤ 2 * r W * ((1 - r W) * E) := by
      have := mul_nonneg r0 hE0
      nlinarith
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← pe_sum, ← pe_mul]
  refine pe_mono hr' fun Y hY => ?_
  have h2 : ∑ W ∈ D, (if W ∈ Y then 0 else 4 * t ^ 2 * (r W * (X (insert W Y) - X Y) ^ 2) * Real.exp (t * X Y))
      = 4 * t ^ 2 * Real.exp (t * X Y) * ∑ W ∈ D \ Y, r W * (X (insert W Y) - X Y) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.filter_notMem_eq_sdiff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun W _ => ?_
    by_cases h : W ∈ Y
    · simp [h]
    · simp only [h, ite_false, not_false_eq_true, ite_true]; ring
  rw [h2]
  have := mul_le_mul_of_nonneg_left (hX2 Y hY) (show 0 ≤ 4 * t ^ 2 * Real.exp (t * X Y) by positivity)
  linarith

/-- The Herbst argument for `0 < t ≤ 1`. -/
theorem herbst {D : Finset α} {r : α → ℝ} (hr : Prob01 D r) (X : Finset α → ℝ) {v : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → prodEnt D r (fun Y => Real.exp (t * X Y))
      ≤ v * t ^ 2 * prodExp D r (fun Y => Real.exp (t * X Y))) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.log (prodExp D r (fun Y => Real.exp (t * X Y))) ≤ t * prodExp D r X + v * t ^ 2 := by
  set E : ℝ → ℝ := fun s => prodExp D r (fun Y => Real.exp (s * X Y)) with hE
  set E' : ℝ → ℝ := fun s => prodExp D r (fun Y => X Y * Real.exp (s * X Y)) with hE'
  have hpos : ∀ s, 0 < E s := fun s => pe_pos hr fun Y => Real.exp_pos _
  have hder : ∀ s, HasDerivAt E (E' s) s := by
    intro s
    have h1 : ∀ Y ∈ D.powerset, HasDerivAt
        (fun s : ℝ => ((∏ W ∈ Y, r W) * ∏ W ∈ D \ Y, (1 - r W)) * Real.exp (s * X Y))
        (((∏ W ∈ Y, r W) * ∏ W ∈ D \ Y, (1 - r W)) * (X Y * Real.exp (s * X Y))) s := by
      intro Y _
      have h2 : HasDerivAt (fun s : ℝ => s * X Y) (X Y) s := by
        simpa using (hasDerivAt_id s).mul_const (X Y)
      have h3 := (h2.exp).const_mul ((∏ W ∈ Y, r W) * ∏ W ∈ D \ Y, (1 - r W))
      convert h3 using 1; ring
    exact HasDerivAt.fun_sum h1
  have hlog : ∀ s, HasDerivAt (fun s => Real.log (E s)) (E' s / E s) s := fun s =>
    (hder s).log (hpos s).ne'
  have hE0 : E 0 = 1 := by simp only [hE, zero_mul, Real.exp_zero]; exact pe_const _ _ _
  have hE'0 : E' 0 = prodExp D r X := by
    simp only [hE', zero_mul, Real.exp_zero, mul_one]
  have hent : ∀ s, prodEnt D r (fun Y => Real.exp (s * X Y)) = s * E' s - E s * Real.log (E s) := by
    intro s
    unfold prodEnt
    simp only [Real.log_exp]
    congr 1
    rw [hE', ← pe_mul]
    exact pe_congr fun Y _ => by ring
  -- `log E(s) / s - v s` decreases
  set φ : ℝ → ℝ := fun s => Real.log (E s) / s - v * s with hφ
  have hφd : ∀ s, 0 < s → HasDerivAt φ ((E' s / E s * s - Real.log (E s)) / s ^ 2 - v) s := by
    intro s hs
    have h1 := (hlog s).div (hasDerivAt_id s) hs.ne'
    have h2 := (hasDerivAt_id s).const_mul v
    have h3 : HasDerivAt φ ((E' s / E s * id s - Real.log (E s) * 1) / id s ^ 2 - v * 1) s :=
      h1.sub h2
    exact h3.congr_deriv (by simp)
  have hanti : AntitoneOn φ (Set.Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      (fun s hs => (hφd s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hφd s (interior_subset hs).1).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    obtain ⟨hs0, hs1⟩ := interior_subset hs
    rw [(hφd s hs0).deriv, sub_nonpos, div_le_iff₀ (by positivity)]
    have h1 := h s hs0 hs1
    rw [hent s] at h1
    have h2 : E s * (E' s / E s * s - Real.log (E s)) ≤ E s * (v * s ^ 2) := by
      have : E s * (E' s / E s * s - Real.log (E s)) = s * E' s - E s * Real.log (E s) := by
        have := (hpos s).ne'; field_simp
      rw [this]; linarith
    exact le_of_mul_le_mul_left h2 (hpos s)
  have hlim : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds (prodExp D r X)) := by
    have h1 := (hlog 0).tendsto_slope
    rw [hE'0, hE0, div_one] at h1
    have h2 : Filter.Tendsto (slope (fun s => Real.log (E s)) 0) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (prodExp D r X)) :=
      h1.mono_left (nhdsWithin_mono _ fun s hs => (ne_of_gt hs))
    have h3 : Filter.Tendsto (fun s : ℝ => v * s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have : Filter.Tendsto (fun s : ℝ => v * s) (nhds 0) (nhds (v * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h4 := h2.sub h3
    rw [sub_zero] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [hφ, slope_def_field, hE0, Real.log_one, sub_zero]
  have hle : φ t ≤ prodExp D r X := by
    refine ge_of_tendsto hlim ?_
    have : Set.Ioo (0 : ℝ) t ∈ nhdsWithin 0 (Set.Ioi 0) := Ioo_mem_nhdsGT ht0
    filter_upwards [this] with s hs
    exact hanti ⟨hs.1, hs.2.le.trans ht1⟩ ⟨ht0, ht1⟩ hs.2.le
  have h5 : Real.log (E t) / t ≤ prodExp D r X + v * t := by
    have : φ t = Real.log (E t) / t - v * t := rfl
    linarith
  rw [div_le_iff₀ ht0] at h5
  have h6 : (prodExp D r X + v * t) * t = t * prodExp D r X + v * t ^ 2 := by ring
  rw [← h6]; exact h5

/-- (186): two-sided bound for the logarithmic moment generating function. -/
theorem pe_mgf {D : Finset α} {r : α → ℝ} (hr : ∀ W ∈ D, 0 ≤ r W ∧ r W ≤ 1 / 2)
    {X : Finset α → ℝ} {v₀ : ℝ} (hX1 : ∀ Y ⊆ D, ∀ W ∈ D, |X (insert W Y) - X Y| ≤ 1)
    (hX2 : ∀ Y ⊆ D, ∑ W ∈ D \ Y, r W * (X (insert W Y) - X Y) ^ 2 ≤ v₀) {t : ℝ} (ht : |t| ≤ 1) :
    Real.log (prodExp D r (fun Y => Real.exp (t * (X Y - prodExp D r X)))) ≤ 4 * v₀ * t ^ 2 := by
  have hr' : Prob01 D r := fun W hW => ⟨(hr W hW).1, by linarith [(hr W hW).2]⟩
  have key : ∀ t : ℝ, prodExp D r (fun Y => Real.exp (t * (X Y - prodExp D r X)))
      = Real.exp (-(t * prodExp D r X)) * prodExp D r (fun Y => Real.exp (t * X Y)) := by
    intro t
    rw [← pe_mul]
    refine pe_congr fun Y _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  rw [key, Real.log_mul (Real.exp_pos _).ne' (pe_pos hr' fun Y => Real.exp_pos _).ne', Real.log_exp]
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h1 := herbst hr' (fun Y => -X Y) (v := 4 * v₀) (fun s hs0 hs1 => ?_) (neg_pos.mpr h)
      (by rw [abs_of_neg h] at ht; exact ht)
    · have e1 : prodExp D r (fun Y => -X Y) = -prodExp D r X := by
        have := pe_mul D r (-1) X; simpa using this
      have e2 : (fun Y => Real.exp (-t * -X Y)) = fun Y => Real.exp (t * X Y) := by
        funext Y; congr 1; ring
      rw [e1, e2] at h1
      nlinarith
    · refine ent_exp_le hr (X := fun Y => -X Y) (fun Y hY W hW => ?_) (fun Y hY => ?_)
        (by rw [abs_of_pos hs0]; exact hs1)
      · have := hX1 Y hY W hW
        rw [← abs_neg]; simpa [sub_eq_add_neg, add_comm] using this
      · refine le_trans (le_of_eq (Finset.sum_congr rfl fun W _ => ?_)) (hX2 Y hY)
        ring
  · simp [pe_const]
  · have h1 := herbst hr' X (v := 4 * v₀) (fun s hs0 hs1 =>
      ent_exp_le hr hX1 hX2 (by rw [abs_of_pos hs0]; exact hs1)) h
      (by rw [abs_of_pos h] at ht; exact ht)
    linarith

end ChiGnpE2E.Corr
