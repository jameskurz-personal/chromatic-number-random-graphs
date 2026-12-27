module

public import ChiGnpE2E.V3CorrSpec
public import ChiGnpE2E.V3CorrCellNum
import Mathlib.Tactic

/-!
# Sums over Small Specifications (`V3CorrSmall`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The sum in Lemma 15.2 of Paper 13 v4 over the specifications of total mass at most `n^{0.1}`. Only the
marked pairs contribute to the exponent (`small_sum_le`); they give the intensities (172).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-- Sizes for a pair of colorings: `v₁, v₂` uncovered vertices, `w` common ones, classes `t₁, t₂`, and
parts `b₁, b₂` of the labels of the other matching. -/
structure PD (n k : ℕ) (p q' : ℝ) (w v₁ v₂ : ℕ) {l₁ l₂ : ℕ} {μ₁ μ₂ : Type} [Fintype μ₁] [Fintype μ₂]
    (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ) (b₁ : μ₂ → ℕ) (b₂ : μ₁ → ℕ) : Prop where
  l₁ : l₁ ≤ n
  l₂ : l₂ ≤ n
  m₁ : Fintype.card μ₁ ≤ n
  m₂ : Fintype.card μ₂ ≤ n
  t₁ : ∀ c, t₁ c ≤ cap n p
  t₂ : ∀ c, t₂ c ≤ cap n p
  b₁ : ∀ c, b₁ c ≤ v3ACut n p
  b₂ : ∀ c, b₂ c ≤ v3ACut n p
  hq : QP n p q'
  w₁ : w ≤ v₁
  w₂ : w ≤ v₂
  v₁ : v₁ ≤ n
  v₂ : v₂ ≤ n
  wlo : (n : ℝ) - 2 / 1000 * n / v3H p ≤ w

variable {n k l₁ l₂ : ℕ} {p q' : ℝ} {μ₁ μ₂ : Type}

/-- Falling factorials that come with a cell. -/
noncomputable def fc (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ) (x : Cell l₁ l₂ μ₁ μ₂) (h : ℕ) : ℝ :=
  match x with
  | Sum.inl x => ((t₁ x.1).descFactorial h : ℝ) * ((t₂ x.2).descFactorial h : ℝ)
  | Sum.inr (Sum.inl x) => ((t₁ x.1).descFactorial h : ℝ)
  | Sum.inr (Sum.inr x) => ((t₂ x.2).descFactorial h : ℝ)

/-- Number of choices of names in a cell. -/
noncomputable def nc (b₁ : μ₂ → ℕ) (b₂ : μ₁ → ℕ) (x : Cell l₁ l₂ μ₁ μ₂) (h : ℕ) : ℝ :=
  match x with
  | Sum.inl _ => ((h.factorial : ℕ) : ℝ)⁻¹
  | Sum.inr (Sum.inl x) => ((b₁ x.2).choose h : ℝ)
  | Sum.inr (Sum.inr x) => ((b₂ x.1).choose h : ℝ)

theorem fc_nonneg (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ) (x : Cell l₁ l₂ μ₁ μ₂) (h : ℕ) : 0 ≤ fc t₁ t₂ x h := by
  rcases x with x | x | x <;> simp only [fc] <;> positivity

theorem nc_nonneg (b₁ : μ₂ → ℕ) (b₂ : μ₁ → ℕ) (x : Cell l₁ l₂ μ₁ μ₂) (h : ℕ) : 0 ≤ nc b₁ b₂ x h := by
  rcases x with x | x | x <;> simp only [nc] <;> positivity

/-- The rate attached to one name of a cell. -/
def rh (ρ ρ₁ ρ₂ : ℝ) (x : Cell l₁ l₂ μ₁ μ₂) : ℝ :=
  match x with
  | Sum.inl _ => ρ
  | Sum.inr (Sum.inl _) => ρ₁
  | Sum.inr (Sum.inr _) => ρ₂

/-- Weight of a marked set of size `h` in the cell `x`. -/
noncomputable def yw (s q' : ℝ) (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ) (b₁ : μ₂ → ℕ) (b₂ : μ₁ → ℕ)
    (x : Cell l₁ l₂ μ₁ μ₂) (h : ℕ) : ℝ := cw s q' x h * fc t₁ t₂ x h * nc b₁ b₂ x h

theorem yw_nonneg {s : ℝ} (hq : 0 ≤ q') (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ) (b₁ : μ₂ → ℕ) (b₂ : μ₁ → ℕ)
    (x : Cell l₁ l₂ μ₁ μ₂) (h : ℕ) : 0 ≤ yw s q' t₁ t₂ b₁ b₂ x h :=
  mul_nonneg (mul_nonneg (cw_nonneg hq x h) (fc_nonneg _ _ _ _)) (nc_nonneg _ _ _ _)

theorem yw_zero {s : ℝ} (hs : 0 < s) (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ) (b₁ : μ₂ → ℕ) (b₂ : μ₁ → ℕ)
    (x : Cell l₁ l₂ μ₁ μ₂) : yw s q' t₁ t₂ b₁ b₂ x 0 = 1 := by
  have h1 : cw s q' x 0 = 1 := by
    unfold cw; rw [ite_eq_right fun h => by have := h.2; push_cast at this; linarith, overlapCoeff_zero]
  unfold yw; rw [h1]
  rcases x with x | x | x <;> simp [fc, nc]

theorem yw_one {s : ℝ} (hs : 2 < s) (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ) (b₁ : μ₂ → ℕ) (b₂ : μ₁ → ℕ)
    (x : Cell l₁ l₂ μ₁ μ₂) : yw s q' t₁ t₂ b₁ b₂ x 1 = 0 := by
  have h1 : cw s q' x 1 = 0 := by
    unfold cw; rw [ite_eq_right fun h => by have := h.2; push_cast at this; linarith, overlapCoeff_one]
  unfold yw; rw [h1]; ring

theorem yw_two {s : ℝ} (hs : 3 < s) (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ) (b₁ : μ₂ → ℕ) (b₂ : μ₁ → ℕ)
    (x : Cell l₁ l₂ μ₁ μ₂) : yw s q' t₁ t₂ b₁ b₂ x 2 = (Real.exp q' - 1) * fc t₁ t₂ x 2 * nc b₁ b₂ x 2 := by
  have h1 : cw s q' x 2 = Real.exp q' - 1 := by
    unfold cw; rw [ite_eq_right fun h => by have := h.2; push_cast at this; linarith, overlapCoeff_two]
  unfold yw; rw [h1]

theorem cw_le {s : ℝ} (hq : 0 ≤ q') (x : Cell l₁ l₂ μ₁ μ₂) (h : ℕ) :
    cw s q' x h ≤ Real.exp (q' * (h.choose 2 : ℕ)) := by
  unfold cw; split_ifs
  · exact le_rfl
  · refine (overlapCoeff_le (by linarith [Real.one_le_exp hq]) h).trans (le_of_eq ?_)
    rw [add_sub_cancel, ← Real.exp_natCast_mul, mul_comm]

theorem sum_choose_le {l a : ℕ} {t : Fin l → ℕ} (ht : ∀ c, t c ≤ a) (hl : l ≤ n) (h : ℕ) :
    ∑ c, ((t c).choose h : ℝ) ≤ n * (a.choose h : ℝ) := by
  calc _ ≤ ∑ _c : Fin l, (a.choose h : ℝ) := Finset.sum_le_sum fun c _ => by
        exact_mod_cast Nat.choose_le_choose h (ht c)
    _ = l * (a.choose h : ℝ) := by simp
    _ ≤ _ := by gcongr

theorem fc_big {t₁ : Fin l₁ → ℕ} {t₂ : Fin l₂ → ℕ} {A : ℕ} (h1 : ∀ c, t₁ c ≤ A) (h2 : ∀ c, t₂ c ≤ A)
    (x : Cell l₁ l₂ μ₁ μ₂) {h : ℕ} (hh : A < h) : fc t₁ t₂ x h = 0 := by
  have e1 : ∀ c, (t₁ c).descFactorial h = 0 := fun c =>
    Nat.descFactorial_eq_zero_iff_lt.mpr ((h1 c).trans_lt hh)
  have e2 : ∀ c, (t₂ c).descFactorial h = 0 := fun c =>
    Nat.descFactorial_eq_zero_iff_lt.mpr ((h2 c).trans_lt hh)
  rcases x with x | x | x <;> simp [fc, e1, e2]

namespace SZ

variable [Fintype μ₁] [Fintype μ₂]

/-- Total weight of all cells of one kind for one size `h ≥ 1`. -/
theorem cells_le (S : SZ n k p) {w v₁ v₂ : ℕ} {t₁ : Fin l₁ → ℕ} {t₂ : Fin l₂ → ℕ} {b₁ : μ₂ → ℕ} {b₂ : μ₁ → ℕ}
    (D : PD n k p q' w v₁ v₂ t₁ t₂ b₁ b₂) (s : ℝ) {h : ℕ} (hh : h ≤ v3ACut n p) :
    ∑ x : Cell l₁ l₂ μ₁ μ₂, yw s q' t₁ t₂ b₁ b₂ x h ≤ 3 * (Real.exp (cellE n p q' h) * (n : ℝ) ^ h) := by
  have hq0 : 0 ≤ q' := S.q_pos.le.trans D.hq.1
  have hcapa : cap n p ≤ v3ACut n p := Nat.sub_le _ _
  have hn := S.n_pos
  set a := v3ACut n p with ha
  set E := Real.exp (q' * (h.choose 2 : ℕ)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hf : ((h.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h.factorial_ne_zero
  have hdf : ∀ t : ℕ, (t.descFactorial h : ℝ) = (h.factorial : ℝ) * (t.choose h : ℝ) := fun t => by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose _ _
  have hC : (0 : ℝ) < (a.choose h : ℝ) := by exact_mod_cast Nat.choose_pos hh
  have hT : E * ((n : ℝ) * a.choose h) * ((n : ℝ) * a.choose h) * (h.factorial : ℝ)
      = Real.exp (cellE n p q' h) * (n : ℝ) ^ h := by
    unfold cellE
    have e1 : (n : ℝ) ^ h = Real.exp (h * v3L n) := by rw [Real.exp_natCast_mul, S.exp_L]
    have e2 : Real.exp (2 * v3L n) = (n : ℝ) * n := by rw [two_mul, Real.exp_add, S.exp_L]
    have e3 : Real.exp (2 * Real.log (a.choose h : ℝ)) = (a.choose h : ℝ) * a.choose h := by
      rw [two_mul, Real.exp_add, Real.exp_log hC]
    rw [e1, ← Real.exp_add, sub_add_cancel, Real.exp_add, Real.exp_add, Real.exp_add, e2, e3,
      Real.exp_log (by positivity)]
    ring
  have s1 := sum_choose_le (n := n) (fun c => (D.t₁ c).trans hcapa) D.l₁ h
  have s2 := sum_choose_le (n := n) (fun c => (D.t₂ c).trans hcapa) D.l₂ h
  have s3 : ∑ c, ((b₁ c).choose h : ℝ) ≤ n * (a.choose h : ℝ) := by
    calc _ ≤ ∑ _c : μ₂, (a.choose h : ℝ) := Finset.sum_le_sum fun c _ => by
          exact_mod_cast Nat.choose_le_choose h (D.b₁ c)
      _ = Fintype.card μ₂ * (a.choose h : ℝ) := by simp
      _ ≤ _ := by gcongr; exact D.m₂
  have s4 : ∑ c, ((b₂ c).choose h : ℝ) ≤ n * (a.choose h : ℝ) := by
    calc _ ≤ ∑ _c : μ₁, (a.choose h : ℝ) := Finset.sum_le_sum fun c _ => by
          exact_mod_cast Nat.choose_le_choose h (D.b₂ c)
      _ = Fintype.card μ₁ * (a.choose h : ℝ) := by simp
      _ ≤ _ := by gcongr; exact D.m₁
  have hcwE : ∀ x : Cell l₁ l₂ μ₁ μ₂, cw s q' x h ≤ E := fun x => cw_le hq0 x h
  have key : ∑ x : Cell l₁ l₂ μ₁ μ₂, yw s q' t₁ t₂ b₁ b₂ x h
      ≤ ∑ x : Cell l₁ l₂ μ₁ μ₂, E * (fc t₁ t₂ x h * nc b₁ b₂ x h) := Finset.sum_le_sum fun x _ => by
    unfold yw; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcwE x) (mul_nonneg (fc_nonneg _ _ _ _) (nc_nonneg _ _ _ _))
  refine key.trans ?_
  rw [← Finset.mul_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, ← hT]
  have p1 : ∑ x : Fin l₁ × Fin l₂, fc t₁ t₂ (Sum.inl x : Cell l₁ l₂ μ₁ μ₂) h * nc b₁ b₂ (Sum.inl x : Cell l₁ l₂ μ₁ μ₂) h
      ≤ ((n : ℝ) * a.choose h) * ((n : ℝ) * a.choose h) * (h.factorial : ℝ) := by
    have e : ∑ x : Fin l₁ × Fin l₂, fc t₁ t₂ (Sum.inl x : Cell l₁ l₂ μ₁ μ₂) h * nc b₁ b₂ (Sum.inl x : Cell l₁ l₂ μ₁ μ₂) h
        = (∑ c, ((t₁ c).choose h : ℝ)) * (∑ c, ((t₂ c).choose h : ℝ)) * (h.factorial : ℝ) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [fc, nc, hdf]; field_simp
    rw [e]; gcongr
  have p2 : ∑ x : Fin l₁ × μ₂, fc t₁ t₂ (Sum.inr (Sum.inl x) : Cell l₁ l₂ μ₁ μ₂) h
        * nc b₁ b₂ (Sum.inr (Sum.inl x) : Cell l₁ l₂ μ₁ μ₂) h
      ≤ ((n : ℝ) * a.choose h) * ((n : ℝ) * a.choose h) * (h.factorial : ℝ) := by
    have e : ∑ x : Fin l₁ × μ₂, fc t₁ t₂ (Sum.inr (Sum.inl x) : Cell l₁ l₂ μ₁ μ₂) h
        * nc b₁ b₂ (Sum.inr (Sum.inl x) : Cell l₁ l₂ μ₁ μ₂) h
        = (∑ c, ((t₁ c).choose h : ℝ)) * (∑ c, ((b₁ c).choose h : ℝ)) * (h.factorial : ℝ) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [fc, nc, hdf]; ring
    rw [e]; gcongr
  have p3 : ∑ x : μ₁ × Fin l₂, fc t₁ t₂ (Sum.inr (Sum.inr x) : Cell l₁ l₂ μ₁ μ₂) h
        * nc b₁ b₂ (Sum.inr (Sum.inr x) : Cell l₁ l₂ μ₁ μ₂) h
      ≤ ((n : ℝ) * a.choose h) * ((n : ℝ) * a.choose h) * (h.factorial : ℝ) := by
    have e : ∑ x : μ₁ × Fin l₂, fc t₁ t₂ (Sum.inr (Sum.inr x) : Cell l₁ l₂ μ₁ μ₂) h
        * nc b₁ b₂ (Sum.inr (Sum.inr x) : Cell l₁ l₂ μ₁ μ₂) h
        = (∑ c, ((b₂ c).choose h : ℝ)) * (∑ c, ((t₂ c).choose h : ℝ)) * (h.factorial : ℝ) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [fc, nc, hdf]; ring
    rw [e]; gcongr
  calc _ ≤ E * ((((n : ℝ) * a.choose h) * ((n : ℝ) * a.choose h) * (h.factorial : ℝ))
        + ((((n : ℝ) * a.choose h) * ((n : ℝ) * a.choose h) * (h.factorial : ℝ))
        + (((n : ℝ) * a.choose h) * ((n : ℝ) * a.choose h) * (h.factorial : ℝ)))) := by gcongr
    _ = _ := by ring

/-- Rates close to `1 / n` cost at most `e^{0.01 L}` per cell. -/
theorem rate_pow (S : SZ n k p) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ * n ≤ 1 + 3 / 1000 / v3H p) {h : ℕ}
    (hh : h ≤ v3ACut n p) : (ρ * n) ^ h ≤ Real.exp (1 / 100 * v3L n) := by
  have hH := S.H_pos
  have h2 : ρ * n ≤ Real.exp (3 / 1000 / v3H p) := by linarith [Real.add_one_le_exp (3 / 1000 / v3H p)]
  refine (pow_le_pow_left₀ (mul_nonneg h0 (Nat.cast_nonneg _)) h2 h).trans ?_
  rw [← Real.exp_natCast_mul]
  refine Real.exp_le_exp.mpr ?_
  have h3 := (S.q_u (u := v3ACut n p) (by simp [IsLab])).2
  rw [S.q_eq] at h3
  have h4 : (h : ℝ) ≤ v3ACut n p := by exact_mod_cast hh
  have h5 := S.hL
  calc (h : ℝ) * (3 / 1000 / v3H p) ≤ v3ACut n p * (3 / 1000 / v3H p) := by gcongr
    _ = 3 / 1000 * (1 / v3H p * v3ACut n p) := by ring
    _ ≤ 3 / 1000 * (2 * v3L n + 3) := by gcongr
    _ ≤ _ := by linarith

theorem inv_w (S : SZ n k p) {w : ℕ} (h : (n : ℝ) - 2 / 1000 * n / v3H p ≤ w) :
    (9996 / 10000 : ℝ) * n ≤ w ∧ (w : ℝ)⁻¹ * n ≤ 1 + 3 / 1000 / v3H p := by
  have hn := S.n_pos
  have hH := S.hH
  have hH0 := S.H_pos
  have h1 : 2 / 1000 * (n : ℝ) / v3H p = n * (2 / 1000 / v3H p) := by ring
  set x := 1 / 1000 / v3H p with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 6000 := by rw [hx, div_le_iff₀ hH0]; linarith
  have e2 : 2 / 1000 / v3H p = 2 * x := by rw [hx]; ring
  have e3 : 3 / 1000 / v3H p = 3 * x := by rw [hx]; ring
  rw [h1, e2] at h
  rw [e3]
  have h3 : (9996 / 10000 : ℝ) * n ≤ w := by nlinarith
  refine ⟨h3, ?_⟩
  have hw : (0 : ℝ) < w := by linarith
  rw [inv_mul_le_iff₀ hw]
  have h4 : 0 ≤ n * (x * (1 - 6 * x)) := by
    refine mul_nonneg hn.le (mul_nonneg hx0.le (by linarith))
  nlinarith

end SZ

end ChiGnpE2E.Corr
