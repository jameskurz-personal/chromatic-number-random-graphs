module

public import ChiGnpE2E.V3CorrSmallSum
public import ChiGnpE2E.V3CorrEntNum
import Mathlib.Tactic

/-!
# Lists of Large Cells (`V3CorrList`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Cases (iii) and (iv) of Lemma 15.3 of Paper 13 v4. `Lw g` is the weight of a list `g` of large ordinary
cells, with an additional factor `e^{h / (100 H)}` for a cell of size `h`.

* `list_short`: lists of total size at most `w / (8 H)`; every cell gains `n^{-0.4}`.
* `list_long`: longer lists of total size at most `0.9 n`. Here `jensen` and `ent_num` are used.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

variable {n k l₁ l₂ : ℕ} {p q' : ℝ} {μ₁ μ₂ : Type} [Fintype μ₁] [Fintype μ₂]

/-- Additional weight per vertex. -/
noncomputable def th (p : ℝ) : ℝ := 1 / (100 * v3H p)

/-- Weight of a list of large cells. -/
noncomputable def Lw (p q' s : ℝ) (w : ℕ) (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ) (b₁ : μ₂ → ℕ) (b₂ : μ₁ → ℕ)
    (g : Fin l₁ × Fin l₂ → ℕ) : ℝ :=
  (∏ x, yw s q' t₁ t₂ b₁ b₂ (Sum.inl x : Cell l₁ l₂ μ₁ μ₂) (g x) * Real.exp (th p) ^ g x)
    / (w.descFactorial (∑ x, g x) : ℝ)

/-- Moment hypothesis (152) for the classes of the first coloring. -/
def Mom (k n : ℕ) (p : ℝ) (t₁ : Fin l₁ → ℕ) : Prop :=
  ∀ τ : ℝ, τ = 1 ∨ τ = 1 / 2 → ∑ c, Real.exp (τ * max ((t₁ c : ℝ) - v3S0 n p) 0)
    ≤ (1 + 105 / 100 * Real.exp (v3H p * τ ^ 2 / 2)) * k

namespace SZ

variable {w v₁ v₂ : ℕ} {t₁ : Fin l₁ → ℕ} {t₂ : Fin l₂ → ℕ} {b₁ : μ₂ → ℕ} {b₂ : μ₁ → ℕ}

/-- Powers `e^{c h / H}` for `h ≤ a`. -/
theorem exp_hH (S : SZ n k p) {c : ℝ} (hc : 0 ≤ c) {h : ℕ} (hh : h ≤ v3ACut n p) :
    Real.exp (c / v3H p) ^ h ≤ Real.exp (c * (2 * v3L n + 3)) := by
  rw [← Real.exp_natCast_mul]
  refine Real.exp_le_exp.mpr ?_
  have h3 := (S.q_u (u := v3ACut n p) (by simp [IsLab])).2
  rw [S.q_eq] at h3
  have h4 : (h : ℝ) ≤ v3ACut n p := by exact_mod_cast hh
  have hH := S.H_pos
  calc (h : ℝ) * (c / v3H p) ≤ v3ACut n p * (c / v3H p) := by gcongr
    _ = c * (1 / v3H p * v3ACut n p) := by ring
    _ ≤ _ := by gcongr

/-- One ordinary cell. -/
theorem cell_one (S : SZ n k p) (D : PD n k p q' w v₁ v₂ t₁ t₂ b₁ b₂) (s : ℝ) (x : Fin l₁ × Fin l₂) {h : ℕ}
    (hh : h ≤ v3ACut n p) : yw s q' t₁ t₂ b₁ b₂ (Sum.inl x : Cell l₁ l₂ μ₁ μ₂) h
      ≤ Real.exp (cellE n p q' h + h * v3L n - 2 * v3L n) := by
  have hq0 : 0 ≤ q' := S.q_pos.le.trans D.hq.1
  have hcapa : cap n p ≤ v3ACut n p := Nat.sub_le _ _
  have hC : (0 : ℝ) < ((v3ACut n p).choose h : ℝ) := by exact_mod_cast Nat.choose_pos hh
  have hf : (0 : ℝ) < ((h.factorial : ℕ) : ℝ) := by exact_mod_cast h.factorial_pos
  have hdf : ∀ t : ℕ, (t.descFactorial h : ℝ) = (h.factorial : ℝ) * (t.choose h : ℝ) := fun t => by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose _ _
  have e : Real.exp (cellE n p q' h + h * v3L n - 2 * v3L n)
      = Real.exp (q' * (h.choose 2 : ℕ)) * ((v3ACut n p).choose h * (v3ACut n p).choose h * (h.factorial : ℝ)) := by
    have e3 : Real.exp (2 * Real.log ((v3ACut n p).choose h : ℝ))
        = ((v3ACut n p).choose h : ℝ) * (v3ACut n p).choose h := by
      rw [two_mul, Real.exp_add, Real.exp_log hC]
    unfold cellE
    rw [show 2 * v3L n + 2 * Real.log ((v3ACut n p).choose h : ℝ) + Real.log (h.factorial : ℝ)
      + q' * (h.choose 2 : ℕ) - h * v3L n + h * v3L n - 2 * v3L n = q' * (h.choose 2 : ℕ)
      + (2 * Real.log ((v3ACut n p).choose h : ℝ) + Real.log (h.factorial : ℝ)) by ring,
      Real.exp_add, Real.exp_add, e3, Real.exp_log hf]
  rw [e]
  unfold yw
  rw [mul_assoc]
  refine mul_le_mul (cw_le hq0 _ h) ?_ (mul_nonneg (fc_nonneg _ _ _ _) (nc_nonneg _ _ _ _)) (Real.exp_pos _).le
  simp only [fc, nc, hdf]
  have c1 : ((t₁ x.1).choose h : ℝ) ≤ ((v3ACut n p).choose h : ℝ) := by
    exact_mod_cast Nat.choose_le_choose h ((D.t₁ x.1).trans hcapa)
  have c2 : ((t₂ x.2).choose h : ℝ) ≤ ((v3ACut n p).choose h : ℝ) := by
    exact_mod_cast Nat.choose_le_choose h ((D.t₂ x.2).trans hcapa)
  calc _ = ((t₁ x.1).choose h : ℝ) * ((t₂ x.2).choose h : ℝ) * (h.factorial : ℝ) := by field_simp
    _ ≤ _ := by gcongr

/-- **Short lists**, case (iii). -/
theorem list_short (S : SZ n k p) (D : PD n k p q' w v₁ v₂ t₁ t₂ b₁ b₂) {s B : ℝ}
    (hs : 4 / 5 * v3S0 n p ≤ 85 / 100 * s) :
    ∑ g ∈ (pairsLists l₂ s B t₁).filter (fun g => ((∑ x, g x : ℕ) : ℝ) ≤ w / (8 * v3H p)),
      Lw p q' s w t₁ t₂ b₁ b₂ g ≤ Real.exp 1 := by
  have hq0 : 0 ≤ q' := S.q_pos.le.trans D.hq.1
  have hn := S.n_pos
  have hL := S.hL
  have hL0 := S.L_pos
  have hH := S.hH
  have hH0 := S.H_pos
  have hsb := S.s0_big
  have hs2 : 3 < s := by linarith
  obtain ⟨hw1, hw2⟩ := S.inv_w D.wlo
  have hw : (0 : ℝ) < w := by linarith
  have hcapa : cap n p ≤ v3ACut n p := Nat.sub_le _ _
  set ρ : ℝ := (w : ℝ)⁻¹ * Real.exp (26 / 100 / v3H p) with hρ
  have hρ0 : 0 < ρ := by positivity
  set Y : Fin l₁ × Fin l₂ → ℕ → ℝ := fun x j => if j = 0 then 1 else
    if 85 / 100 * s ≤ (j : ℝ) then yw s q' t₁ t₂ b₁ b₂ (Sum.inl x : Cell l₁ l₂ μ₁ μ₂) j * ρ ^ j else 0 with hY
  have hY0 : ∀ x j, 0 ≤ Y x j := fun x j => by
    simp only [hY]; split_ifs
    · exact zero_le_one
    · exact mul_nonneg (yw_nonneg hq0 _ _ _ _ _ _) (by positivity)
    · exact le_rfl
  have hterm : ∀ g ∈ (pairsLists l₂ s B t₁).filter (fun g => ((∑ x, g x : ℕ) : ℝ) ≤ w / (8 * v3H p)),
      Lw p q' s w t₁ t₂ b₁ b₂ g ≤ ∏ x, Y x (g x) := by
    intro g hg
    obtain ⟨hg1, hg2⟩ := Finset.mem_filter.mp hg
    obtain ⟨-, hg3, -, -⟩ := Finset.mem_filter.mp hg1
    set G := ∑ x, g x with hG
    have hG8 : (G : ℝ) * (8 * v3H p) ≤ w := by rwa [le_div_iff₀ (by positivity)] at hg2
    have h2G : 2 * G ≤ w := by
      have h0 : (0 : ℝ) ≤ G := Nat.cast_nonneg _
      have : (2 : ℝ) * G ≤ w := by nlinarith
      exact_mod_cast this
    have hdf := descFactorial_ge_pow_mul_exp_neg_sq h2G
    have hexp : Real.exp (-(1 / 4 / v3H p) * G) ≤ Real.exp (-2 * (G : ℝ) ^ 2 / w) := by
      refine Real.exp_le_exp.mpr ?_
      have e : -2 * (G : ℝ) ^ 2 / w = -(2 * (G : ℝ) ^ 2 / w) := by ring
      rw [e, neg_mul, neg_le_neg_iff, div_le_iff₀ hw]
      calc 2 * (G : ℝ) ^ 2 = (1 / 4 / v3H p * G) * (G * (8 * v3H p)) := by field_simp; ring
        _ ≤ _ := by gcongr
    have hden : (w : ℝ) ^ G * Real.exp (-(1 / 4 / v3H p) * G) ≤ (w.descFactorial G : ℝ) :=
      (mul_le_mul_of_nonneg_left hexp (by positivity)).trans hdf
    unfold Lw
    have hnum : 0 ≤ ∏ x, yw s q' t₁ t₂ b₁ b₂ (Sum.inl x : Cell l₁ l₂ μ₁ μ₂) (g x) * Real.exp (th p) ^ g x :=
      Finset.prod_nonneg fun x _ => mul_nonneg (yw_nonneg hq0 _ _ _ _ _ _) (by positivity)
    refine (div_le_div_of_nonneg_left hnum (by positivity) hden).trans (le_of_eq ?_)
    have e1 : ((w : ℝ) ^ G * Real.exp (-(1 / 4 / v3H p) * G))⁻¹
        = ∏ x, ((w : ℝ)⁻¹ * Real.exp (1 / 4 / v3H p)) ^ g x := by
      rw [Finset.prod_pow_eq_pow_sum, mul_pow, ← Real.exp_natCast_mul, mul_inv, ← Real.exp_neg, inv_pow]
      congr 2; ring
    rw [div_eq_mul_inv, e1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [hY]
    split_ifs with h1 h2
    · rw [h1, yw_zero (by linarith)]; simp
    · have e2 : Real.exp (th p) * Real.exp (1 / 4 / v3H p) = Real.exp (26 / 100 / v3H p) := by
        rw [← Real.exp_add]; congr 1; unfold th; field_simp; norm_num
      rw [hρ, ← e2]; ring
    · exact absurd (hg3 x h1) h2
  refine (Finset.sum_le_sum hterm).trans ?_
  have hsub : (pairsLists l₂ s B t₁).filter (fun g => ((∑ x, g x : ℕ) : ℝ) ≤ w / (8 * v3H p))
      ⊆ Fintype.piFinset fun _ : Fin l₁ × Fin l₂ => Finset.range (n + 1) := fun g hg => by
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1
    rw [Fintype.mem_piFinset] at h1 ⊢
    intro x
    have h2 := Finset.mem_range.mp (h1 x)
    have h3 := D.t₁ x.1
    have h4 := S.aCut_loc.2.2.2
    exact Finset.mem_range.mpr (by omega)
  refine (prof_prod_le hsub hY0 (fun x => by simp [hY]) (fun x => by
    simp only [hY]; rw [ite_eq_right one_ne_zero, ite_eq_right]; push_cast; linarith)).trans
    (Real.exp_le_exp.mpr ?_)
  rw [Finset.sum_comm]
  have hj : ∀ j ∈ Finset.Icc 2 n, ∑ x, Y x j ≤ if j ≤ cap n p then 1 / (v3ACut n p : ℝ) else 0 := by
    intro j hj
    have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    have hap : (0 : ℝ) < v3ACut n p := by have := S.a_nat; positivity
    by_cases h85 : 85 / 100 * s ≤ (j : ℝ)
    · have e : ∀ x, Y x j = yw s q' t₁ t₂ b₁ b₂ (Sum.inl x : Cell l₁ l₂ μ₁ μ₂) j * ρ ^ j := fun x => by
        simp only [hY]; rw [ite_eq_right hj0, ite_eq_left h85]
      rw [Finset.sum_congr rfl fun x _ => e x]
      split_ifs with hjc
      · have hja := hjc.trans hcapa
        rw [← Finset.sum_mul]
        have c1 := S.cells_le D s hja
        rw [Fintype.sum_sum_type] at c1
        have c2 : 0 ≤ ∑ x : (Fin l₁ × μ₂) ⊕ (μ₁ × Fin l₂), yw s q' t₁ t₂ b₁ b₂ (Sum.inr x : Cell l₁ l₂ μ₁ μ₂) j :=
          Finset.sum_nonneg fun x _ => yw_nonneg hq0 _ _ _ _ _ _
        have c3 := S.cell_big D.hq hjc (hs.trans h85)
        have c4 : ρ ^ j * (n : ℝ) ^ j ≤ Real.exp (54 / 100 * v3L n) := by
          have h5 := S.rate_pow (ρ := (w : ℝ)⁻¹) (by positivity) hw2 hja
          have h6 := S.exp_hH (c := 26 / 100) (by norm_num) hja
          calc _ = ((w : ℝ)⁻¹ * n) ^ j * Real.exp (26 / 100 / v3H p) ^ j := by rw [hρ, mul_pow, mul_pow]; ring
            _ ≤ Real.exp (1 / 100 * v3L n) * Real.exp (26 / 100 * (2 * v3L n + 3)) := by gcongr
            _ = Real.exp (1 / 100 * v3L n + 26 / 100 * (2 * v3L n + 3)) := (Real.exp_add _ _).symm
            _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
        calc _ ≤ (3 * (Real.exp (cellE n p q' j) * (n : ℝ) ^ j)) * ρ ^ j := by gcongr; linarith
          _ = 3 * (Real.exp (cellE n p q' j) * (ρ ^ j * (n : ℝ) ^ j)) := by ring
          _ ≤ 3 * (Real.exp (-(94 / 100) * v3L n) * Real.exp (54 / 100 * v3L n)) := by gcongr
          _ = 3 * Real.exp (-(4 / 10) * v3L n) := by rw [← Real.exp_add]; congr 2; ring
          _ ≤ Real.exp (-(v3L n / 10 ^ 20)) := by
              have h7 := S.const_le (c := 3) (x := 1 / 10) (by norm_num) (by norm_num)
              calc _ ≤ Real.exp (1 / 10 * v3L n) * Real.exp (-(4 / 10) * v3L n) := by gcongr
                _ = Real.exp (1 / 10 * v3L n + -(4 / 10) * v3L n) := (Real.exp_add _ _).symm
                _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 1 / (v3ACut n p : ℝ) := by
              rw [Real.exp_neg, one_div]
              have := S.apow (i := 1) (by norm_num)
              rw [pow_one] at this
              exact inv_anti₀ hap this
      · refine le_of_eq (Finset.sum_eq_zero fun x _ => ?_)
        unfold yw; rw [fc_big D.t₁ D.t₂ _ (not_le.mp hjc)]; ring
    · have e : ∀ x, Y x j = 0 := fun x => by simp only [hY]; rw [ite_eq_right hj0, ite_eq_right h85]
      rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_const_zero]
      split_ifs <;> positivity
  refine (Finset.sum_le_sum hj).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (((Finset.Icc 2 n).filter fun j => j ≤ cap n p).card : ℝ) ≤ v3ACut n p := by
    have : ((Finset.Icc 2 n).filter fun j => j ≤ cap n p).card ≤ (Finset.Icc 1 (cap n p)).card :=
      Finset.card_le_card fun j hj => by
        obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h2).1; omega, h3⟩
    rw [Nat.card_Icc] at this
    exact_mod_cast this.trans (by omega)
  have hap : (0 : ℝ) < v3ACut n p := by have := S.a_nat; positivity
  rw [mul_one_div, div_le_one hap]; exact hc

end SZ

end ChiGnpE2E.Corr
