module

public import ChiGnpE2E.V3CorrLongSum
import Mathlib.Tactic

/-!
# Large Specifications (`V3CorrLarge`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Lemma 15.3 of Paper 13 v4. `large_spec` bounds the sum over *all* specifications in which every marked vertex
carries an additional factor `e^{1/(100 H)}`. The bound `exp(n^{0.001})` then shows that the specifications of
total mass above `n^{0.1}` are negligible.

A profile is split into its list of large ordinary cells and the rest (`split_term`). The rest is a product
over cells; the lists are bounded by `list_sum`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

variable {n k l₁ l₂ : ℕ} {p q' : ℝ} {μ₁ μ₂ : Type}

/-- Entry of a large ordinary cell. -/
def bigC (s : ℝ) (x : Cell l₁ l₂ μ₁ μ₂) (j : ℕ) : Prop := x.isLeft ∧ (85 / 100 : ℝ) * s ≤ (j : ℝ)

/-- The entries of a profile outside large ordinary cells. -/
noncomputable def shp (s : ℝ) (h : Cell l₁ l₂ μ₁ μ₂ → ℕ) (x : Cell l₁ l₂ μ₁ μ₂) : ℕ :=
  if bigC s x (h x) then 0 else h x

/-- The list of large ordinary cells. -/
noncomputable def gxp (s : ℝ) (h : Cell l₁ l₂ μ₁ μ₂ → ℕ) (x : Fin l₁ × Fin l₂) : ℕ :=
  if (85 / 100 : ℝ) * s ≤ (h (Sum.inl x) : ℝ) then h (Sum.inl x) else 0

theorem shp_add (s : ℝ) (h : Cell l₁ l₂ μ₁ μ₂ → ℕ) (x : Fin l₁ × Fin l₂) :
    h (Sum.inl x) = gxp s h x + shp s h (Sum.inl x) := by
  unfold gxp shp bigC
  by_cases h1 : (85 / 100 : ℝ) * s ≤ (h (Sum.inl x) : ℝ) <;> simp [h1]

theorem shp_inr (s : ℝ) (h : Cell l₁ l₂ μ₁ μ₂ → ℕ) (x : (Fin l₁ × μ₂) ⊕ (μ₁ × Fin l₂)) :
    shp s h (Sum.inr x) = h (Sum.inr x) := by
  unfold shp bigC; simp

variable [Fintype μ₁] [Fintype μ₂]

/-- Weight of a cell outside the list. -/
noncomputable def uw (n : ℕ) (p q' s : ℝ) (w : ℕ) (t₁ : Fin l₁ → ℕ) (t₂ : Fin l₂ → ℕ) (b₁ : μ₂ → ℕ)
    (b₂ : μ₁ → ℕ) (x : Cell l₁ l₂ μ₁ μ₂) (j : ℕ) : ℝ :=
  if bigC s x j then 0 else yw s q' t₁ t₂ b₁ b₂ x j
    * (Real.exp (th p) * rh (28 / (n : ℝ)) ((w : ℝ)⁻¹) ((w : ℝ)⁻¹) x) ^ j

namespace SZ

variable {w v₁ v₂ : ℕ} {t₁ : Fin l₁ → ℕ} {t₂ : Fin l₂ → ℕ} {b₁ : μ₂ → ℕ} {b₂ : μ₁ → ℕ}

/-- The falling factorials of a profile whose large cells cover at most `0.9 n` vertices. -/
theorem dn_le (S : SZ n k p) (hw1 : (9996 / 10000 : ℝ) * n ≤ w) (h1 : w ≤ v₁) (h2 : w ≤ v₂) {s B : ℝ}
    (hB : B ≤ 9 / 10 * n) {h : Cell l₁ l₂ μ₁ μ₂ → ℕ} (hh : h ∈ profs w (v₁ - w) (v₂ - w) n s B t₁) :
    dn w v₁ v₂ h ≤ (∏ x, rh (28 / (n : ℝ)) ((w : ℝ)⁻¹) ((w : ℝ)⁻¹) x ^ shp s h x)
      / (w.descFactorial (∑ x, gxp s h x) : ℝ) := by
  have hn := S.n_pos
  have hw : (0 : ℝ) < w := by linarith
  have P := (Finset.mem_filter.mp hh).2
  set G := ∑ x, gxp s h x with hG
  set t := ∑ x : Fin l₁ × Fin l₂, shp s h (Sum.inl x) with ht
  have hoS : oS h = G + t := by
    unfold oS; rw [hG, ht, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => shp_add s h x
  have hGm : (G : ℝ) ≤ 9 / 10 * n := by
    have : G = lmass s h := rfl
    rw [this]; exact P.mass.trans hB
  have hGw : G ≤ w := le_trans (Nat.le_add_right _ _) (hoS ▸ P.o)
  have m1 := P.m₁
  have m2 := P.m₂
  have e1 : ∏ x, rh (28 / (n : ℝ)) ((w : ℝ)⁻¹) ((w : ℝ)⁻¹) x ^ shp s h x
      = (28 / (n : ℝ)) ^ t * (((w : ℝ)⁻¹) ^ mS₁ h * ((w : ℝ)⁻¹) ^ mS₂ h) := by
    rw [rh_prod]
    have a1 : mS₁ (shp s h) = mS₁ h := Finset.sum_congr rfl fun x _ => shp_inr s h _
    have a2 : mS₂ (shp s h) = mS₂ h := Finset.sum_congr rfl fun x _ => shp_inr s h _
    rw [a1, a2]; rfl
  rw [e1]
  unfold dn
  -- the first row
  have r1 : (w : ℝ) ^ mS₁ h * (w.descFactorial (oS h) : ℝ) ≤ (v₁.descFactorial (oS h + mS₁ h) : ℝ) := by
    have c1 := Nat.descFactorial_mul_descFactorial (n := v₁) (k := mS₁ h) (m := oS h + mS₁ h) (Nat.le_add_left _ _)
    rw [Nat.add_sub_cancel] at c1
    have c2 : (w : ℝ) ^ mS₁ h ≤ (v₁.descFactorial (mS₁ h) : ℝ) := pairs_pow_le_descFactorial (by omega)
    have c3 : w.descFactorial (oS h) ≤ (v₁ - mS₁ h).descFactorial (oS h) :=
      Nat.descFactorial_le _ (by omega)
    rw [← c1]; push_cast
    rw [mul_comm]
    exact mul_le_mul (by exact_mod_cast c3) c2 (by positivity) (Nat.cast_nonneg _)
  -- the second row
  have r2 : (w : ℝ) ^ mS₂ h * ((w.descFactorial G : ℝ) * ((n : ℝ) / 28) ^ t) ≤ (v₂.descFactorial (oS h + mS₂ h) : ℝ) := by
    have c1 := Nat.descFactorial_mul_descFactorial (n := v₂) (k := mS₂ h) (m := oS h + mS₂ h) (Nat.le_add_left _ _)
    rw [Nat.add_sub_cancel] at c1
    have c2 : (w : ℝ) ^ mS₂ h ≤ (v₂.descFactorial (mS₂ h) : ℝ) := pairs_pow_le_descFactorial (by omega)
    have c3 : w.descFactorial (oS h) ≤ (v₂ - mS₂ h).descFactorial (oS h) :=
      Nat.descFactorial_le _ (by omega)
    have c4 := Nat.descFactorial_mul_descFactorial (n := w) (k := G) (m := G + t) (Nat.le_add_right _ _)
    rw [Nat.add_sub_cancel_left] at c4
    have c5 : ((n : ℝ) / 28) ^ t ≤ ((w - G).descFactorial t : ℝ) := by
      have htw : t ≤ w - G := by have := P.o; omega
      refine le_trans ?_ (descFactorial_ge_div_exp_pow (w - G) t htw)
      refine pow_le_pow_left₀ (by positivity) ?_ t
      rw [le_div_iff₀ (Real.exp_pos _), Nat.cast_sub hGw]
      have := Real.exp_one_lt_d9
      have : (n : ℝ) / 28 * Real.exp 1 ≤ n / 28 * 2.7182818286 := by gcongr
      linarith
    have c6 : (w.descFactorial G : ℝ) * ((n : ℝ) / 28) ^ t ≤ (w.descFactorial (oS h) : ℝ) := by
      rw [hoS, ← c4]; push_cast
      rw [mul_comm]
      gcongr
    rw [← c1]; push_cast
    rw [mul_comm]
    exact mul_le_mul (c6.trans (by exact_mod_cast c3)) c2 (by positivity) (Nat.cast_nonneg _)
  have hwo : (0 : ℝ) < (w.descFactorial (oS h) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h0 => by
      rw [Nat.descFactorial_eq_zero_iff_lt] at h0; exact absurd P.o (not_le.mpr h0)
  have hwG : (0 : ℝ) < (w.descFactorial G : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h0 => by
      rw [Nat.descFactorial_eq_zero_iff_lt] at h0; exact absurd hGw (not_le.mpr h0)
  have p1 : 0 < (w : ℝ) ^ mS₁ h * (w.descFactorial (oS h) : ℝ) := by positivity
  have p2 : 0 < (w : ℝ) ^ mS₂ h * ((w.descFactorial G : ℝ) * ((n : ℝ) / 28) ^ t) := by positivity
  calc _ ≤ (w.descFactorial (oS h) : ℝ) / (((w : ℝ) ^ mS₁ h * (w.descFactorial (oS h) : ℝ))
          * ((w : ℝ) ^ mS₂ h * ((w.descFactorial G : ℝ) * ((n : ℝ) / 28) ^ t))) := by gcongr
    _ = _ := by rw [div_pow, div_pow, inv_pow, inv_pow]; field_simp

/-- A profile splits into its list and the remaining cells. -/
theorem split_term (S : SZ n k p) (hw1 : (9996 / 10000 : ℝ) * n ≤ w) (h1 : w ≤ v₁) (h2 : w ≤ v₂) (hq0 : 0 ≤ q')
    {s B : ℝ} (hs : 0 < s) (hB : B ≤ 9 / 10 * n) {h : Cell l₁ l₂ μ₁ μ₂ → ℕ}
    (hh : h ∈ profs w (v₁ - w) (v₂ - w) n s B t₁) :
    (∏ x, yw s q' t₁ t₂ b₁ b₂ x (h x)) * Real.exp (th p) ^ (∑ x, h x) * dn w v₁ v₂ h
      ≤ (∏ x, uw n p q' s w t₁ t₂ b₁ b₂ x (shp s h x)) * Lw p q' s w t₁ t₂ b₁ b₂ (gxp s h) := by
  have hdn := S.dn_le (t₁ := t₁) hw1 h1 h2 hB hh
  have hY0 : 0 ≤ (∏ x, yw s q' t₁ t₂ b₁ b₂ x (h x)) * Real.exp (th p) ^ (∑ x, h x) :=
    mul_nonneg (Finset.prod_nonneg fun x _ => yw_nonneg hq0 _ _ _ _ _ _) (by positivity)
  refine (mul_le_mul_of_nonneg_left hdn hY0).trans (le_of_eq ?_)
  have key : (∏ x, yw s q' t₁ t₂ b₁ b₂ x (h x)) * Real.exp (th p) ^ (∑ x, h x)
      = (∏ x, yw s q' t₁ t₂ b₁ b₂ x (shp s h x) * Real.exp (th p) ^ shp s h x)
        * ∏ x, yw s q' t₁ t₂ b₁ b₂ (Sum.inl x : Cell l₁ l₂ μ₁ μ₂) (gxp s h x) * Real.exp (th p) ^ gxp s h x := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Fintype.prod_sum_type,
      Fintype.prod_sum_type (fun x => yw s q' t₁ t₂ b₁ b₂ x (shp s h x) * Real.exp (th p) ^ shp s h x)]
    simp_rw [shp_inr]
    rw [mul_right_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases h3 : (85 / 100 : ℝ) * s ≤ (h (Sum.inl x) : ℝ)
    · have e1 : gxp s h x = h (Sum.inl x) := ite_eq_left h3
      have e2 : shp s h (Sum.inl x) = 0 := ite_eq_left ⟨rfl, h3⟩
      rw [e1, e2, yw_zero hs]; simp
    · have e1 : gxp s h x = 0 := ite_eq_right h3
      have e2 : shp s h (Sum.inl x) = h (Sum.inl x) := ite_eq_right fun h4 => h3 h4.2
      rw [e1, e2, yw_zero hs]; simp
  have hu : ∀ x, uw n p q' s w t₁ t₂ b₁ b₂ x (shp s h x)
      = yw s q' t₁ t₂ b₁ b₂ x (shp s h x) * Real.exp (th p) ^ shp s h x
        * rh (28 / (n : ℝ)) ((w : ℝ)⁻¹) ((w : ℝ)⁻¹) x ^ shp s h x := fun x => by
    have hnb : ¬ bigC s x (shp s h x) := by
      intro h3
      unfold shp at h3
      split_ifs at h3 with h4
      · have := h3.2; push_cast at this; linarith
      · exact h4 h3
    unfold uw; rw [ite_eq_right hnb, mul_pow]; ring
  rw [key, Finset.prod_congr rfl fun x _ => hu x, Finset.prod_mul_distrib (f := fun x =>
    yw s q' t₁ t₂ b₁ b₂ x (shp s h x) * Real.exp (th p) ^ shp s h x)]
  unfold Lw
  ring

end SZ

end ChiGnpE2E.Corr
