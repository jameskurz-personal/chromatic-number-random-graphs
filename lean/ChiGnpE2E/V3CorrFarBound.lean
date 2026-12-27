module

public import ChiGnpE2E.V3CorrFarPair
import Mathlib.Tactic

/-!
# Far Pairs: Conclusion (`V3CorrFarBound`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

`far_pair` combines the expansion, the cancellation of the exponent, and the comparison of the artificial
with the true reciprocal: over a passing graph `E` the average over far pairs of the edge factor times
`(R + B)^{-2}` is at most `1 + n^{-0.05}` times its average under independent bits.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-- The arithmetic of the far bound. -/
theorem far_combine {X c x I a b d η Q K₀ J Qt : ℝ}
    (h1 : X ≤ Real.exp c * ((1 + x) ^ 3 * Real.exp I * J + Real.exp b * K₀)) (h2 : J ≤ Real.exp a * (Real.exp η * Q))
    (h3 : c + a + I ≤ η) (h4 : K₀ ≤ Real.exp d * Q) (h5 : Q ≤ (1 + x) * Qt) (h7 : Real.exp (c + b + d) ≤ x)
    (h8 : Real.exp (2 * η) ≤ 1 + x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hQ : 0 ≤ Q) (hQt : 0 ≤ Qt) :
    X ≤ (1 + 33 * x) * Qt := by
  have p1 : Real.exp c * ((1 + x) ^ 3 * Real.exp I * J) ≤ (1 + x) ^ 3 * (1 + x) * Q := by
    have e1 : Real.exp c * ((1 + x) ^ 3 * Real.exp I * (Real.exp a * (Real.exp η * Q)))
        = (1 + x) ^ 3 * Real.exp (c + a + I + η) * Q := by
      rw [Real.exp_add (c + a + I) η, Real.exp_add (c + a) I, Real.exp_add c a]; ring
    calc _ ≤ Real.exp c * ((1 + x) ^ 3 * Real.exp I * (Real.exp a * (Real.exp η * Q))) := by gcongr
      _ = (1 + x) ^ 3 * Real.exp (c + a + I + η) * Q := e1
      _ ≤ (1 + x) ^ 3 * (1 + x) * Q := by
          have : Real.exp (c + a + I + η) ≤ 1 + x := (Real.exp_le_exp.mpr (by linarith)).trans h8
          gcongr
  have p2 : Real.exp c * (Real.exp b * K₀) ≤ x * Q := by
    have e1 : Real.exp c * (Real.exp b * (Real.exp d * Q)) = Real.exp (c + b + d) * Q := by
      rw [Real.exp_add (c + b) d, Real.exp_add c b]; ring
    calc _ ≤ Real.exp c * (Real.exp b * (Real.exp d * Q)) := by gcongr
      _ = Real.exp (c + b + d) * Q := e1
      _ ≤ _ := by gcongr
  have x2 : x ^ 2 ≤ x := by nlinarith
  have x3 : x ^ 3 ≤ x := by nlinarith
  have x4 : x ^ 4 ≤ x := by nlinarith
  have e3 : (1 + x) ^ 3 * (1 + x) + x ≤ 1 + 16 * x := by nlinarith
  calc X ≤ (1 + x) ^ 3 * (1 + x) * Q + x * Q := by rw [mul_add] at h1; linarith
    _ = ((1 + x) ^ 3 * (1 + x) + x) * Q := by ring
    _ ≤ (1 + 16 * x) * ((1 + x) * Qt) := mul_le_mul e3 h5 hQ (by linarith)
    _ = ((1 + 16 * x) * (1 + x)) * Qt := by ring
    _ ≤ _ := by gcongr; nlinarith

namespace SZ

variable {n k : ℕ} {p : ℝ} {M₁ M₂ : Finset (Finset (Fin n))} {f₁ : Fin (k - M₁.card) → Finset (Fin n)}
  {f₂ : Fin (k - M₂.card) → Finset (Fin n)}

/-- The large specifications are beaten by the additional weight. -/
theorem large_num (S : SZ n k p) :
    Real.exp (1 / 100 * v3L n) + (-(th p * Real.exp (1 / 10 * v3L n)) + Real.exp (1 / 1000 * v3L n))
      + Real.exp (2 / 100 * v3L n) ≤ -(2 / 10) * v3L n := by
  have hL := S.L_pos
  have hH0 := S.H_pos
  have h1 : 100 * v3H p ≤ Real.exp (1 / 100 * v3L n) := by
    have h2 := S.Lpow (i := 1) (by norm_num)
    rw [pow_one] at h2
    have h3 := S.HL
    calc 100 * v3H p ≤ v3L n := by linarith
      _ ≤ _ := h2.trans (Real.exp_le_exp.mpr (by linarith))
  have h4 : Real.exp (9 / 100 * v3L n) ≤ th p * Real.exp (1 / 10 * v3L n) := by
    unfold th
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc _ ≤ Real.exp (9 / 100 * v3L n) * Real.exp (1 / 100 * v3L n) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  set y := Real.exp (2 / 100 * v3L n) with hy
  have h5 : Real.exp (1 / 100 * v3L n) ≤ y := Real.exp_le_exp.mpr (by linarith)
  have h6 : Real.exp (1 / 1000 * v3L n) ≤ y := Real.exp_le_exp.mpr (by linarith)
  have h7 : 10 * y ≤ Real.exp (9 / 100 * v3L n) := by
    calc 10 * y ≤ Real.exp (7 / 100 * v3L n) * y := by
          gcongr; exact S.const_le (by norm_num) (by norm_num)
      _ = _ := by rw [hy, ← Real.exp_add]; congr 1; ring
  have h8 : v3L n ≤ y := by
    have h2 := S.Lpow (i := 1) (by norm_num)
    rw [pow_one] at h2
    exact h2.trans (Real.exp_le_exp.mpr (by linarith))
  linarith

theorem c0_le (S : SZ n k p) (H₁ : ColF n k p M₁ f₁) (H₂ : ColF n k p M₂ f₂) :
    c0 p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) M₁ M₂ ≤ Real.exp (1 / 100 * v3L n) := by
  have hL := S.L_pos
  have hn := S.n_pos
  obtain ⟨z0, z1, -⟩ := S.zq_facts
  obtain ⟨ρ0, ρ1, ρ2⟩ := S.rr_facts
  obtain ⟨a0, -, a2⟩ := S.mg_le H₁
  obtain ⟨b0, -, b2⟩ := S.mg_le H₂
  obtain ⟨g1, -, g2⟩ := gq_facts a0 (by linarith)
  obtain ⟨g3, -, g4⟩ := gq_facts b0 (by linarith)
  set x := gq (mg (Vm M₁) f₁)
  set y := gq (mg (Vm M₂) f₂)
  have hx0 : 0 ≤ x := a0.trans g1
  have hy0 : 0 ≤ y := b0.trans g3
  have hx1 : x ≤ rr n := by linarith
  have hy1 : y ≤ rr n := by linarith
  have hT : ((TT2 M₁ M₂).card : ℝ) ≤ n ^ 2 := by
    have h1 : (TT2 M₁ M₂).card ≤ n ^ 2 := by
      rw [card_indepEdges]
      refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ 2)
      exact (Finset.card_le_card Finset.inter_subset_left).trans H₁.vhi
    exact_mod_cast h1
  have h1 : 0 ≤ zq p * x * beta M₁ M₂ := by positivity
  have h2 : 0 ≤ zq p * y * beta M₂ M₁ := by positivity
  have hnρ : rr n * n ≤ Real.exp (1 / 1000 * v3L n) := by
    calc rr n * n ≤ Real.exp (-(999 / 1000) * v3L n) * Real.exp (v3L n) := by rw [S.exp_L]; gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  unfold c0
  calc _ ≤ zq p * x * y * (TT2 M₁ M₂).card := by linarith
    _ ≤ 1 * rr n * rr n * n ^ 2 := by gcongr; linarith
    _ = (rr n * n) * (rr n * n) := by ring
    _ ≤ Real.exp (1 / 1000 * v3L n) * Real.exp (1 / 1000 * v3L n) := by gcongr
    _ = Real.exp (1 / 1000 * v3L n + 1 / 1000 * v3L n) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- **Far pairs**, (174). -/
theorem far_pair (S : SZ n k p) {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (hP : Pass n k p E)
    (hM₁ : M₁ ∈ Mt n p) (hM₂ : M₂ ∈ Mt n p) (H₁ : ColF n k p M₁ f₁) (H₂ : ColF n k p M₂ f₂) {B : ℝ} (hB : 0 < B) :
    pavg ∅ (fun π₁ : Equiv.Perm (Nm (Vm M₁)) => pavg ∅ (fun π₂ : Equiv.Perm (Nm (Vm M₂)) =>
        if nr k M₁ M₂ (Cl f₁ π₁) (Cl f₂ π₂) then 0 else
          EX p (mg (Vm M₁) f₁) (mg (Vm M₂) f₂) M₁ M₂ (coloringEdges (Cl f₁ π₁)) (coloringEdges (Cl f₂ π₂))
            * Ka n k p E B 2 (coloringEdges (Cl f₁ π₁) ∪ coloringEdges (Cl f₂ π₂))))
      ≤ (1 + Real.exp (-(5 / 100) * v3L n))
        * prodExp (edgePairs n) (ur (rate (Vm M₁) (mg (Vm M₁) f₁)) (rate (Vm M₂) (mg (Vm M₂) f₂)))
            (fun D => Kt n k p B 2 (E \ D)) := by
  have hL := S.L_pos
  have K := S.Ka_mixed E hB one_le_two le_rfl
  obtain ⟨a0, -, a2⟩ := S.mg_le H₁
  obtain ⟨b0, -, b2⟩ := S.mg_le H₂
  obtain ⟨t10, t11, t12⟩ := S.tilt_facts b0 b2
  obtain ⟨t20, t21, t22⟩ := S.tilt_facts a0 a2
  have h1 := S.far_expand hE hP hM₁ hM₂ H₁ H₂ hB rfl rfl rfl rfl
  have h2 := S.Jb_le hE hP H₁ H₂ hB t10 t11 t12 t20 t21 t22
  have h3 := S.expo_le hM₁ hM₂ H₁ H₂ rfl rfl
  have hu0 : ∀ e, 0 ≤ ur (rate (Vm M₁) (mg (Vm M₁) f₁)) (rate (Vm M₂) (mg (Vm M₂) f₂)) e := fun e =>
    (S.ur_le H₁ H₂ e).1
  have hu1 : ∀ e, ur (rate (Vm M₁) (mg (Vm M₁) f₁)) (rate (Vm M₂) (mg (Vm M₂) f₂)) e ≤ rr n := fun e =>
    (S.ur_le H₁ H₂ e).2
  have h4 := S.bits_low hE hP hu0 hu1 hB one_le_two le_rfl
  have h5 := S.bits_true hE hP hu0 hu1 hB one_le_two le_rfl
  have h6 := S.c0_le H₁ H₂
  have h7 := S.large_num
  have h01 : Prob01 (edgePairs n) (ur (rate (Vm M₁) (mg (Vm M₁) f₁)) (rate (Vm M₂) (mg (Vm M₂) f₂))) :=
    fun e _ => ⟨hu0 e, (hu1 e).trans S.rr_facts.2.1⟩
  have hQ0 := pe_nonneg h01 (f := Ka n k p E B 2) fun D _ => (K.pos D).le
  have hQt := pe_nonneg h01 (f := fun D => Kt n k p B 2 (E \ D)) fun D _ => (S.Kt_pos hB 2 _).le
  set η := Real.exp (-(8 / 10) * v3L n) with hη
  set x := Real.exp (-(2 / 10) * v3L n) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hη0 : 0 < η := Real.exp_pos _
  have h8 : Real.exp (2 * η) ≤ 1 + x := by
    have e1 : 4 * η ≤ x := by
      calc 4 * η ≤ Real.exp (6 / 10 * v3L n) * η := by
            gcongr; exact S.const_le (by norm_num) (by norm_num)
        _ = _ := by rw [hη, hx, ← Real.exp_add]; congr 1; ring
    have e2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := 2 * η) (by rw [abs_of_pos (by linarith)]; linarith))).2
    nlinarith
  have h9 : Real.exp (-(1 / 2) * v3L n) ≤ x := Real.exp_le_exp.mpr (by linarith)
  have h10 : 33 * x ≤ Real.exp (-(5 / 100) * v3L n) := by
    calc 33 * x ≤ Real.exp (15 / 100 * v3L n) * x := by
          gcongr; exact S.const_le (by norm_num) (by norm_num)
      _ = _ := by rw [hx, ← Real.exp_add]; congr 1; ring
  have key := far_combine h1 h2 h3 h4 (h5.trans (mul_le_mul_of_nonneg_right (by linarith) hQt))
    (Real.exp_le_exp.mpr (by linarith)) h8 hx0.le hx1 hQ0 hQt
  exact key.trans (mul_le_mul_of_nonneg_right (by linarith) hQt)

end SZ

end ChiGnpE2E.Corr
