module

public import ChiGnpE2E.V3CorrInterior
import Mathlib.Tactic

/-!
# Linearisation with General Coefficients (`V3CorrCoef`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

For bounded `H` the coefficients `ρ_u` in the linear statistic have to be replaced by `ρ̂_u` (Proposition
16.5 of Paper 13 v4). This module repeats the linearisation of `V3CorrLin` and the normal limit of
`V3CorrClt` for any coefficients `r` with `ρ_u / 2 ≤ r_u ≤ 2 ρ_u`:
* `SZ.lin_varC`: Efron-Stein bound for `log R - ∑_W log(1 + r_{|W|})`;
* `CSeq.clt_of_linC`: if the linearisation error is `o(A_r²)`, then `(𝔉_k - E 𝔉_k) / A_r → N(0, 1)`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-- Coefficients comparable with `ρ_u`. -/
def Coef (n k : ℕ) (p : ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ u ∈ SZ.sz n p, rho n k p u / 2 ≤ r u ∧ r u ≤ 2 * rho n k p u

namespace SZ

variable {n k : ℕ} {p : ℝ} {r : ℕ → ℝ}

/-- The relative increment, normalised by `r_u`. -/
noncomputable def yyC (n k : ℕ) (p : ℝ) (r : ℕ → ℝ) (Y : Finset (Finset (Fin n))) (W : Finset (Fin n)) : ℝ :=
  inc (m0 n p) (wt n k p) Y W / ZZ n k p Y / r W.card

/-- The number of labels, weighted by `log(1 + r_u)`. -/
noncomputable def LinC {n : ℕ} (r : ℕ → ℝ) (Y : Finset (Finset (Fin n))) : ℝ :=
  ∑ W ∈ Y, Real.log (1 + r W.card)

theorem coef_pos (S : SZ n k p) (C : Coef n k p r) {u : ℕ} (hu : u ∈ sz n p) : 0 < r u := by
  have := S.rho_pos hu; have := (C u hu).1; linarith

theorem yyC_nonneg (S : SZ n k p) (C : Coef n k p r) (Y : Finset (Finset (Fin n))) {W : Finset (Fin n)}
    (hW : W ∈ labels n (v3ACut n p)) : 0 ≤ yyC n k p r Y W :=
  div_nonneg (div_nonneg (inc_nonneg (fun M => (wt_pos n k p M).le) Y W) (ZZ_pos n k p Y).le)
    (S.coef_pos C (card_mem_sz hW)).le

/-- **Linearisation.** -/
theorem lin_varC (S : SZ n k p) (C : Coef n k p r) :
    prodVar (labels n (v3ACut n p)) (lr p) (fun Y => Real.log (ZZ n k p Y) - LinC r Y)
      ≤ ∑ W ∈ labels n (v3ACut n p), lr p W * Real.log (1 + r W.card) ^ 2
          * EI n p (fun Y => (yyC n k p r Y W - 1) ^ 2) := by
  have hr := S.prob01
  refine (pe_var_le hr _).trans (Finset.sum_le_sum fun W hW => ?_)
  obtain ⟨r0, r1⟩ := hr W hW
  have hρ := S.coef_pos C (card_mem_sz hW)
  set c := Real.log (1 + r W.card) with hc
  let g : Finset (Finset (Fin n)) → ℝ := fun Y => (Real.log (1 + r W.card * yyC n k p r Y W) - c) ^ 2
  have h1 : prodExp (labels n (v3ACut n p)) (lr p) (fun Y =>
        ((Real.log (ZZ n k p (insert W Y)) - LinC r (insert W Y))
          - (Real.log (ZZ n k p (Y.erase W)) - LinC r (Y.erase W))) ^ 2)
      = prodExp (labels n (v3ACut n p)) (lr p) (fun Y => g (Y.erase W)) := by
    refine pe_congr fun Y _ => ?_
    have hWe : W ∉ Y.erase W := Finset.notMem_erase W Y
    have e0 : insert W Y = insert W (Y.erase W) := by
      by_cases h : W ∈ Y
      · rw [Finset.insert_erase h, Finset.insert_eq_of_mem h]
      · rw [Finset.erase_eq_of_notMem h]
    have hZ := ZZ_pos n k p (Y.erase W)
    have hi := inc_nonneg (m := m0 n p) (fun M => (wt_pos n k p M).le) (Y.erase W) W
    have e1 : ZZ n k p (insert W (Y.erase W))
        = ZZ n k p (Y.erase W) * (1 + r W.card * yyC n k p r (Y.erase W) W) := by
      have h2 : ZZ n k p (insert W (Y.erase W))
          = ZZ n k p (Y.erase W) + inc (m0 n p) (wt n k p) (Y.erase W) W := flZ_insert _ hWe
      rw [h2]; unfold yyC; field_simp
    have h3 : 0 < 1 + r W.card * yyC n k p r (Y.erase W) W := by
      have := S.yyC_nonneg C (Y.erase W) hW; positivity
    have e2 : LinC r (insert W (Y.erase W)) = c + LinC r (Y.erase W) := Finset.sum_insert hWe
    rw [e0, e1, Real.log_mul hZ.ne' h3.ne', e2]
    simp only [g]; ring
  rw [h1]
  have h2 := pe_absent hW (lr p) g
  have h3 : (1 - lr p W) * prodExp (labels n (v3ACut n p)) (lr p) (fun Y => g (Y.erase W))
      ≤ prodExp (labels n (v3ACut n p)) (lr p) g := by
    rw [← h2]
    refine pe_mono hr fun Y _ => ?_
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have h4 : prodExp (labels n (v3ACut n p)) (lr p) g
      ≤ c ^ 2 * EI n p (fun Y => (yyC n k p r Y W - 1) ^ 2) := by
    unfold EI
    rw [← pe_mul]
    refine pe_mono hr fun Y _ => ?_
    have h5 := log_concave_bound hρ.le (S.yyC_nonneg C Y hW)
    have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [sq_abs, mul_pow, sq_abs] at h6
    simp only [g]; linarith
  calc _ = lr p W * ((1 - lr p W) * prodExp (labels n (v3ACut n p)) (lr p) (fun Y => g (Y.erase W))) := by ring
    _ ≤ lr p W * (c ^ 2 * EI n p (fun Y => (yyC n k p r Y W - 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left (h3.trans h4) r0
    _ = _ := by ring

/-! ### Part 1: The scale -/

/-- The layer variance with coefficients `r`. -/
noncomputable def layC (n : ℕ) (p : ℝ) (r : ℕ → ℝ) (u : ℕ) : ℝ := v3Mu n p u * Real.log (1 + r u) ^ 2

/-- The scale `A_r`. -/
noncomputable def AC (n : ℕ) (p : ℝ) (r : ℕ → ℝ) : ℝ :=
  Real.sqrt (∑ u ∈ {v3ACut n p, v3ACut n p - 1}, layC n p r u)

theorem layC_nonneg (S : SZ n k p) (u : ℕ) : 0 ≤ layC n p r u :=
  mul_nonneg (v3Mu_nonneg n u S.hp1.le) (sq_nonneg _)

theorem AC_sq (S : SZ n k p) : AC n p r ^ 2 = layC n p r (v3ACut n p) + layC n p r (v3ACut n p - 1) := by
  unfold AC
  rw [Real.sq_sqrt (Finset.sum_nonneg fun u _ => S.layC_nonneg u),
    Finset.sum_insert (by simp [S.sizes_ne.1]), Finset.sum_singleton]

/-- `log(1 + ρ) / 2 ≤ log(1 + r) ≤ 2 log(1 + ρ)`. -/
theorem logC (S : SZ n k p) (C : Coef n k p r) {u : ℕ} (hu : u ∈ sz n p) :
    Real.log (1 + rho n k p u) / 2 ≤ Real.log (1 + r u) ∧
      Real.log (1 + r u) ≤ 2 * Real.log (1 + rho n k p u) := by
  have h0 := S.rho_pos hu
  obtain ⟨h1, h2⟩ := C u hu
  have hr := S.coef_pos C hu
  constructor
  · have h3 : Real.log (1 + rho n k p u) ≤ 2 * Real.log (1 + r u) := by
      rw [show (2 : ℝ) * Real.log (1 + r u) = Real.log ((1 + r u) ^ 2) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by linarith) (by nlinarith)
    linarith
  · rw [show (2 : ℝ) * Real.log (1 + rho n k p u) = Real.log ((1 + rho n k p u) ^ 2) by
      rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by linarith) (by nlinarith)

theorem layC_bounds (S : SZ n k p) (C : Coef n k p r) {u : ℕ} (hu : u ∈ sz n p) :
    lay n k p u / 4 ≤ layC n p r u ∧ layC n p r u ≤ 4 * lay n k p u := by
  obtain ⟨h1, h2⟩ := S.logC C hu
  have h0 := (S.coef_le hu).1
  have hm := v3Mu_nonneg n u S.hp1.le
  unfold lay layC
  constructor
  · have := pow_le_pow_left₀ (by linarith) h1 2
    have := mul_le_mul_of_nonneg_left this hm
    linarith
  · have := pow_le_pow_left₀ (by linarith) h2 2
    have := mul_le_mul_of_nonneg_left this hm
    linarith

theorem AC_bounds (S : SZ n k p) (C : Coef n k p r) :
    AA n k p / 2 ≤ AC n p r ∧ AC n p r ≤ 2 * AA n k p ∧ 0 < AC n p r := by
  have h1 := S.layC_bounds C (u := v3ACut n p) (by simp [sz])
  have h2 := S.layC_bounds C (u := v3ACut n p - 1) (by simp [sz])
  have hA := S.AA_pos
  have hC0 : 0 ≤ AC n p r := Real.sqrt_nonneg _
  have e1 := S.AA_sq
  have e2 := S.AC_sq (r := r)
  have h3 : AA n k p / 2 ≤ AC n p r := le_of_sq_le_sq (by rw [e2, div_pow, e1]; linarith) hC0
  refine ⟨h3, le_of_sq_le_sq (by rw [e2, mul_pow, e1]; linarith) (by linarith), by linarith⟩

/-- The mean of the linear statistic. -/
noncomputable def linMC (n : ℕ) (p : ℝ) (r : ℕ → ℝ) : ℝ :=
  ∑ W ∈ labels n (v3ACut n p), lr p W * Real.log (1 + r W.card)

theorem linMC_eq (n : ℕ) (p : ℝ) (r : ℕ → ℝ) : EI n p (LinC r) = linMC n p r := pe_lin _ _ _

theorem lin_sqC (S : SZ n k p) :
    ∑ W ∈ labels n (v3ACut n p), lr p W * Real.log (1 + r W.card) ^ 2
      = AC n p r ^ 2 + layC n p r (v3ACut n p - 2) := by
  obtain ⟨e1, e2, e3⟩ := S.sizes_ne
  rw [S.sum_labels, S.AC_sq, Finset.sum_insert (by simp [e1, e2]), Finset.sum_insert (by simp [e3]),
    Finset.sum_singleton, ← add_assoc]
  have h : ∀ u, ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
      lr p W * Real.log (1 + r W.card) ^ 2 = layC n p r u := by
    intro u
    rw [Finset.sum_congr rfl (g := fun _ => (1 - p) ^ (u.choose 2) * Real.log (1 + r u) ^ 2)
      fun W hW => by unfold lr; rw [(Finset.mem_powersetCard.mp hW).2], Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold layC v3Mu; ring
  rw [h, h, h]

theorem lay_ratioC (S : SZ n k p) (C : Coef n k p r) : 0 ≤ layC n p r (v3ACut n p - 2) / AC n p r ^ 2 ∧
    layC n p r (v3ACut n p - 2) / AC n p r ^ 2 ≤ 16 * Real.exp (-(46 / 100 * v3L n)) := by
  obtain ⟨h1, -, h2⟩ := S.AC_bounds C
  have hA := S.AA_pos
  refine ⟨div_nonneg (S.layC_nonneg _) (by positivity), ?_⟩
  have h3 := (S.layC_bounds C (u := v3ACut n p - 2) (by simp [sz])).2
  have h4 := S.lay_ratio.2
  rw [div_le_iff₀ (by positivity)] at h4 ⊢
  have h5 : AA n k p ^ 2 ≤ 4 * AC n p r ^ 2 := by nlinarith
  have hE := Real.exp_pos (-(46 / 100 * v3L n))
  nlinarith

/-- The Laplace transform of the normalised linear statistic. -/
theorem lin_lapC (S : SZ n k p) (C : Coef n k p r) {t : ℝ} (ht : 0 < t)
    (h1 : t * (6 * v3L n) / AC n p r ≤ 1) :
    |Real.log (EI n p (fun Y => Real.exp (-t * ((LinC r Y - linMC n p r) / AC n p r))))
        - t ^ 2 / 2 * (1 + layC n p r (v3ACut n p - 2) / AC n p r ^ 2)|
      ≤ t ^ 2 * (3 * (t * (6 * v3L n) / AC n p r) + 2 * (1 / v3L n))
        * (1 + layC n p r (v3ACut n p - 2) / AC n p r ^ 2) := by
  have hA := (S.AC_bounds C).2.2
  have hL := S.L_pos
  have hL1 := S.hL
  have key := lap_sum (D := labels n (v3ACut n p)) (r := lr p)
    (c := fun W => Real.log (1 + r W.card)) (r₀ := 1 / v3L n) (z₀ := t * (6 * v3L n) / AC n p r)
    (s := t / AC n p r) (fun W hW => ⟨(S.prob01 W hW).1, S.lr_L hW⟩)
    (one_div_le_one_div_of_le (by norm_num) (by linarith)) (by positivity)
    (fun W hW => by
      obtain ⟨c1, c2⟩ := S.coef_le (card_mem_sz hW)
      obtain ⟨c3, c4⟩ := S.logC C (card_mem_sz hW)
      have c5 : 0 ≤ Real.log (1 + r W.card) := by linarith
      refine ⟨by positivity, ?_⟩
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ht.le) hA.le) h1
  rw [S.lin_sqC] at key
  have e1 : (fun Y => Real.exp (-t * ((LinC r Y - linMC n p r) / AC n p r)))
      = fun Y : Finset (Finset (Fin n)) => Real.exp (-(t / AC n p r) * ((∑ W ∈ Y, Real.log (1 + r W.card))
          - ∑ W ∈ labels n (v3ACut n p), lr p W * Real.log (1 + r W.card))) := by
    funext Y; congr 1; unfold LinC linMC; ring
  have e2 : (t / AC n p r) ^ 2 / 2 * (AC n p r ^ 2 + layC n p r (v3ACut n p - 2))
      = t ^ 2 / 2 * (1 + layC n p r (v3ACut n p - 2) / AC n p r ^ 2) := by field_simp
  have e3 : (t / AC n p r) ^ 2 * (3 * (t * (6 * v3L n) / AC n p r) + 2 * (1 / v3L n))
        * (AC n p r ^ 2 + layC n p r (v3ACut n p - 2))
      = t ^ 2 * (3 * (t * (6 * v3L n) / AC n p r) + 2 * (1 / v3L n))
        * (1 + layC n p r (v3ACut n p - 2) / AC n p r ^ 2) := by field_simp
  rw [e2, e3] at key
  unfold EI
  rw [e1]
  exact key

/-- The linearisation error by layers. -/
theorem lin_errC (S : SZ n k p) (C : Coef n k p r) {e e' : ℝ}
    (h : ∀ u ∈ ({v3ACut n p, v3ACut n p - 1} : Finset ℕ),
      ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => (yyC n k p r Y W - 1) ^ 2)
        ≤ (n.choose u : ℝ) * e)
    (h' : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard (v3ACut n p - 2),
      EI n p (fun Y => (yyC n k p r Y W - 1) ^ 2) ≤ (n.choose (v3ACut n p - 2) : ℝ) * e') (he' : 0 ≤ e') :
    prodVar (labels n (v3ACut n p)) (lr p) (fun Y => Real.log (ZZ n k p Y) - LinC r Y)
        / AC n p r ^ 2 ≤ e + e' * (16 * Real.exp (-(46 / 100 * v3L n))) := by
  obtain ⟨-, -, hA⟩ := S.AC_bounds C
  obtain ⟨e1, e2, e3⟩ := S.sizes_ne
  have hlay : ∀ (u : ℕ) (f : ℝ), ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
      EI n p (fun Y => (yyC n k p r Y W - 1) ^ 2) ≤ (n.choose u : ℝ) * f →
      ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, lr p W * Real.log (1 + r W.card) ^ 2
          * EI n p (fun Y => (yyC n k p r Y W - 1) ^ 2) ≤ layC n p r u * f := by
    intro u f hf
    have e4 : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, lr p W * Real.log (1 + r W.card) ^ 2
          * EI n p (fun Y => (yyC n k p r Y W - 1) ^ 2)
        = (1 - p) ^ (u.choose 2) * Real.log (1 + r u) ^ 2
          * ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => (yyC n k p r Y W - 1) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W hW => ?_
      unfold lr; rw [(Finset.mem_powersetCard.mp hW).2]
    rw [e4]
    have h1p : 0 ≤ 1 - p := by linarith [S.hp1]
    refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans (le_of_eq ?_)
    unfold layC v3Mu; ring
  rw [div_le_iff₀ (by positivity)]
  refine (S.lin_varC C).trans ?_
  rw [S.sum_labels, Finset.sum_insert (by simp [e1, e2]), Finset.sum_insert (by simp [e3]), Finset.sum_singleton]
  have g1 := hlay _ _ (h (v3ACut n p) (by simp))
  have g2 := hlay _ _ (h (v3ACut n p - 1) (by simp))
  have g3 := hlay _ _ h'
  have g4 := (S.lay_ratioC C).2
  rw [div_le_iff₀ (by positivity)] at g4
  have g5 := mul_le_mul_of_nonneg_right g4 he'
  have e5 : AC n p r ^ 2 * e = layC n p r (v3ACut n p) * e + layC n p r (v3ACut n p - 1) * e := by
    rw [S.AC_sq (r := r)]; ring
  calc _ ≤ layC n p r (v3ACut n p) * e + (layC n p r (v3ACut n p - 1) * e
        + layC n p r (v3ACut n p - 2) * e') := by linarith
    _ ≤ AC n p r ^ 2 * e + 16 * Real.exp (-(46 / 100 * v3L n)) * AC n p r ^ 2 * e' := by linarith
    _ = _ := by ring

end SZ

/-! ### Part 2: Normal limits -/

namespace CSeq

variable {N K : ℕ → ℕ} {P : ℕ → ℝ} {R : ℕ → ℕ → ℝ}

theorem div_AC (Q : CSeq N K P) (hC : ∀ j, Coef (N j) (K j) (P j) (R j)) {f : ℕ → ℝ} (h0 : ∀ j, 0 ≤ f j)
    (hf : ∀ j, f j ≤ Real.exp (23 / 100 * v3L (N j))) :
    Tendsto (fun j => f j / SZ.AC (N j) (P j) (R j)) atTop (𝓝 0) := by
  have h1 := (Q.div_AA h0 hf).const_mul 2
  rw [mul_zero] at h1
  refine squeeze_zero (fun j => div_nonneg (h0 j) ((Q.S j).AC_bounds (hC j)).2.2.le) (fun j => ?_) h1
  obtain ⟨a1, -, a2⟩ := (Q.S j).AC_bounds (hC j)
  have hA := (Q.S j).AA_pos
  rw [mul_div_assoc', div_le_div_iff₀ a2 hA]
  nlinarith [h0 j]

/-- **Normal limit of the linear statistic.** -/
theorem lin_cltC (Q : CSeq N K P) (hC : ∀ j, Coef (N j) (K j) (P j) (R j)) (x : ℝ) :
    Tendsto (fun j => Pw (lw (N j) (P j)) (fun Y => (SZ.LinC (R j) Y - SZ.linMC (N j) (P j) (R j))
      / SZ.AC (N j) (P j) (R j) ≤ x)) atTop (𝓝 (stdNormalCDF x)) := by
  have hΦ : stdNormalCDF x = (1 / Real.sqrt (2 * Real.pi)) * ∫ y in Set.Iic x, Real.exp (-y ^ 2 / 2) := by
    unfold stdNormalCDF stdNormalPDF
    exact MeasureTheory.integral_const_mul _ _
  rw [hΦ]
  refine laplace_tendsto_gaussian_imp_cdf (Ω := fun j => Finset (Finset (Fin (N j))))
    (fun j => lw (N j) (P j)) (fun j => (Q.S j).lw_isPW.nn) (fun j => (Q.S j).lw_isPW.one)
    (fun j Y => (SZ.LinC (R j) Y - SZ.linMC (N j) (P j) (R j)) / SZ.AC (N j) (P j) (R j))
    (fun t ht => ?_) x
  set z : ℕ → ℝ := fun j => t * (6 * v3L (N j)) / SZ.AC (N j) (P j) (R j) with hz
  set δ : ℕ → ℝ := fun j => SZ.layC (N j) (P j) (R j) (v3ACut (N j) (P j) - 2)
    / SZ.AC (N j) (P j) (R j) ^ 2 with hδ
  have hz0 : Tendsto z atTop (𝓝 0) := by
    have h1 := (Q.div_AC hC (f := fun j => 3 * v3L (N j))
      (fun j => by have := (Q.S j).L_pos; positivity)
      (fun j => by have := L_le_exp (Q.S j) (c := 23 / 100) (by norm_num); linarith)).const_mul (2 * t)
    rw [mul_zero] at h1
    exact h1.congr fun j => by rw [hz]; ring
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h1 := (Q.exp_neg_L (show (0 : ℝ) < 46 / 100 by norm_num)).const_mul 16
    rw [mul_zero] at h1
    exact squeeze_zero (fun j => ((Q.S j).lay_ratioC (hC j)).1) (fun j => ((Q.S j).lay_ratioC (hC j)).2) h1
  set E : ℕ → ℝ := fun j => SZ.EI (N j) (P j) (fun Y => Real.exp (-t * ((SZ.LinC (R j) Y
    - SZ.linMC (N j) (P j) (R j)) / SZ.AC (N j) (P j) (R j)))) with hE
  have hEpos : ∀ j, 0 < E j := fun j => pe_pos (Q.S j).prob01 fun Y => Real.exp_pos _
  have herr : Tendsto (fun j => t ^ 2 * (3 * z j + 2 * (1 / v3L (N j))) * (1 + δ j)) atTop (𝓝 0) := by
    have h1 := (((hz0.const_mul 3).add (Q.one_div_L.const_mul 2)).const_mul (t ^ 2)).mul
      (hδ0.const_add 1)
    simpa using h1
  have hmain : Tendsto (fun j => t ^ 2 / 2 * (1 + δ j)) atTop (𝓝 (t ^ 2 / 2)) := by
    simpa using (hδ0.const_add 1).const_mul (t ^ 2 / 2)
  have hlog : Tendsto (fun j => Real.log (E j)) atTop (𝓝 (t ^ 2 / 2)) := by
    have h1 : Tendsto (fun j => Real.log (E j) - t ^ 2 / 2 * (1 + δ j)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ herr
      filter_upwards [hz0.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with j hj
      exact (Q.S j).lin_lapC (hC j) ht hj
    have h2 := h1.add hmain
    rw [zero_add] at h2
    exact h2.congr fun j => by ring
  have hexp := (Real.continuous_exp.tendsto _).comp hlog
  refine hexp.congr fun j => ?_
  simp only [Function.comp]
  rw [Real.exp_log (hEpos j), hE]
  simp only
  rw [← Ew_lw]
  rfl

/-- **The normal limit follows from linearisation**, for general coefficients. -/
theorem clt_of_linC (Q : CSeq N K P) (hC : ∀ j, Coef (N j) (K j) (P j) (R j))
    (hvar : Tendsto (fun j => prodVar (labels (N j) (v3ACut (N j) (P j))) (lr (P j))
      (fun Y => Real.log (SZ.ZZ (N j) (K j) (P j) Y) - SZ.LinC (R j) Y)
        / SZ.AC (N j) (P j) (R j) ^ 2) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G => F (N j) (K j) (P j) G
        - gnpExp (N j) (P j) (F (N j) (K j) (P j)) ≤ x * SZ.AC (N j) (P j) (R j)))
      atTop (𝓝 (stdNormalCDF x)) := by
  have hAp : ∀ j, 0 < SZ.AC (N j) (P j) (R j) := fun j => ((Q.S j).AC_bounds (hC j)).2.2
  have s1 := slutsky (fun j => (Q.S j).lw_isPW) (Y := fun j Y =>
    (Real.log (SZ.ZZ (N j) (K j) (P j) Y) - mI (N j) (K j) (P j)) / SZ.AC (N j) (P j) (R j))
    (Q.lin_cltC hC) (fun η hη => by
      have hη2 : 0 < η ^ 2 := by positivity
      have h1 := hvar.div_const (η ^ 2)
      rw [zero_div] at h1
      refine squeeze_zero (fun j => Pw_nonneg (Q.S j).lw_isPW _) (fun j => ?_) h1
      have hA := hAp j
      refine (Pw_cheb (Q.S j).lw_isPW _ hη).trans ?_
      refine div_le_div_of_nonneg_right (le_of_eq ?_) hη2.le
      rw [Ew_lw, prodVar_eq, eq_div_iff (by positivity)]
      unfold SZ.EI
      rw [mul_comm, ← pe_mul]
      refine pe_congr fun Y _ => ?_
      have h2 : prodExp (labels (N j) (v3ACut (N j) (P j))) (lr (P j))
          (fun Y => Real.log (SZ.ZZ (N j) (K j) (P j) Y) - SZ.LinC (R j) Y)
          = mI (N j) (K j) (P j) - SZ.linMC (N j) (P j) (R j) := by
        rw [pe_sub, ← SZ.linMC_eq]; rfl
      rw [h2]; field_simp; ring)
  have hκ : Tendsto (fun j => 2 * ((N j : ℝ) ^ (5 / 1000 : ℝ) / SZ.AC (N j) (P j) (R j))) atTop (𝓝 0) := by
    have h1 := (Q.div_AC hC (f := fun j => (N j : ℝ) ^ (5 / 1000 : ℝ)) (fun j => by positivity)
      (fun j => by
        rw [npow (Q.S j)]
        refine Real.exp_le_exp.mpr ?_
        have := (Q.S j).L_pos; linarith)).const_mul 2
    simpa using h1
  have hA1 : ∀ j, 1 ≤ SZ.AC (N j) (P j) (R j) := fun j => by
    have h1 := ((Q.S j).AC_bounds (hC j)).1
    have h2 := (Q.S j).AA_ge
    have h3 := Real.add_one_le_exp (24 / 100 * v3L (N j))
    have := (Q.S j).hL
    linarith
  have s2 := smooth_transfer (Ω := fun j => SimpleGraph (Fin (N j)))
    (w := fun j => gnpWeight (N j) (P j)) (fun j => (Q.S j).gw_isPW) (fun j => (Q.S j).lw_isPW)
    (X := fun j G => (Phi (N j) (K j) (P j) G - mI (N j) (K j) (P j)) / SZ.AC (N j) (P j) (R j)) hκ
    (fun g c hg h1 h2 j => by
      obtain ⟨g1, g2, g3⟩ := scaled_test hg h1 h2 (mI (N j) (K j) (P j)) (hA1 j)
      have h3 := (Q.S j).transfer g1 g2 g3
      rw [listExp_eq (Q.S j).a_nat] at h3
      rw [Ew_lw]
      refine h3.trans (le_of_eq ?_)
      ring) s1
  have s3 := slutsky (fun j => (Q.S j).gw_isPW) (Y := fun j G =>
    (F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j))) / SZ.AC (N j) (P j) (R j))
    s2 (fun η hη => by
      refine squeeze_zero (fun j => Pw_nonneg (Q.S j).gw_isPW _) (fun j => ?_)
        (Q.phi_F_close (η / 2) (by linarith))
      refine Pw_mono (Q.S j).gw_isPW fun G hG => ?_
      have hA := (Q.S j).AA_pos
      have hA' := hAp j
      have hb := ((Q.S j).AC_bounds (hC j)).1
      rw [← sub_div, abs_div, abs_of_pos hA', lt_div_iff₀ hA'] at hG
      rw [← sub_div, abs_div, abs_of_pos hA, lt_div_iff₀ hA]
      nlinarith)
  refine (s3 x).congr fun j => ?_
  unfold Pw gnpProb
  refine Finset.sum_congr (Finset.filter_congr fun G _ => ?_) fun _ _ => rfl
  rw [div_le_iff₀ (hAp j)]

end CSeq

end ChiGnpE2E.Corr
