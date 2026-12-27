module

public import ChiGnpE2E.V3CorrScale
public import ChiGnpE2E.V3CorrDist
import Mathlib.Tactic

/-!
# The Normal Limit of `𝔉_k` (`V3CorrClt`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

`clt_of_lin`: if the linearisation error is `o(A²)`, then `(𝔉_k - E 𝔉_k) / A` converges to the standard
normal law under `G(n, p)`. `clt_cheap`: this is the case at **every** phase when `H → ∞` and
`P_∘ = T s₀² / n → 0` (the logarithmic side of Theorem 1.11(b)).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: The Laplace transform of a weighted Bernoulli sum -/

theorem pe_prod {α : Type*} [DecidableEq α] (D : Finset α) (r b : α → ℝ) :
    prodExp D r (fun Y => ∏ W ∈ Y, b W) = ∏ W ∈ D, (1 - r W + r W * b W) := by
  induction D using Finset.induction_on with
  | empty => rw [pe_empty]; simp
  | insert W D hW ih =>
    rw [pe_insert hW, ih, Finset.prod_insert hW]
    have : prodExp D r (fun Y => ∏ V ∈ insert W Y, b V) = b W * ∏ V ∈ D, (1 - r V + r V * b V) := by
      rw [← ih, ← pe_mul]
      exact pe_congr fun Y hY => Finset.prod_insert fun h => hW (hY h)
    rw [this]; ring

theorem pe_lin {α : Type*} [DecidableEq α] (D : Finset α) (r c : α → ℝ) :
    prodExp D r (fun Y => ∑ W ∈ Y, c W) = ∑ W ∈ D, r W * c W := by
  induction D using Finset.induction_on with
  | empty => rw [pe_empty]; simp
  | insert W D hW ih =>
    rw [pe_insert hW, ih, Finset.sum_insert hW]
    have : prodExp D r (fun Y => ∑ V ∈ insert W Y, c V) = c W + ∑ V ∈ D, r V * c V := by
      rw [← ih, ← pe_const D r (c W), ← pe_add]
      exact pe_congr fun Y hY => Finset.sum_insert fun h => hW (hY h)
    rw [this]; ring

/-- One factor of the Laplace transform. -/
theorem lap_factor {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 < 1 - r + r * Real.exp (-z) ∧
    |Real.log (1 - r + r * Real.exp (-z)) + r * z - r * z ^ 2 / 2| ≤ r * z ^ 2 * (3 * z + 2 * r) := by
  have h1 := v3_abs_exp_sub_quad_le (-z)
  rw [abs_neg, abs_of_nonneg hz0] at h1
  have he : Real.exp z ≤ 3 := (Real.exp_le_exp.mpr hz1).trans (by linarith [Real.exp_one_lt_d9])
  set e := Real.exp (-z) with hedef
  have h2 : |e - 1 - -z - (-z) ^ 2 / 2| ≤ 3 * z ^ 3 := by
    refine h1.trans ?_
    have : 0 ≤ z ^ 3 := by positivity
    nlinarith
  obtain ⟨a1, a2⟩ := abs_le.mp h2
  have e1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have e2 : 1 - z ≤ e := by linarith [Real.add_one_le_exp (-z)]
  set x := r * (e - 1) with hx
  have hx1 : x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0 (by linarith)
  have hx2 : -(r * z) ≤ x := by rw [hx]; nlinarith
  have hrz : r * z ≤ 1 / 2 := by nlinarith
  have hpos : 0 < 1 + x := by linarith
  have e3 : 1 - r + r * e = 1 + x := by rw [hx]; ring
  rw [e3]
  refine ⟨hpos, ?_⟩
  have l1 := Real.log_le_sub_one_of_pos hpos
  have l2 := Real.one_sub_inv_le_log_of_pos hpos
  have l3 : x - 2 * x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
    have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [this, le_div_iff₀ hpos]; nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + 2 * x by linarith)]
  have hx3 : x ^ 2 ≤ r ^ 2 * z ^ 2 := by nlinarith
  have hx4 : |x + r * z - r * z ^ 2 / 2| ≤ 3 * r * z ^ 3 := by
    have : x + r * z - r * z ^ 2 / 2 = r * (e - 1 - -z - (-z) ^ 2 / 2) := by rw [hx]; ring
    rw [this, abs_mul, abs_of_nonneg hr0]
    calc _ ≤ r * (3 * z ^ 3) := mul_le_mul_of_nonneg_left h2 hr0
      _ = _ := by ring
  obtain ⟨b1, b2⟩ := abs_le.mp hx4
  rw [abs_le]; constructor <;> nlinarith

theorem lap_sum {α : Type*} [DecidableEq α] {D : Finset α} {r c : α → ℝ} {r₀ z₀ s : ℝ}
    (hr : ∀ W ∈ D, 0 ≤ r W ∧ r W ≤ r₀) (hr0 : r₀ ≤ 1 / 2) (hs : 0 ≤ s)
    (hc : ∀ W ∈ D, 0 ≤ s * c W ∧ s * c W ≤ z₀) (hz : z₀ ≤ 1) :
    |Real.log (prodExp D r (fun Y => Real.exp (-s * ((∑ W ∈ Y, c W) - ∑ W ∈ D, r W * c W))))
        - s ^ 2 / 2 * ∑ W ∈ D, r W * c W ^ 2| ≤ s ^ 2 * (3 * z₀ + 2 * r₀) * ∑ W ∈ D, r W * c W ^ 2 := by
  have := hs
  have hfac := fun W (hW : W ∈ D) => lap_factor (hr W hW).1 ((hr W hW).2.trans hr0) (hc W hW).1
    ((hc W hW).2.trans hz)
  have e1 : prodExp D r (fun Y => Real.exp (-s * ((∑ W ∈ Y, c W) - ∑ W ∈ D, r W * c W)))
      = Real.exp (s * ∑ W ∈ D, r W * c W) * ∏ W ∈ D, (1 - r W + r W * Real.exp (-(s * c W))) := by
    rw [← pe_prod, ← pe_mul]
    refine pe_congr fun Y _ => ?_
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  rw [e1, Real.log_mul (Real.exp_pos _).ne' (Finset.prod_pos fun W hW => (hfac W hW).1).ne',
    Real.log_exp, Real.log_prod fun W hW => (hfac W hW).1.ne']
  have e2 : s * ∑ W ∈ D, r W * c W + ∑ W ∈ D, Real.log (1 - r W + r W * Real.exp (-(s * c W)))
        - s ^ 2 / 2 * ∑ W ∈ D, r W * c W ^ 2
      = ∑ W ∈ D, (Real.log (1 - r W + r W * Real.exp (-(s * c W))) + r W * (s * c W)
          - r W * (s * c W) ^ 2 / 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∑ W ∈ D, s * (r W * c W) = ∑ W ∈ D, r W * (s * c W) :=
      Finset.sum_congr rfl fun W _ => by ring
    have h2 : ∑ W ∈ D, s ^ 2 / 2 * (r W * c W ^ 2) = ∑ W ∈ D, r W * (s * c W) ^ 2 / 2 :=
      Finset.sum_congr rfl fun W _ => by ring
    rw [h1, h2]; ring
  rw [e2, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun W hW => ?_)
  refine (hfac W hW).2.trans ?_
  obtain ⟨r1, r2⟩ := hr W hW
  obtain ⟨c1, c2⟩ := hc W hW
  calc r W * (s * c W) ^ 2 * (3 * (s * c W) + 2 * r W) ≤ r W * (s * c W) ^ 2 * (3 * z₀ + 2 * r₀) := by
        gcongr
    _ = _ := by ring

/-! ### Part 2: Weights on finite spaces -/

/-- The weight of a list. -/
noncomputable def lw (n : ℕ) (p : ℝ) (Y : Finset (Finset (Fin n))) : ℝ :=
  if Y ⊆ labels n (v3ACut n p) then
    (∏ W ∈ Y, lr p W) * ∏ W ∈ labels n (v3ACut n p) \ Y, (1 - lr p W) else 0

theorem Ew_lw (n : ℕ) (p : ℝ) (f : Finset (Finset (Fin n)) → ℝ) : Ew (lw n p) f = SZ.EI n p f := by
  unfold Ew lw SZ.EI prodExp
  rw [← Finset.sum_subset (Finset.subset_univ (labels n (v3ACut n p)).powerset)]
  · refine Finset.sum_congr rfl fun Y hY => ?_
    rw [ite_eq_left (Finset.mem_powerset.mp hY)]
  · intro Y _ hY
    rw [ite_eq_right fun h => hY (Finset.mem_powerset.mpr h), zero_mul]

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem lw_isPW (S : SZ n k p) : IsPW (lw n p) := by
  constructor
  · intro Y
    unfold lw
    split_ifs with h
    · refine mul_nonneg (Finset.prod_nonneg fun W hW => (S.prob01 W (h hW)).1)
        (Finset.prod_nonneg fun W hW => ?_)
      linarith [(S.prob01 W (Finset.mem_sdiff.mp hW).1).2]
    · exact le_rfl
  · have h := Ew_lw n p (fun _ => 1)
    unfold Ew EI at h
    rw [pe_const] at h
    simpa using h

theorem gw_isPW (S : SZ n k p) : IsPW (gnpWeight n p) :=
  ⟨fun G => gnpWeight_nonneg S.hp0.le S.hp1.le G, sum_gnpWeight n p⟩

theorem EI_congr {f g : Finset (Finset (Fin n)) → ℝ} (h : ∀ Y, f Y = g Y) : EI n p f = EI n p g :=
  pe_congr fun Y _ => h Y

/-- Labels are available with probability at most `1 / L`. -/
theorem lr_L (S : SZ n k p) {W : Finset (Fin n)} (hW : W ∈ labels n (v3ACut n p)) :
    lr p W ≤ 1 / v3L n := by
  have hc := (S.label_loc hW).1
  have hs := S.s0_ge
  have hsb := S.s0_big
  have hH0 := S.H_pos
  have hH := S.hH
  have hL := S.L_pos
  have hL1 := S.hL
  have h1p : 0 < 1 - p := by linarith [S.hp1]
  unfold lr
  have e : (1 - p) ^ (W.card.choose 2) = Real.exp (-((W.card.choose 2 : ℕ) / v3H p)) := by
    have h1 : 1 - p = Real.exp (-(1 / v3H p)) := by
      rw [← S.q_eq]; unfold v3q; rw [neg_neg, Real.exp_log h1p]
    rw [h1, ← Real.exp_natCast_mul]; congr 1; ring
  rw [e, Real.exp_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le hL ?_
  have hch : ((W.card.choose 2 : ℕ) : ℝ) = (W.card : ℝ) * (W.card - 1) / 2 := Nat.cast_choose_two ℝ _
  have h2 : v3L n ≤ ((W.card.choose 2 : ℕ) : ℝ) / v3H p := by
    rw [le_div_iff₀ hH0, hch]
    have h3 : v3H p * v3L n ≤ W.card := by nlinarith [mul_pos hH0 hL]
    have h4 : (3 : ℝ) ≤ W.card := by linarith
    nlinarith
  linarith [Real.add_one_le_exp (((W.card.choose 2 : ℕ) : ℝ) / v3H p)]

/-- `log(1 + ρ_u) ≤ 3 L`. -/
theorem coef_le (S : SZ n k p) {u : ℕ} (hu : u ∈ sz n p) :
    0 ≤ Real.log (1 + rho n k p u) ∧ Real.log (1 + rho n k p u) ≤ 3 * v3L n := by
  have hρ := S.rho_pos hu
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  refine le_trans ?_ (S.price_bounds hu).2.1
  unfold price
  obtain ⟨hQ0, -⟩ := S.Qinv_le (sz_le hu)
  have hQ1 : Qfit n (n - v3ACut n p * m0 n p) u ≤ 1 := by
    unfold Qfit
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast Nat.descFactorial_le _ (Nat.sub_le _ _)
  have h1 : 1 ≤ (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ := (one_le_inv₀ hQ0).mpr hQ1
  refine Real.log_le_log (by linarith) ?_
  nlinarith

/-- The mean of the linear statistic. -/
noncomputable def linM (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ W ∈ labels n (v3ACut n p), lr p W * Real.log (1 + rho n k p W.card)

theorem linM_eq (n k : ℕ) (p : ℝ) : EI n p (Lin n k p) = linM n k p :=
  pe_lin _ _ _

/-- The variance of the linear statistic up to factors `1 - p_u`. -/
theorem lin_sq (S : SZ n k p) :
    ∑ W ∈ labels n (v3ACut n p), lr p W * Real.log (1 + rho n k p W.card) ^ 2
      = AA n k p ^ 2 + lay n k p (v3ACut n p - 2) := by
  obtain ⟨e1, e2, e3⟩ := S.sizes_ne
  rw [S.sum_labels, S.AA_sq, Finset.sum_insert (by simp [e1, e2]), Finset.sum_insert (by simp [e3]),
    Finset.sum_singleton, ← add_assoc]
  have h : ∀ u, ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
      lr p W * Real.log (1 + rho n k p W.card) ^ 2 = lay n k p u := by
    intro u
    rw [Finset.sum_congr rfl (g := fun _ => (1 - p) ^ (u.choose 2) * Real.log (1 + rho n k p u) ^ 2)
      fun W hW => by unfold lr; rw [(Finset.mem_powersetCard.mp hW).2], Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold lay v3Mu; ring
  rw [h, h, h]

theorem AA_pos (S : SZ n k p) : 0 < AA n k p := (Real.exp_pos _).trans_le S.AA_ge

/-- The Laplace transform of the normalised linear statistic. -/
theorem lin_lap (S : SZ n k p) {t : ℝ} (ht : 0 < t) (h1 : t * (3 * v3L n) / AA n k p ≤ 1) :
    |Real.log (EI n p (fun Y => Real.exp (-t * ((Lin n k p Y - linM n k p) / AA n k p))))
        - t ^ 2 / 2 * (1 + lay n k p (v3ACut n p - 2) / AA n k p ^ 2)|
      ≤ t ^ 2 * (3 * (t * (3 * v3L n) / AA n k p) + 2 * (1 / v3L n))
        * (1 + lay n k p (v3ACut n p - 2) / AA n k p ^ 2) := by
  have hA := S.AA_pos
  have hL := S.L_pos
  have hL1 := S.hL
  have key := lap_sum (D := labels n (v3ACut n p)) (r := lr p)
    (c := fun W => Real.log (1 + rho n k p W.card)) (r₀ := 1 / v3L n) (z₀ := t * (3 * v3L n) / AA n k p)
    (s := t / AA n k p) (fun W hW => ⟨(S.prob01 W hW).1, S.lr_L hW⟩)
    (one_div_le_one_div_of_le (by norm_num) (by linarith)) (by positivity)
    (fun W hW => by
      obtain ⟨c1, c2⟩ := S.coef_le (card_mem_sz hW)
      refine ⟨by positivity, ?_⟩
      rw [div_mul_eq_mul_div]; gcongr) h1
  rw [S.lin_sq] at key
  have e1 : (fun Y => Real.exp (-t * ((Lin n k p Y - linM n k p) / AA n k p)))
      = fun Y => Real.exp (-(t / AA n k p) * ((∑ W ∈ Y, Real.log (1 + rho n k p W.card))
          - ∑ W ∈ labels n (v3ACut n p), lr p W * Real.log (1 + rho n k p W.card))) := by
    funext Y; congr 1; unfold Lin linM; ring
  have e2 : (t / AA n k p) ^ 2 / 2 * (AA n k p ^ 2 + lay n k p (v3ACut n p - 2))
      = t ^ 2 / 2 * (1 + lay n k p (v3ACut n p - 2) / AA n k p ^ 2) := by field_simp
  have e3 : (t / AA n k p) ^ 2 * (3 * (t * (3 * v3L n) / AA n k p) + 2 * (1 / v3L n))
        * (AA n k p ^ 2 + lay n k p (v3ACut n p - 2))
      = t ^ 2 * (3 * (t * (3 * v3L n) / AA n k p) + 2 * (1 / v3L n))
        * (1 + lay n k p (v3ACut n p - 2) / AA n k p ^ 2) := by field_simp
  rw [e2, e3] at key
  unfold EI
  rw [e1]
  exact key

theorem lay_ratio (S : SZ n k p) : 0 ≤ lay n k p (v3ACut n p - 2) / AA n k p ^ 2 ∧
    lay n k p (v3ACut n p - 2) / AA n k p ^ 2 ≤ Real.exp (-(46 / 100 * v3L n)) := by
  have hA := S.AA_pos
  refine ⟨div_nonneg (S.lay_nonneg _) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have h1 := pow_le_pow_left₀ (Real.exp_pos _).le S.AA_ge 2
  calc _ ≤ Real.exp (v3L n / 50) := S.lay_third
    _ = Real.exp (-(46 / 100 * v3L n)) * Real.exp (24 / 100 * v3L n) ^ 2 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
    _ ≤ _ := by gcongr

end SZ

/-! ### Part 3: Limits along sequences -/

/-- A sequence of admissible triples with `L → ∞`. -/
structure CSeq (N K : ℕ → ℕ) (P : ℕ → ℝ) : Prop where
  S : ∀ j, SZ (N j) (K j) (P j)
  hL : Tendsto (fun j => v3L (N j)) atTop atTop

namespace CSeq

variable {N K : ℕ → ℕ} {P : ℕ → ℝ}

theorem exp_neg_L (Q : CSeq N K P) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun j => Real.exp (-(c * v3L (N j)))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (Q.hL.const_mul_atTop hc)

theorem one_div_L (Q : CSeq N K P) : Tendsto (fun j => 1 / v3L (N j)) atTop (𝓝 0) := by
  exact Q.hL.inv_tendsto_atTop.congr fun j => by rw [Pi.inv_apply, one_div]

/-- Any quantity that is at most `n^{0.23}` is negligible against `A`. -/
theorem div_AA (Q : CSeq N K P) {f : ℕ → ℝ} (h0 : ∀ j, 0 ≤ f j)
    (hf : ∀ j, f j ≤ Real.exp (23 / 100 * v3L (N j))) :
    Tendsto (fun j => f j / SZ.AA (N j) (K j) (P j)) atTop (𝓝 0) := by
  refine squeeze_zero (fun j => div_nonneg (h0 j) (Q.S j).AA_pos.le) (fun j => ?_)
    (Q.exp_neg_L (show (0 : ℝ) < 1 / 100 by norm_num))
  rw [div_le_iff₀ (Q.S j).AA_pos]
  calc f j ≤ Real.exp (23 / 100 * v3L (N j)) := hf j
    _ = Real.exp (-(1 / 100 * v3L (N j))) * Real.exp (24 / 100 * v3L (N j)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by gcongr; exact (Q.S j).AA_ge

theorem L_le_exp (S : SZ n k p) {c : ℝ} (hc : 1 / 100 ≤ c) : 3 * v3L n + 3 ≤ Real.exp (c * v3L n) := by
  have h := S.Lpow (i := 2) (by norm_num)
  have hL := S.hL
  have h2 : v3L n / 10 ^ 20 ≤ c * v3L n := by
    have := S.L_pos
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  refine le_trans ?_ (h.trans (Real.exp_le_exp.mpr h2))
  nlinarith

/-- **Normal limit of the linear statistic.** -/
theorem lin_clt (Q : CSeq N K P) (x : ℝ) :
    Tendsto (fun j => Pw (lw (N j) (P j)) (fun Y => (SZ.Lin (N j) (K j) (P j) Y - SZ.linM (N j) (K j) (P j))
      / SZ.AA (N j) (K j) (P j) ≤ x)) atTop (𝓝 (stdNormalCDF x)) := by
  have hΦ : stdNormalCDF x = (1 / Real.sqrt (2 * Real.pi)) * ∫ y in Set.Iic x, Real.exp (-y ^ 2 / 2) := by
    unfold stdNormalCDF stdNormalPDF
    exact MeasureTheory.integral_const_mul _ _
  rw [hΦ]
  refine laplace_tendsto_gaussian_imp_cdf (Ω := fun j => Finset (Finset (Fin (N j))))
    (fun j => lw (N j) (P j)) (fun j => (Q.S j).lw_isPW.nn) (fun j => (Q.S j).lw_isPW.one)
    (fun j Y => (SZ.Lin (N j) (K j) (P j) Y - SZ.linM (N j) (K j) (P j)) / SZ.AA (N j) (K j) (P j))
    (fun t ht => ?_) x
  set z : ℕ → ℝ := fun j => t * (3 * v3L (N j)) / SZ.AA (N j) (K j) (P j) with hz
  set δ : ℕ → ℝ := fun j => SZ.lay (N j) (K j) (P j) (v3ACut (N j) (P j) - 2)
    / SZ.AA (N j) (K j) (P j) ^ 2 with hδ
  have hz0 : Tendsto z atTop (𝓝 0) := by
    have h1 := (Q.div_AA (f := fun j => 3 * v3L (N j))
      (fun j => by have := (Q.S j).L_pos; positivity)
      (fun j => by have := L_le_exp (Q.S j) (c := 23 / 100) (by norm_num); linarith)).const_mul t
    rw [mul_zero] at h1
    exact h1.congr fun j => by rw [hz]; ring
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero (fun j => (Q.S j).lay_ratio.1) (fun j => (Q.S j).lay_ratio.2) (Q.exp_neg_L (by norm_num))
  set E : ℕ → ℝ := fun j => SZ.EI (N j) (P j) (fun Y => Real.exp (-t * ((SZ.Lin (N j) (K j) (P j) Y
    - SZ.linM (N j) (K j) (P j)) / SZ.AA (N j) (K j) (P j)))) with hE
  have hEpos : ∀ j, 0 < E j := fun j => pe_pos (Q.S j).prob01 fun Y => Real.exp_pos _
  have herr : Tendsto (fun j => t ^ 2 * (3 * z j + 2 * (1 / v3L (N j))) * (1 + δ j)) atTop (𝓝 0) := by
    have h1 := (((hz0.const_mul 3).add (Q.one_div_L.const_mul 2)).const_mul (t ^ 2)).mul
      (hδ0.const_add 1)
    simpa using h1
  have hmain : Tendsto (fun j => t ^ 2 / 2 * (1 + δ j)) atTop (𝓝 (t ^ 2 / 2)) := by
    simpa using (hδ0.const_add 1).const_mul (t ^ 2 / 2)
  have hlog : Tendsto (fun j => Real.log (E j)) atTop (𝓝 (t ^ 2 / 2)) := by
    have h1 : Tendsto (fun j => Real.log (E j) - t ^ 2 / 2 * (1 + δ j)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ herr
      filter_upwards [hz0.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with j hj
      rw [Real.norm_eq_abs]
      exact (Q.S j).lin_lap ht hj
    have h2 := h1.add hmain
    rw [zero_add] at h2
    exact h2.congr fun j => by ring
  have hfin := (Real.continuous_exp.tendsto _).comp hlog
  refine hfin.congr fun j => ?_
  simp only [Function.comp, Real.exp_log (hEpos j)]
  exact (Ew_lw _ _ _).symm

/-- The rescaled test function. -/
theorem scaled_test {g : ℝ → ℝ} {c : ℝ} (hg : ContDiff ℝ 2 g) (h1 : ∀ z, |deriv g z| ≤ c)
    (h2 : ∀ z, |deriv (deriv g) z| ≤ c) (m : ℝ) {A : ℝ} (hA : 1 ≤ A) :
    ContDiff ℝ 2 (fun z => g ((z - m) / A)) ∧ (∀ z, |deriv (fun z => g ((z - m) / A)) z| ≤ c / A) ∧
      ∀ z, |deriv (deriv (fun z => g ((z - m) / A))) z| ≤ c / A := by
  have hA0 : 0 < A := by linarith
  have hc : 0 ≤ c := (abs_nonneg _).trans (h1 0)
  have hdg : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdg' : Differentiable ℝ (deriv g) := by
    have : ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2
    exact this.differentiable (by norm_num)
  have hin : ∀ z, HasDerivAt (fun z : ℝ => (z - m) / A) (1 / A) z := fun z => by
    simpa using ((hasDerivAt_id z).sub_const m).div_const A
  have d1 : ∀ z, HasDerivAt (fun z => g ((z - m) / A)) (deriv g ((z - m) / A) * (1 / A)) z :=
    fun z => (hdg _).hasDerivAt.comp z (hin z)
  have e1 : deriv (fun z => g ((z - m) / A)) = fun z => deriv g ((z - m) / A) * (1 / A) :=
    funext fun z => (d1 z).deriv
  have d2 : ∀ z, HasDerivAt (fun z => deriv g ((z - m) / A) * (1 / A))
      (deriv (deriv g) ((z - m) / A) * (1 / A) * (1 / A)) z :=
    fun z => ((hdg' _).hasDerivAt.comp z (hin z)).mul_const _
  refine ⟨hg.comp (by fun_prop), fun z => ?_, fun z => ?_⟩
  · rw [(d1 z).deriv, abs_mul, abs_of_pos (show 0 < 1 / A by positivity), mul_one_div]
    exact div_le_div_of_nonneg_right (h1 _) hA0.le
  · rw [e1, (d2 z).deriv, abs_mul, abs_mul, abs_of_pos (show 0 < 1 / A by positivity)]
    have h3 : 1 / A ≤ 1 := by rw [div_le_one hA0]; exact hA
    have h4 : (0 : ℝ) ≤ 1 / A := by positivity
    calc _ ≤ c * (1 / A) * 1 := by gcongr; exact h2 _
      _ = _ := by ring

/-- The mean under independent labels. -/
noncomputable def mI (n k : ℕ) (p : ℝ) : ℝ := SZ.EI n p (fun Y => Real.log (SZ.ZZ n k p Y))

theorem mean_transfer (S : SZ n k p) :
    |gnpExp n p (Phi n k p) - mI n k p| ≤ (n : ℝ) ^ (5 / 1000 : ℝ) := by
  have h := S.transfer (g := fun z => z) (c₁ := 1) (c₂ := 0) contDiff_id (fun z => by simp)
    (fun z => by simp)
  rw [listExp_eq S.a_nat, add_zero, one_mul] at h
  exact h

theorem npow (S : SZ n k p) : (n : ℝ) ^ (5 / 1000 : ℝ) = Real.exp (1 / 200 * v3L n) := by
  rw [Real.rpow_def_of_pos S.n_pos]; congr 1; unfold v3L; ring

/-- The auxiliary sum centred at the mean under independent labels, and `𝔉_k` centred at its own mean,
differ by `o(A)` in probability. -/
theorem phi_F_close (Q : CSeq N K P) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun j => Pw (gnpWeight (N j) (P j)) (fun G => η <
      |(Phi (N j) (K j) (P j) G - mI (N j) (K j) (P j)) / SZ.AA (N j) (K j) (P j)
        - (F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j))) / SZ.AA (N j) (K j) (P j)|))
      atTop (𝓝 0) := by
  have h1 := (Q.div_AA (f := fun j => 2 + (N j : ℝ) ^ (5 / 1000 : ℝ))
    (fun j => by positivity) (fun j => by
      rw [npow (Q.S j)]
      have h2 := L_le_exp (Q.S j) (c := 1 / 100) le_rfl
      have hL := (Q.S j).hL
      have h3 : Real.exp (23 / 100 * v3L (N j)) = Real.exp (1 / 200 * v3L (N j))
          * Real.exp (45 / 200 * v3L (N j)) := by rw [← Real.exp_add]; congr 1; ring
      have h4 : 3 ≤ Real.exp (45 / 200 * v3L (N j)) :=
        le_trans (by linarith) (L_le_exp (Q.S j) (c := 45 / 200) (by norm_num))
      have h5 : 1 ≤ Real.exp (1 / 200 * v3L (N j)) := Real.one_le_exp (by linarith)
      rw [h3]; nlinarith)).div_const η
  rw [zero_div] at h1
  refine squeeze_zero (fun j => Pw_nonneg (Q.S j).gw_isPW _) (fun j => ?_) h1
  have hA := (Q.S j).AA_pos
  refine (Pw_markov (Q.S j).gw_isPW _ hη).trans (div_le_div_of_nonneg_right ?_ hη.le)
  rw [le_div_iff₀ hA]
  have hcut := (Q.S j).cutoff
  have hc1 : Real.exp (-(m0 (N j) (P j) : ℝ) / 10) ≤ 1 := Real.exp_le_one_iff.mpr (by
    rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hsub : gnpExp (N j) (P j) (fun G => F (N j) (K j) (P j) G - Phi (N j) (K j) (P j) G)
      = gnpExp (N j) (P j) (F (N j) (K j) (P j)) - gnpExp (N j) (P j) (Phi (N j) (K j) (P j)) := by
    have : (fun G => F (N j) (K j) (P j) G - Phi (N j) (K j) (P j) G)
        = fun G => F (N j) (K j) (P j) G + (-1) * Phi (N j) (K j) (P j) G := by funext G; ring
    rw [this, gnpExp_add, gnpExp_mul_const]; ring
  have hnn : 0 ≤ gnpExp (N j) (P j) (fun G => F (N j) (K j) (P j) G - Phi (N j) (K j) (P j) G) :=
    gnpExp_nonneg (Q.S j).hp0.le (Q.S j).hp1.le fun G =>
      sub_nonneg.mpr (Phi_le_F (Q.S j).s0_pos (Q.S j).H_pos G)
  have hmt := abs_le.mp (mean_transfer (Q.S j))
  set eF := gnpExp (N j) (P j) (F (N j) (K j) (P j))
  set eP := gnpExp (N j) (P j) (Phi (N j) (K j) (P j))
  have hb : ∀ G, |(Phi (N j) (K j) (P j) G - mI (N j) (K j) (P j)) / SZ.AA (N j) (K j) (P j)
        - (F (N j) (K j) (P j) G - eF) / SZ.AA (N j) (K j) (P j)|
      ≤ (1 / SZ.AA (N j) (K j) (P j)) * ((F (N j) (K j) (P j) G - Phi (N j) (K j) (P j) G)
        + (1 + (N j : ℝ) ^ (5 / 1000 : ℝ))) := by
    intro G
    have h2 := Phi_le_F (k := K j) (Q.S j).s0_pos (Q.S j).H_pos G
    rw [← sub_div, abs_div, abs_of_pos hA, div_eq_mul_inv, mul_comm, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_le]; constructor <;> linarith [hmt.1, hmt.2]
  have h3 := Ew_mono (Q.S j).gw_isPW hb
  have h4 : Ew (gnpWeight (N j) (P j)) (fun G => (1 / SZ.AA (N j) (K j) (P j))
        * ((F (N j) (K j) (P j) G - Phi (N j) (K j) (P j) G) + (1 + (N j : ℝ) ^ (5 / 1000 : ℝ))))
      = (1 / SZ.AA (N j) (K j) (P j)) * (gnpExp (N j) (P j) (fun G => F (N j) (K j) (P j) G
          - Phi (N j) (K j) (P j) G) + (1 + (N j : ℝ) ^ (5 / 1000 : ℝ))) := by
    have : Ew (gnpWeight (N j) (P j)) (fun G => (1 / SZ.AA (N j) (K j) (P j))
        * ((F (N j) (K j) (P j) G - Phi (N j) (K j) (P j) G) + (1 + (N j : ℝ) ^ (5 / 1000 : ℝ))))
        = gnpExp (N j) (P j) (fun G => (1 / SZ.AA (N j) (K j) (P j))
        * ((F (N j) (K j) (P j) G - Phi (N j) (K j) (P j) G) + (1 + (N j : ℝ) ^ (5 / 1000 : ℝ)))) := rfl
    rw [this, gnpExp_mul_const, gnpExp_add, gnpExp_const]
  rw [h4] at h3
  calc _ ≤ (1 / SZ.AA (N j) (K j) (P j)) * (gnpExp (N j) (P j) (fun G => F (N j) (K j) (P j) G
          - Phi (N j) (K j) (P j) G) + (1 + (N j : ℝ) ^ (5 / 1000 : ℝ))) * SZ.AA (N j) (K j) (P j) :=
        mul_le_mul_of_nonneg_right h3 hA.le
    _ = gnpExp (N j) (P j) (fun G => F (N j) (K j) (P j) G - Phi (N j) (K j) (P j) G)
          + (1 + (N j : ℝ) ^ (5 / 1000 : ℝ)) := by field_simp
    _ ≤ _ := by linarith

/-- **The normal limit follows from linearisation.** -/
theorem clt_of_lin (Q : CSeq N K P)
    (hvar : Tendsto (fun j => prodVar (labels (N j) (v3ACut (N j) (P j))) (lr (P j))
      (fun Y => Real.log (SZ.ZZ (N j) (K j) (P j) Y) - SZ.Lin (N j) (K j) (P j) Y)
        / SZ.AA (N j) (K j) (P j) ^ 2) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G => F (N j) (K j) (P j) G
        - gnpExp (N j) (P j) (F (N j) (K j) (P j)) ≤ x * SZ.AA (N j) (K j) (P j)))
      atTop (𝓝 (stdNormalCDF x)) := by
  -- step 1: `log Z` under independent labels
  have s1 := slutsky (fun j => (Q.S j).lw_isPW) (Y := fun j Y =>
    (Real.log (SZ.ZZ (N j) (K j) (P j) Y) - mI (N j) (K j) (P j)) / SZ.AA (N j) (K j) (P j))
    Q.lin_clt (fun η hη => by
      have hη2 : 0 < η ^ 2 := by positivity
      have h1 := hvar.div_const (η ^ 2)
      rw [zero_div] at h1
      refine squeeze_zero (fun j => Pw_nonneg (Q.S j).lw_isPW _) (fun j => ?_) h1
      have hA := (Q.S j).AA_pos
      refine (Pw_cheb (Q.S j).lw_isPW _ hη).trans ?_
      refine div_le_div_of_nonneg_right (le_of_eq ?_) hη2.le
      rw [Ew_lw, prodVar_eq, eq_div_iff (by positivity)]
      unfold SZ.EI
      rw [mul_comm, ← pe_mul]
      refine pe_congr fun Y _ => ?_
      have h2 : prodExp (labels (N j) (v3ACut (N j) (P j))) (lr (P j))
          (fun Y => Real.log (SZ.ZZ (N j) (K j) (P j) Y) - SZ.Lin (N j) (K j) (P j) Y)
          = mI (N j) (K j) (P j) - SZ.linM (N j) (K j) (P j) := by
        rw [pe_sub, ← SZ.linM_eq]; rfl
      rw [h2]; field_simp; ring)
  -- step 2: transfer to `G(n, p)`
  have hκ : Tendsto (fun j => 2 * ((N j : ℝ) ^ (5 / 1000 : ℝ) / SZ.AA (N j) (K j) (P j))) atTop (𝓝 0) := by
    have h1 := (Q.div_AA (f := fun j => (N j : ℝ) ^ (5 / 1000 : ℝ)) (fun j => by positivity)
      (fun j => by
        rw [npow (Q.S j)]
        refine Real.exp_le_exp.mpr ?_
        have := (Q.S j).L_pos; linarith)).const_mul 2
    simpa using h1
  have hA1 : ∀ j, 1 ≤ SZ.AA (N j) (K j) (P j) := fun j =>
    (Real.one_le_exp (by have := (Q.S j).L_pos; positivity)).trans (Q.S j).AA_ge
  have s2 := smooth_transfer (Ω := fun j => SimpleGraph (Fin (N j)))
    (w := fun j => gnpWeight (N j) (P j)) (fun j => (Q.S j).gw_isPW) (fun j => (Q.S j).lw_isPW)
    (X := fun j G => (Phi (N j) (K j) (P j) G - mI (N j) (K j) (P j)) / SZ.AA (N j) (K j) (P j)) hκ
    (fun g c hg h1 h2 j => by
      obtain ⟨g1, g2, g3⟩ := scaled_test hg h1 h2 (mI (N j) (K j) (P j)) (hA1 j)
      have h3 := (Q.S j).transfer g1 g2 g3
      rw [listExp_eq (Q.S j).a_nat] at h3
      rw [Ew_lw]
      refine h3.trans (le_of_eq ?_)
      ring) s1
  -- step 3: from the auxiliary sum to `𝔉_k`, with its own mean
  have s3 := slutsky (fun j => (Q.S j).gw_isPW) (Y := fun j G =>
    (F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j))) / SZ.AA (N j) (K j) (P j))
    s2 (Q.phi_F_close)
  refine (s3 x).congr fun j => ?_
  unfold Pw gnpProb
  refine Finset.sum_congr (Finset.filter_congr fun G _ => ?_) fun _ _ => rfl
  rw [div_le_iff₀ (Q.S j).AA_pos]

end CSeq

end ChiGnpE2E.Corr
