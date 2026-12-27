module

public import ChiGnpE2E.V3CorrGnmF
public import ChiGnpE2E.V3CorrWidth
public import ChiGnpE2E.V3GaussianZkRk
import Mathlib.Tactic

/-!
# The Upper Width at Every Phase (`V3CorrVar`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The upper bound (12) of Theorem 1.10 of Paper 13 v4 in the corridor, for `H → ∞`.
* `SZ.var_phase`: `Var_I(log R) ≤ n^{2ϖ + 2κ + o(1)}` at every phase, where `n^κ` bounds the fitting price;
* `varpi`: the exponent `ϖ_n` of (10), and `SZ.varpi_wL`: `L ϖ_n = wL + O(H + log L)`;
* `CSeq.dev_of_var`: deviations of `𝔉_k` on any scale `B ≥ A` with `Var_I = o(B²)`;
* `RSeq.width_upper`: `P(|χ - z_n| > n^{ϖ_n + ε}) → 0` in `G(n, p)` and in `G(n, ⌊pN⌋)`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-- The exponent (10): `ϖ_n = ½ max(min(x_n, 2 - 2h_n - x_n), 1 - 2h_n - x_n)` with
`x_n = log μ_{α₊} / log n` and `h_n = 2H / log n`. -/
noncomputable def varpi (n : ℕ) (p : ℝ) : ℝ :=
  max (min (Real.log (v3Mu n p (v3ACut n p)) / v3L n)
      (2 - 2 * (2 * v3H p / v3L n) - Real.log (v3Mu n p (v3ACut n p)) / v3L n))
    (1 - 2 * (2 * v3H p / v3L n) - Real.log (v3Mu n p (v3ACut n p)) / v3L n) / 2

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- `L ϖ_n` against `wL = max(log μ, L - log μ) / 2`. -/
theorem varpi_wL (S : SZ n k p) :
    varpi n p * v3L n ≤ wL n p ∧ wL n p ≤ varpi n p * v3L n + (28 * v3H p + 12 * Real.log (v3L n)) := by
  have hL := S.L_pos
  have hH := S.H_pos
  have hll := S.logL_ge
  obtain ⟨-, h2, -⟩ := S.mu_sharp
  set X := Real.log (v3Mu n p (v3ACut n p))
  have e : varpi n p * v3L n = max (min X (2 * v3L n - 4 * v3H p - X)) (v3L n - 4 * v3H p - X) / 2 := by
    change max (min (X / v3L n) (2 - 2 * (2 * v3H p / v3L n) - X / v3L n))
      (1 - 2 * (2 * v3H p / v3L n) - X / v3L n) / 2 * v3L n = _
    rw [div_mul_eq_mul_div, max_mul_of_nonneg _ _ hL.le, min_mul_of_nonneg _ _ hL.le]
    have e1 : X / v3L n * v3L n = X := div_mul_cancel₀ _ hL.ne'
    have e2 : (2 - 2 * (2 * v3H p / v3L n) - X / v3L n) * v3L n = 2 * v3L n - 4 * v3H p - X := by
      field_simp; ring
    have e3 : (1 - 2 * (2 * v3H p / v3L n) - X / v3L n) * v3L n = v3L n - 4 * v3H p - X := by
      field_simp; ring
    rw [e1, e2, e3]
  rw [e]
  unfold wL
  constructor
  · refine div_le_div_of_nonneg_right (max_le_max (min_le_left _ _) (by linarith)) (by norm_num)
  · have h3 : X - (56 * v3H p + 24 * Real.log (v3L n)) ≤ min X (2 * v3L n - 4 * v3H p - X) := by
      refine le_min (by linarith) (by linarith)
    have h4 := h3.trans (le_max_left _ (v3L n - 4 * v3H p - X))
    have h5 := le_max_right (min X (2 * v3L n - 4 * v3H p - X)) (v3L n - 4 * v3H p - X)
    have h6 : max X (v3L n - X) ≤ max (min X (2 * v3L n - 4 * v3H p - X)) (v3L n - 4 * v3H p - X)
        + (56 * v3H p + 24 * Real.log (v3L n)) := max_le (by linarith) (by linarith)
    linarith

theorem wL_half (S : SZ n k p) : v3L n / 4 ≤ wL n p ∧ wL n p ≤ 51 / 100 * v3L n := by
  have hL := S.L_pos
  have h1 := S.mu_a.2
  have h2 := S.mu_a.1
  unfold wL
  set X := Real.log (v3Mu n p (v3ACut n p))
  constructor
  · have := le_max_left X (v3L n - X); have := le_max_right X (v3L n - X); linarith
  · have : max X (v3L n - X) ≤ 102 / 100 * v3L n := max_le (by linarith) (by linarith)
    linarith

/-- **Phase-sensitive variance bound**: `∑_u μ_u P_u² ≤ n^{2ϖ + 2κ + o(1)}`. -/
theorem prices_phase (S : SZ n k p) {κ : ℝ} (hκ : 0 ≤ κ) (hQ : ∀ u ≤ v3ACut n p,
    (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ ≤ Real.exp (κ * v3L n)) :
    ∑ u ∈ sz n p, v3Mu n p u * price n k p u ^ 2
      ≤ Real.exp (2 * wL n p + 2 * κ * v3L n + 26 * v3H p + 16 * Real.log (v3L n)) := by
  have hL := S.L_pos
  have hL1 := S.hL
  have hH := S.H_pos
  have hll := S.logL_ge
  obtain ⟨m1, m2, m3⟩ := S.mu_sharp
  obtain ⟨n1, n2, n3⟩ := S.sizes_ne
  have ha := S.a_nat
  have han := S.aCut_loc.2.2.2
  have hκL : 0 ≤ 2 * κ * v3L n := by positivity
  have hmu : ∀ u ∈ sz n p, 0 < v3Mu n p u := fun u hu => S.mu_pos ((sz_le hu).trans han)
  -- second form of the bound
  have hB : ∀ u ∈ sz n p, v3Mu n p u * price n k p u ^ 2
      ≤ Real.exp (2 * v3L n + 2 * κ * v3L n + 10 - Real.log (v3Mu n p u)) := by
    intro u hu
    have h1 := S.mu_price hQ hu
    have h0 := (S.price_bounds hu).1
    have hm := hmu u hu
    have hT := S.T_ge.2
    have hT0 := S.T_pos
    have e10 : (6400 : ℝ) ≤ Real.exp 10 := by
      have h3 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (6400 : ℝ) ≤ 2.7 ^ 10 := by norm_num
        _ ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h3 _
        _ = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
    calc v3Mu n p u * price n k p u ^ 2 = (v3Mu n p u * price n k p u) ^ 2 / v3Mu n p u := by field_simp
      _ ≤ (80 * n * Real.exp (κ * v3L n)) ^ 2 / v3Mu n p u := by
          have h2 : v3Mu n p u * price n k p u ≤ 80 * n * Real.exp (κ * v3L n) := h1.trans (by gcongr)
          have h3 : 0 ≤ v3Mu n p u * price n k p u := by positivity
          gcongr
      _ = 6400 * (n * n * (Real.exp (κ * v3L n) * Real.exp (κ * v3L n))) / v3Mu n p u := by ring
      _ ≤ Real.exp 10 * (n * n * (Real.exp (κ * v3L n) * Real.exp (κ * v3L n))) / v3Mu n p u := by gcongr
      _ = _ := by
          rw [Real.exp_sub, Real.exp_log hm, ← S.exp_L, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
            ← Real.exp_add]
          congr 2; ring
  set X := Real.log (v3Mu n p (v3ACut n p)) with hX
  have hw1 : X ≤ 2 * wL n p := by unfold wL; have := le_max_left X (v3L n - X); linarith
  have hw2 : v3L n - X ≤ 2 * wL n p := by unfold wL; have := le_max_right X (v3L n - X); linarith
  set E := 2 * wL n p + 2 * κ * v3L n + 26 * v3H p + 16 * Real.log (v3L n) with hE
  have b1 : v3Mu n p (v3ACut n p) * price n k p (v3ACut n p) ^ 2 ≤ Real.exp (E - 2) := by
    have hu : v3ACut n p ∈ sz n p := by simp [sz]
    obtain ⟨p0, p1, -⟩ := S.price_bounds hu
    have h9 : (3 * v3L n) ^ 2 ≤ Real.exp (3 * Real.log (v3L n)) := by
      rw [show (3 : ℝ) * Real.log (v3L n) = ((3 : ℕ) : ℝ) * Real.log (v3L n) by norm_num,
        Real.exp_natCast_mul, Real.exp_log hL]
      have := pow_pos hL 2; nlinarith
    calc _ ≤ v3Mu n p (v3ACut n p) * (3 * v3L n) ^ 2 := by
          have := hmu _ hu; gcongr
      _ ≤ Real.exp X * Real.exp (3 * Real.log (v3L n)) := by
          rw [hX, Real.exp_log (hmu _ hu)]
          exact mul_le_mul_of_nonneg_left h9 (hmu _ hu).le
      _ ≤ _ := by rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; rw [hE]; linarith
  have b2 : v3Mu n p (v3ACut n p - 1) * price n k p (v3ACut n p - 1) ^ 2 ≤ Real.exp (E - 2) := by
    refine (hB _ (by simp [sz])).trans (Real.exp_le_exp.mpr ?_)
    have := (abs_le.mp m1).1
    rw [hE]; linarith
  have b3 : v3Mu n p (v3ACut n p - 2) * price n k p (v3ACut n p - 2) ^ 2 ≤ Real.exp (E - 2) := by
    refine (hB _ (by simp [sz])).trans (Real.exp_le_exp.mpr ?_)
    have := (abs_le.mp (S.mu_next (r := 2) le_rfl)).1
    push_cast at this
    rw [hE]; linarith
  have e3 : ∑ u ∈ sz n p, v3Mu n p u * price n k p u ^ 2
      = v3Mu n p (v3ACut n p) * price n k p (v3ACut n p) ^ 2
        + (v3Mu n p (v3ACut n p - 1) * price n k p (v3ACut n p - 1) ^ 2
          + v3Mu n p (v3ACut n p - 2) * price n k p (v3ACut n p - 2) ^ 2) := by
    unfold sz
    rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_insert (by simp [n3]), Finset.sum_singleton]
  rw [e3]
  have e4 : 3 * Real.exp (E - 2) ≤ Real.exp E := by
    rw [Real.exp_sub, mul_div_assoc', div_le_iff₀ (Real.exp_pos _)]
    have h5 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
    nlinarith [Real.exp_pos E]
  linarith

/-- **`Var_I(log R) ≤ n^{2ϖ + 2κ + o(1)}`.** -/
theorem var_phase (S : SZ n k p) {κ : ℝ} (hκ : 0 ≤ κ) (hQ : ∀ u ≤ v3ACut n p,
    (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ ≤ Real.exp (κ * v3L n)) :
    prodVar (labels n (v3ACut n p)) (lr p) (fun Y => Real.log (ZZ n k p Y))
      ≤ Real.exp (2 * wL n p + 2 * κ * v3L n + 26 * v3H p + 16 * Real.log (v3L n)) :=
  S.var_prices.1.trans (S.prices_phase hκ hQ)

/-- `A² ≤ ∑_u μ_u P_u²`. -/
theorem AA_prices (S : SZ n k p) : AA n k p ^ 2 ≤ ∑ u ∈ sz n p, v3Mu n p u * price n k p u ^ 2 := by
  obtain ⟨n1, n2, n3⟩ := S.sizes_ne
  have h1 : ∀ u ∈ sz n p, lay n k p u ≤ v3Mu n p u * price n k p u ^ 2 := by
    intro u hu
    have hr := S.rho_pos hu
    unfold lay price
    refine mul_le_mul_of_nonneg_left ?_ (v3Mu_nonneg n u S.hp1.le)
    refine pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) ?_) 2
    have h2 := (S.Qinv_le (sz_le hu)).1
    have h3 : 1 ≤ (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ := by
      refine (one_le_inv₀ h2).mpr ?_
      unfold Qfit
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      exact_mod_cast Nat.descFactorial_le u (Nat.sub_le _ _)
    nlinarith
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [S.AA_sq]
  unfold sz
  rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_insert (by simp [n3]), Finset.sum_singleton]
  have := S.lay_nonneg (v3ACut n p - 2)
  linarith

/-- Deviations of `χ` in `G(n, m)` against deviations in `G(n, p)`. -/
theorem chi_dev_gnm (S : SZ n k p) {z d d' : ℝ} (h : d' + tL n < d) :
    gnmProb n (v3EdgeCount n p) (fun G => d < |chiR G - z|)
      ≤ 2 * gnpProb n p (fun G => d' < |chiR G - z|) + 14 / Real.log (v3L n) := by
  have hm : v3EdgeCount n p ≤ n.choose 2 := by
    have h1 : (v3EdgeCount n p : ℝ) ≤ p * (n.choose 2 : ℝ) :=
      Nat.floor_le (mul_nonneg S.hp0.le (Nat.cast_nonneg _))
    have h2 : p * (n.choose 2 : ℝ) ≤ (n.choose 2 : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) S.hp1.le
    exact_mod_cast h1.trans h2
  have h1 : gnmProb n (v3EdgeCount n p) (fun G => d < |chiR G - z|)
      ≤ gnmProb n (v3EdgeCount n p) (fun G => chiR G ≤ z - d)
        + gnmProb n (v3EdgeCount n p) (fun G => ¬ chiR G ≤ z + d) := by
    refine le_trans (gnmProb_mono _ _ fun G hG => ?_) (gnmProb_union_le n _ _ _)
    rcases lt_abs.mp hG with h2 | h2
    · right; linarith
    · left; linarith
  have h2 := (S.chiR_gnm (z - d)).1
  have h3 := (S.chiR_gnm (z + d)).2
  rw [gnmProb_compl hm] at h1
  have h4 : gnpProb n p (fun G => chiR G ≤ z - d + tL n) ≤ gnpProb n p (fun G => d' < |chiR G - z|) := by
    refine gnpProb_mono S.hp0.le S.hp1.le fun G hG => lt_abs.mpr (Or.inr ?_)
    linarith
  have h5 : 1 - gnpProb n p (fun G => chiR G ≤ z + d - tL n) ≤ gnpProb n p (fun G => d' < |chiR G - z|) := by
    rw [← gnpProb_compl]
    refine gnpProb_mono S.hp0.le S.hp1.le fun G hG => lt_abs.mpr (Or.inl ?_)
    linarith [not_le.mp hG]
  have e : 14 / Real.log (v3L n) = 7 / Real.log (v3L n) + 7 / Real.log (v3L n) := by ring
  linarith

end SZ

/-! ### Part 2: Deviations on a general scale -/

namespace CSeq

variable {N K : ℕ → ℕ} {P : ℕ → ℝ}

/-- If the variance under independent labels is `o(B²)` and `B ≥ A`, then `(𝔉_k - E 𝔉_k) / B → 0` in
probability. -/
theorem dev_of_var (Q : CSeq N K P) {B : ℕ → ℝ} (hB : ∀ j, SZ.AA (N j) (K j) (P j) ≤ B j)
    (hvar : Tendsto (fun j => prodVar (labels (N j) (v3ACut (N j) (P j))) (lr (P j))
      (fun Y => Real.log (SZ.ZZ (N j) (K j) (P j) Y)) / B j ^ 2) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G => η * B j
      < |F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j))|)) atTop (𝓝 0) := by
  have hBpos : ∀ j, 0 < B j := fun j => (Q.S j).AA_pos.trans_le (hB j)
  have hA1 : ∀ j, 1 ≤ B j := fun j =>
    ((Real.one_le_exp (by have := (Q.S j).L_pos; positivity)).trans (Q.S j).AA_ge).trans (hB j)
  let X : ∀ j, Finset (Finset (Fin (N j))) → ℝ := fun j Y =>
    (Real.log (SZ.ZZ (N j) (K j) (P j) Y) - mI (N j) (K j) (P j)) / B j
  let X' : ∀ j, SimpleGraph (Fin (N j)) → ℝ := fun j G =>
    (Phi (N j) (K j) (P j) G - mI (N j) (K j) (P j)) / B j
  have hκ0 : Tendsto (fun j => (N j : ℝ) ^ (5 / 1000 : ℝ) / SZ.AA (N j) (K j) (P j)) atTop (𝓝 0) :=
    Q.div_AA (f := fun j => (N j : ℝ) ^ (5 / 1000 : ℝ)) (fun j => by positivity) fun j => by
      rw [npow (Q.S j)]
      refine Real.exp_le_exp.mpr ?_
      have := (Q.S j).L_pos; linarith
  have hκ : Tendsto (fun j => (N j : ℝ) ^ (5 / 1000 : ℝ) / B j) atTop (𝓝 0) :=
    squeeze_zero (fun j => div_nonneg (by positivity) (hBpos j).le)
      (fun j => div_le_div_of_nonneg_left (by positivity) (Q.S j).AA_pos (hB j)) hκ0
  have hT : ∀ (g : ℝ → ℝ) (c : ℝ), ContDiff ℝ 2 g → (∀ z, |deriv g z| ≤ c) →
      (∀ z, |deriv (deriv g) z| ≤ c) → ∀ j,
      |Ew (gnpWeight (N j) (P j)) (fun ω => g (X' j ω)) - Ew (lw (N j) (P j)) (fun ω => g (X j ω))|
        ≤ 2 * c * ((N j : ℝ) ^ (5 / 1000 : ℝ) / B j) := by
    intro g c hg h1 h2 j
    obtain ⟨g1, g2, g3⟩ := scaled_test hg h1 h2 (mI (N j) (K j) (P j)) (hA1 j)
    have h3 := (Q.S j).transfer g1 g2 g3
    rw [listExp_eq (Q.S j).a_nat] at h3
    rw [Ew_lw]
    refine h3.trans (le_of_eq ?_)
    ring
  have hch : ∀ t > 0, Tendsto (fun j => Pw (lw (N j) (P j)) (fun Y => t < |X j Y|)) atTop (𝓝 0) := by
    intro t ht
    have h1 := hvar.div_const (t ^ 2)
    rw [zero_div] at h1
    refine squeeze_zero (fun j => Pw_nonneg (Q.S j).lw_isPW _) (fun j => ?_) h1
    have hA := hBpos j
    refine (Pw_cheb (Q.S j).lw_isPW _ ht).trans (div_le_div_of_nonneg_right (le_of_eq ?_) (by positivity))
    rw [Ew_lw, prodVar_eq, eq_div_iff (by positivity)]
    unfold SZ.EI
    rw [mul_comm, ← pe_mul]
    refine pe_congr fun Y _ => ?_
    simp only [X]
    change _ = (_ - mI (N j) (K j) (P j)) ^ 2
    field_simp
  obtain ⟨g, c, g1, g2, g3, g4, g5, g6⟩ := exists_step (η / 4) (show 0 < η / 4 by linarith)
  obtain ⟨f, d, f1, f2, f3, f4, f5, f6⟩ := exists_step (-(η / 2)) (show 0 < η / 4 by linarith)
  have hup : ∀ j, Pw (gnpWeight (N j) (P j)) (fun G => η / 2 < |X' j G|)
      ≤ 2 * Pw (lw (N j) (P j)) (fun Y => η / 8 < |X j Y|)
        + (2 * c + 2 * d) * ((N j : ℝ) ^ (5 / 1000 : ℝ) / B j) := by
    intro j
    have w1 := (Q.S j).gw_isPW
    have w2 := (Q.S j).lw_isPW
    have a1 := (abs_le.mp (hT g c g1 g2 g3 j)).1
    have a2 := (abs_le.mp (hT f d f1 f2 f3 j)).2
    have b1 : Pw (gnpWeight (N j) (P j)) (fun G => η / 2 < |X' j G|)
        ≤ (1 - Ew (gnpWeight (N j) (P j)) (fun ω => g (X' j ω)))
          + Ew (gnpWeight (N j) (P j)) (fun ω => f (X' j ω)) := by
      have e : (1 - Ew (gnpWeight (N j) (P j)) (fun ω => g (X' j ω)))
          + Ew (gnpWeight (N j) (P j)) (fun ω => f (X' j ω))
          = Ew (gnpWeight (N j) (P j)) (fun ω => (1 - g (X' j ω)) + f (X' j ω)) := by
        unfold Ew
        nth_rewrite 1 [← w1.one]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [e, Pw_eq]
      refine Ew_mono w1 fun ω => ?_
      split_ifs with hc
      · rcases lt_abs.mp hc with h | h
        · rw [g6 _ (by linarith)]; linarith [(f4 (X' j ω)).1]
        · rw [f5 _ (by linarith)]; linarith [(g4 (X' j ω)).2]
      · linarith [(f4 (X' j ω)).1, (g4 (X' j ω)).2]
    have b2 : 1 - Ew (lw (N j) (P j)) (fun ω => g (X j ω))
        ≤ Pw (lw (N j) (P j)) (fun Y => η / 8 < |X j Y|) := by
      have e : 1 - Ew (lw (N j) (P j)) (fun ω => g (X j ω))
          = Ew (lw (N j) (P j)) (fun ω => 1 - g (X j ω)) := by
        unfold Ew
        nth_rewrite 1 [← w2.one]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [e, Pw_eq]
      refine Ew_mono w2 fun ω => ?_
      split_ifs with hc
      · linarith [(g4 (X j ω)).1]
      · rw [g5 _ (by linarith [(abs_le.mp (not_lt.mp hc)).2])]; norm_num
    have b3 : Ew (lw (N j) (P j)) (fun ω => f (X j ω)) ≤ Pw (lw (N j) (P j)) (fun Y => η / 8 < |X j Y|) := by
      rw [Pw_eq]
      refine Ew_mono w2 fun ω => ?_
      split_ifs with hc
      · exact (f4 _).2
      · rw [f6 _ (by linarith [(abs_le.mp (not_lt.mp hc)).1])]
    linarith
  have hX' : Tendsto (fun j => Pw (gnpWeight (N j) (P j)) (fun G => η / 2 < |X' j G|)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => Pw_nonneg (Q.S j).gw_isPW _) hup ?_
    simpa using ((hch (η / 8) (by linarith)).const_mul 2).add (hκ.const_mul (2 * c + 2 * d))
  have hfin := hX'.add (Q.phi_F_close (η / 2) (by linarith))
  rw [add_zero] at hfin
  refine squeeze_zero (fun j => Pw_nonneg (Q.S j).gw_isPW _) (fun j => ?_) hfin
  refine le_trans ?_ (Pw_union (Q.S j).gw_isPW _ _)
  refine Pw_mono (Q.S j).gw_isPW fun G hG => ?_
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  obtain ⟨c1, c2⟩ := hc
  have hA := (Q.S j).AA_pos
  have hBj := hBpos j
  simp only [X'] at c1
  rw [abs_div, abs_of_pos hBj, div_le_iff₀ hBj] at c1
  rw [← sub_div, abs_div, abs_of_pos hA, div_le_iff₀ hA] at c2
  have h1 : η / 2 * SZ.AA (N j) (K j) (P j) ≤ η / 2 * B j := mul_le_mul_of_nonneg_left (hB j) (by linarith)
  have h2 := abs_sub_abs_le_abs_sub
    (F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j)))
    (Phi (N j) (K j) (P j) G - mI (N j) (K j) (P j))
  have h3 := abs_sub_comm (F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j)))
    (Phi (N j) (K j) (P j) G - mI (N j) (K j) (P j))
  linarith

end CSeq

/-! ### Part 3: Upper bound (12) -/

namespace RSeq

variable {N : ℕ → ℕ} {P : ℕ → ℝ}

/-- `c L` beats `C₁ H + C₂ log L + κ L` when `κ → 0`. -/
theorem lin_ev (Q : RSeq N P) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ j in atTop, 100 * v3H (P j) + 100 * Real.log (v3L (N j)) + κ j * v3L (N j) + 100
      ≤ c * v3L (N j) := by
  have h1 := Q.base.poly_ev (show 0 < min c 1 by positivity)
  have h2 := hκ.eventually (Iic_mem_nhds (show (0 : ℝ) < c / 4 by positivity))
  have h3 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h4 := (h3.comp Q.hL).eventually (Iic_mem_nhds (show (0 : ℝ) < c / 400 by positivity))
  filter_upwards [h1, h2, h4, Q.hL.eventually_ge_atTop (400 / c)] with j j1 j2 j3 j4
  have hL := (Q.R j).sz_k0.L_pos
  have m1 := min_le_left c 1
  have j2' : κ j ≤ c / 4 := j2
  have j3' : Real.log (v3L (N j)) / v3L (N j) ≤ c / 400 := j3
  rw [div_le_iff₀ hL] at j3'
  rw [div_le_iff₀ hc] at j4
  have a1 : v3H (P j) ≤ c / 1000 * v3L (N j) := j1.2.trans (by gcongr)
  have a2 : κ j * v3L (N j) ≤ c / 4 * v3L (N j) := by gcongr
  linarith

/-- **Upper bound (12) of Theorem 1.10 for `G(n, p)`, small `ε`.** -/
theorem width_upper_gnp (Q : RSeq N P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 8) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      Real.exp ((varpi (N j) (P j) + ε) * v3L (N j)) < |chiR G - center 3000 (N j) (P j)|)) atTop (𝓝 0) := by
  set d : ℕ → ℝ := fun j => Real.exp ((varpi (N j) (P j) + ε) * v3L (N j)) with hd
  have hdpos : ∀ j, 0 < d j := fun j => Real.exp_pos _
  -- the shift is admissible
  have hsm : ∀ j, |d j| ≤ N j / v3L (N j) ^ 10 / 2 := by
    intro j
    have S := (Q.R j).sz_k0
    have hL := S.L_pos
    rw [abs_of_pos (hdpos j), div_div, le_div_iff₀ (by positivity)]
    have h1 := S.varpi_wL.1
    have h2 := S.wL_half.2
    have h3 := S.Lpow (i := 10) (by norm_num)
    have h4 : (2 : ℝ) ≤ Real.exp (v3L (N j) / 10 ^ 20) := by
      have := Real.add_one_le_exp (v3L (N j) / 10 ^ 20); have := S.hL; linarith
    calc d j * (v3L (N j) ^ 10 * 2)
        ≤ Real.exp (64 / 100 * v3L (N j)) * (Real.exp (v3L (N j) / 10 ^ 20) * Real.exp (v3L (N j) / 10 ^ 20)) := by
          refine mul_le_mul (Real.exp_le_exp.mpr ?_) (mul_le_mul h3 h4 (by norm_num) (Real.exp_pos _).le)
            (by positivity) (Real.exp_pos _).le
          have : ε * v3L (N j) ≤ 1 / 8 * v3L (N j) := by gcongr
          linarith
      _ ≤ Real.exp (v3L (N j)) := by
          rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      _ = _ := S.exp_L
  have hsm' : ∀ j, |-(d j)| ≤ N j / v3L (N j) ^ 10 / 2 := fun j => by rw [abs_neg]; exact hsm j
  -- fluctuations at any admissible sequence of integers
  have hκ : Tendsto (fun j => 5 / v3H (P j) ^ 3) atTop (𝓝 0) := CSeq.inv_H3 hH
  have hev := Q.lin_ev (κ := fun j => 2 * (5 / v3H (P j) ^ 3)) (by simpa using hκ.const_mul 2)
    (show 0 < ε / 2 by positivity)
  have key : ∀ K : ℕ → ℕ, CSeq N K P → Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      d j / 4 < |F (N j) (K j) (P j) G - gnpExp (N j) (P j) (F (N j) (K j) (P j))|)) atTop (𝓝 0) := by
    intro K QK
    set B : ℕ → ℝ := fun j => max (SZ.AA (N j) (K j) (P j)) (Real.exp ((varpi (N j) (P j) + ε / 2) * v3L (N j)))
      with hBd
    have hBv : ∀ᶠ j in atTop, B j ≤ d j / 4 ∧ prodVar (labels (N j) (v3ACut (N j) (P j))) (lr (P j))
        (fun Y => Real.log (SZ.ZZ (N j) (K j) (P j) Y)) / B j ^ 2 ≤ Real.exp (-(ε / 2 * v3L (N j))) := by
      filter_upwards [hev] with j hj
      have S := QK.S j
      have hL := S.L_pos
      have hH0 := S.H_pos
      have hll := S.logL_ge
      have hQ : ∀ u ≤ v3ACut (N j) (P j), (Qfit (N j) (N j - v3ACut (N j) (P j) * m0 (N j) (P j)) u)⁻¹
          ≤ Real.exp (5 / v3H (P j) ^ 3 * v3L (N j)) := fun u hu => S.Qinv_H hu
      have hκ0 : 0 ≤ 5 / v3H (P j) ^ 3 := by positivity
      have hw := S.varpi_wL.2
      set β := (varpi (N j) (P j) + ε / 2) * v3L (N j) with hβ
      have hbound : 2 * SZ.wL (N j) (P j) + 2 * (5 / v3H (P j) ^ 3) * v3L (N j) + 26 * v3H (P j)
          + 16 * Real.log (v3L (N j)) ≤ 2 * β - ε / 2 * v3L (N j) := by
        have e : 2 * β - ε / 2 * v3L (N j) = 2 * (varpi (N j) (P j) * v3L (N j)) + ε / 2 * v3L (N j) := by
          rw [hβ]; ring
        rw [e]; linarith
      have hAB : SZ.AA (N j) (K j) (P j) ≤ Real.exp β := by
        refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
        refine (S.AA_prices.trans (S.prices_phase hκ0 hQ)).trans ?_
        rw [← Real.exp_natCast_mul]
        refine Real.exp_le_exp.mpr ?_
        have : 0 ≤ ε / 2 * v3L (N j) := by positivity
        push_cast; linarith
      have hBj : B j = Real.exp β := max_eq_right hAB
      rw [hBj]
      constructor
      · have h4 : (4 : ℝ) ≤ Real.exp (ε / 2 * v3L (N j)) := by
          have := Real.add_one_le_exp (ε / 2 * v3L (N j))
          have : 0 ≤ 2 * (5 / v3H (P j) ^ 3) * v3L (N j) := by positivity
          linarith
        have e : d j = Real.exp β * Real.exp (ε / 2 * v3L (N j)) := by
          rw [hd, ← Real.exp_add]; rw [hβ]; ring
        rw [e]; nlinarith [Real.exp_pos β]
      · rw [div_le_iff₀ (by positivity), ← Real.exp_natCast_mul, ← Real.exp_add]
        refine (S.var_phase hκ0 hQ).trans (Real.exp_le_exp.mpr ?_)
        push_cast; linarith
    have h0 : Tendsto (fun j => prodVar (labels (N j) (v3ACut (N j) (P j))) (lr (P j))
        (fun Y => Real.log (SZ.ZZ (N j) (K j) (P j) Y)) / B j ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun j =>
        div_nonneg (prodVar_nonneg (QK.S j).prob01 _) (sq_nonneg _)) (hBv.mono fun j hj => hj.2)
        (QK.exp_neg_L (show 0 < ε / 2 by positivity))
    have h1 := QK.dev_of_var (B := B) (fun j => le_max_left _ _) h0 one_pos
    refine squeeze_zero' (Eventually.of_forall fun j =>
      gnpProb_nonneg (QK.S j).hp0.le (QK.S j).hp1.le _) ?_ h1
    filter_upwards [hBv] with j hj
    refine gnpProb_mono (QK.S j).hp0.le (QK.S j).hp1.le fun G hG => ?_
    rw [one_mul]; exact hj.1.trans_lt hG
  have Qp : CSeq N (fun j => ⌊center 3000 (N j) (P j) + d j⌋₊) P := ⟨fun j => ((Q.R j).at_shift (hsm j)).1, Q.hL⟩
  have Qm : CSeq N (fun j => ⌊center 3000 (N j) (P j) + -(d j)⌋₊) P :=
    ⟨fun j => ((Q.R j).at_shift (hsm' j)).1, Q.hL⟩
  have hlim := ((key _ Qp).add (key _ Qm)).add (Qp.errs.1.add Qp.errs.2)
  simp only [add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun j =>
    gnpProb_nonneg (Q.R j).hp0.le (Q.R j).hp1.le _) ?_ hlim
  filter_upwards [hev] with j hj
  have S := (Q.R j).sz_k0
  have hL := S.L_pos
  have hL1 := S.hL
  have hp0 := S.hp0.le
  have hp1 := S.hp1.le
  have hD := S.D_bounds.1
  -- `d` is large
  have hdL : 8 * v3L (N j) ^ 12 ≤ d j := by
    have h1 := S.varpi_wL.2
    have h2 := S.wL_half.1
    have h3 := S.HL
    have h4 := S.logL
    have h5 := S.Lpow (i := 12) (by norm_num)
    have h6 := S.Lpow (i := 1) (by norm_num)
    rw [pow_one] at h6
    calc 8 * v3L (N j) ^ 12 ≤ Real.exp (v3L (N j) / 10 ^ 20) * Real.exp (v3L (N j) / 10 ^ 20) := by
          gcongr; linarith
      _ ≤ d j := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have : 0 ≤ ε * v3L (N j) := by positivity
          rw [add_mul]; linarith
  have hL12 : 1000 ≤ v3L (N j) ^ 12 := by
    have : v3L (N j) ≤ v3L (N j) ^ 12 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hsmall : 1 + 11 / v3L (N j) * (d j + 4) ≤ d j / 4 := by
    have : 11 / v3L (N j) ≤ 1 / 100 := by rw [div_le_div_iff₀ hL (by norm_num)]; linarith
    have h1 : 11 / v3L (N j) * (d j + 4) ≤ 1 / 100 * (d j + 4) := by gcongr
    linarith
  have hDd : d j ≤ v3D (N j) (P j) * d j := le_mul_of_one_le_left (hdpos j).le hD
  have hDs := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ v3D (N j) (P j) by linarith)
  -- upper side
  have a1 : gnpProb (N j) (P j) (fun G => ¬ chiR G ≤ center 3000 (N j) (P j) + d j)
      ≤ gnpProb (N j) (P j) (fun G => d j / 4 < |F (N j) ⌊center 3000 (N j) (P j) + d j⌋₊ (P j) G
          - gnpExp (N j) (P j) (F (N j) ⌊center 3000 (N j) (P j) + d j⌋₊ (P j))|)
        + 5 * Real.exp (-(1 / 1000) * v3L (N j)) := by
    have h3 : 0 ≤ center 3000 (N j) (P j) + d j := by
      by_contra h
      have h4 : ⌊center 3000 (N j) (P j) + d j⌋₊ = 0 := Nat.floor_of_nonpos (not_le.mp h).le
      have := (Qp.S j).hk
      omega
    have h5 := (Qp.S j).chi_prob_ge
    have h6 := (abs_le.mp ((Q.R j).at_shift (hsm j)).2.1).1
    rw [abs_of_pos (hdpos j)] at h6
    simp only [← chiR_le _ h3] at h5
    rw [gnpProb_compl]
    have h7 : gnpProb (N j) (P j) (fun G => F (N j) ⌊center 3000 (N j) (P j) + d j⌋₊ (P j) G < v3L (N j) ^ 12)
        ≤ gnpProb (N j) (P j) (fun G => d j / 4 < |F (N j) ⌊center 3000 (N j) (P j) + d j⌋₊ (P j) G
          - gnpExp (N j) (P j) (F (N j) ⌊center 3000 (N j) (P j) + d j⌋₊ (P j))|) := by
      refine gnpProb_mono hp0 hp1 fun G hG => lt_abs.mpr (Or.inr ?_)
      linarith
    linarith
  -- lower side
  have a2 : gnpProb (N j) (P j) (fun G => chiR G ≤ center 3000 (N j) (P j) + -(d j))
      ≤ gnpProb (N j) (P j) (fun G => d j / 4 < |F (N j) ⌊center 3000 (N j) (P j) + -(d j)⌋₊ (P j) G
          - gnpExp (N j) (P j) (F (N j) ⌊center 3000 (N j) (P j) + -(d j)⌋₊ (P j))|)
        + 3 / Real.log (v3L (N j)) := by
    have h3 : 0 ≤ center 3000 (N j) (P j) + -(d j) := by
      by_contra h
      have h4 : ⌊center 3000 (N j) (P j) + -(d j)⌋₊ = 0 := Nat.floor_of_nonpos (not_le.mp h).le
      have := (Qm.S j).hk
      omega
    have h5 := (Qm.S j).chi_prob_le
    have h6 := (abs_le.mp ((Q.R j).at_shift (hsm' j)).2.1).2
    rw [abs_neg, abs_of_pos (hdpos j)] at h6
    simp only [← chiR_le _ h3] at h5
    rw [← gnpProb_compl] at h5
    have h7 : gnpProb (N j) (P j) (fun G => ¬ F (N j) ⌊center 3000 (N j) (P j) + -(d j)⌋₊ (P j) G < -v3L (N j) ^ 12)
        ≤ gnpProb (N j) (P j) (fun G => d j / 4 < |F (N j) ⌊center 3000 (N j) (P j) + -(d j)⌋₊ (P j) G
          - gnpExp (N j) (P j) (F (N j) ⌊center 3000 (N j) (P j) + -(d j)⌋₊ (P j))|) := by
      refine gnpProb_mono hp0 hp1 fun G hG => lt_abs.mpr (Or.inl ?_)
      linarith [not_lt.mp hG]
    linarith
  have a3 : gnpProb (N j) (P j) (fun G => d j < |chiR G - center 3000 (N j) (P j)|)
      ≤ gnpProb (N j) (P j) (fun G => ¬ chiR G ≤ center 3000 (N j) (P j) + d j)
        + gnpProb (N j) (P j) (fun G => chiR G ≤ center 3000 (N j) (P j) + -(d j)) := by
    refine le_trans (gnpProb_mono hp0 hp1 fun G hG => ?_) (gnpProb_union_le hp0 hp1 _ _)
    rcases lt_abs.mp hG with h2 | h2
    · left; linarith
    · right; linarith
  linarith

/-- **Upper bound (12) of Theorem 1.10 in both models**, with the centre `z_n`, for every `ε > 0`. -/
theorem width_upper (Q : RSeq N P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop) {ε : ℝ} (hε : 0 < ε)
    (M : V3Model) :
    Tendsto (fun j => v3Prob M (N j) (P j) (fun G =>
      Real.exp ((varpi (N j) (P j) + ε) * v3L (N j)) < |chiR G - center 3000 (N j) (P j)|)) atTop (𝓝 0) := by
  set ε' := min (ε / 2) (1 / 8) with hε'
  have h1 : 0 < ε' := lt_min (by positivity) (by norm_num)
  have h2 : ε' ≤ ε / 2 := min_le_left _ _
  have h := Q.width_upper_gnp hH h1 (min_le_right _ _)
  have hlt : ∀ᶠ j in atTop, Real.exp ((varpi (N j) (P j) + ε') * v3L (N j)) + tL (N j)
      < Real.exp ((varpi (N j) (P j) + ε) * v3L (N j)) := by
    filter_upwards [Q.lin_ev (κ := fun _ => 0) tendsto_const_nhds (show 0 < ε / 2 by positivity)] with j hj
    have S := (Q.R j).sz_k0
    have hL := S.L_pos
    have hL1 := S.hL
    have hH0 := S.H_pos
    have hll := S.logL_ge
    have a1 := S.varpi_wL.2
    have a2 := S.wL_half.1
    have a3 := S.HL
    have a4 := S.logL
    set x := Real.exp ((varpi (N j) (P j) + ε') * v3L (N j)) with hx
    have a5 : 2 * x ≤ Real.exp ((varpi (N j) (P j) + ε) * v3L (N j)) := by
      have a6 : (2 : ℝ) ≤ Real.exp (ε / 2 * v3L (N j)) := by
        have := Real.add_one_le_exp (ε / 2 * v3L (N j)); linarith
      calc 2 * x ≤ Real.exp (ε / 2 * v3L (N j)) * x := by gcongr
        _ ≤ _ := by
          rw [hx, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have : ε' * v3L (N j) ≤ ε / 2 * v3L (N j) := by gcongr
          rw [add_mul, add_mul]; linarith
    have a7 : (tL (N j) : ℝ) < x := by
      have b1 := Nat.ceil_lt_add_one (show 0 ≤ v3L (N j) ^ 5 by positivity)
      have b2 := S.Lpow (i := 6) (by norm_num)
      have b3 : 1 ≤ v3L (N j) ^ 5 := one_le_pow₀ (by linarith)
      have b4 : v3L (N j) ^ 5 + 1 ≤ v3L (N j) ^ 6 := by
        calc _ ≤ 2 * v3L (N j) ^ 5 := by linarith
          _ ≤ v3L (N j) * v3L (N j) ^ 5 := by gcongr; linarith
          _ = _ := by ring
      refine (b1.trans_le (b4.trans b2)).trans_le (Real.exp_le_exp.mpr ?_)
      have : 0 ≤ ε' * v3L (N j) := by positivity
      rw [add_mul]; linarith
    linarith
  cases M with
  | gnp =>
    refine squeeze_zero' (Eventually.of_forall fun j =>
      gnpProb_nonneg (Q.R j).hp0.le (Q.R j).hp1.le _) ?_ h
    filter_upwards [hlt] with j hj
    refine gnpProb_mono (Q.R j).hp0.le (Q.R j).hp1.le fun G hG => lt_of_le_of_lt ?_ hG
    have : (0 : ℝ) ≤ tL (N j) := Nat.cast_nonneg _
    linarith
  | gnm =>
    have h3 := (h.const_mul 2).add (Q.inv_logL 14)
    simp only [mul_zero, add_zero] at h3
    refine squeeze_zero' (Eventually.of_forall fun j => gnmProb_nonneg _ _ _) ?_ h3
    filter_upwards [hlt] with j hj
    exact (Q.R j).sz_k0.chi_dev_gnm hj

end RSeq

end ChiGnpE2E.Corr
