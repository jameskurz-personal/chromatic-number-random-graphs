module

public import ChiGnpE2E.V3CorrTyp
public import ChiGnpE2E.V3CorrVar
import Mathlib.Tactic

/-!
# The Normal Limit for Bounded `H` (`V3CorrDisc`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proposition 16.5 and Theorem 1.11(c) of Paper 13 v4, for phases in `(0.002, 1)` and any `H ≥ 6` in the corridor.
* `Mid.layerC`: the increments divided by `ρ̂` are close to `1` in mean square;
* `CSeq.clt_discrete`: `(𝔉_k - E 𝔉_k) / Â → N(0, 1)` with `Â² = ∑_{u ∈ {a, a-1}} μ_u log²(1 + ρ̂_u)`;
* `RSeq.chi_discrete`: `(χ - z) / σ̂ → N(0, 1)` in `G(n, p)` and `G(n, ⌊pN⌋)`, for `σ̂ = Â / D` at `⌊z⌋`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- The error in Proposition 16.5. -/
noncomputable def errH (n : ℕ) (κ p : ℝ) : ℝ :=
  3 * (Real.exp (2 / v3L n) - 1 + 3 * Real.exp (κ * v3L n - v3L n ^ 2)
      + 2 * Real.exp (-((m0 n p - 1 : ℕ) : ℝ) / 10))
    + 3 * (Real.exp (1000 * v3H p * (1 / v3L n)) - 1) ^ 2
      * (Real.exp (2 / v3L n) + 3 * Real.exp (κ * v3L n - v3L n ^ 2))
    + 48 * Real.exp (κ * v3L n) ^ 2 * (3 * Real.exp (-(v3L n ^ 2)))

theorem inv_L_small (S : SZ n k p) : 0 < 1 / v3L n ∧ 1 / v3L n ≤ 1 / 100 ∧ 8 ≤ 1 / v3L n * k := by
  have hL := S.L_pos
  have hL1 := S.hL
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith), ?_⟩
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hL]
  calc 8 * v3L n ≤ v3L n * v3L n := by gcongr; linarith
    _ = v3L n ^ 2 := by ring
    _ ≤ v3L n ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ k := S.k_big

/-- `y_W / 𝒫_W` for the coefficients `ρ̂`, pointwise. -/
theorem yyC_Pf {κ c : ℝ} (S : SZ n k p) (D : Mid n k p κ c) {Y : Finset (Finset (Fin n))}
    (hY : Y ⊆ labels n (v3ACut n p)) {W : Finset (Fin n)} (hW : W ∈ labels n (v3ACut n p)) :
    |yyC n k p (hrho n k p) Y W - Pf n k p Y W|
      ≤ (Real.exp (1000 * v3H p * (1 / v3L n)) - 1) * Pf n k p Y W
        + 4 * Real.exp (κ * v3L n) * qbad n k p (1 / v3L n) Y := by
  obtain ⟨d0, d1, d2⟩ := S.inv_L_small
  set δ := 1 / v3L n with hδ
  set ε := 1000 * v3H p * δ with hε
  have hε0 : 0 ≤ ε := by have := S.H_pos; positivity
  have hu := card_mem_sz hW
  have hρ := S.coef_pos S.coef_hat hu
  have hρ2 := (S.coef_hat W.card hu).1
  have hZ := ZZ_pos n k p Y
  set A := (matchingsIn (m0 n p) Y).filter (fun M => Fits (m0 n p) M W) with hA
  have hset : (matchingsIn (m0 n p) Y).filter (fun M => (∀ U ∈ M, Disjoint U W) ∧ M.card + 1 ≤ m0 n p) = A :=
    Finset.filter_congr fun M _ => Iff.rfl
  have e1 : yyC n k p (hrho n k p) Y W = (∑ M ∈ A, wt n k p (insert W M) / hrho n k p W.card) / ZZ n k p Y := by
    unfold yyC inc
    rw [hset, ← Finset.sum_div]; field_simp
  have e2 : Pf n k p Y W = (∑ M ∈ A, wt n k p M / Qfit n (n - (matchingVerts M).card) W.card) / ZZ n k p Y := rfl
  have hE1 : 1 ≤ Real.exp ε := Real.one_le_exp hε0
  have hterm : ∀ M ∈ A, |wt n k p (insert W M) / hrho n k p W.card
        - wt n k p M / Qfit n (n - (matchingVerts M).card) W.card|
      ≤ (Real.exp ε - 1) * (wt n k p M / Qfit n (n - (matchingVerts M).card) W.card)
        + (if BadT n k p δ M then 4 * Real.exp (κ * v3L n) * wt n k p M else 0) := by
    intro M hM
    obtain ⟨hM1, hfit⟩ := Finset.mem_filter.mp hM
    have hM0 : M ∈ matchingsIn (m0 n p) (labels n (v3ACut n p)) := matchingsIn_mono_fl hY hM1
    obtain ⟨hMΛ, hMd, hMc⟩ := mem_matchingsIn_iff.mp hM0
    have hMs : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)) :=
      mem_matchingsIn_iff.mpr ⟨hMΛ, hMd, hMc.trans S.m0_le_mStar'⟩
    have hc1 : M.card + 1 ≤ mStar n p := hfit.2.trans S.m0_le_mStar'
    obtain ⟨hQ, -, -⟩ := S.Q_pos hM0 (sz_le hu)
    have hw := wt_pos n k p M
    have hw' := wt_pos n k p (insert W M)
    set Q := Qfit n (n - (matchingVerts M).card) W.card
    set ρ := hrho n k p W.card
    have hwQ : 0 ≤ wt n k p M / Q := by positivity
    by_cases hb : BadT n k p δ M
    · rw [ite_eq_left hb]
      have h1 := (S.insert_two hMs hW hfit.1 hc1).2
      have h2 : wt n k p (insert W M) / ρ ≤ 4 * (wt n k p M / Q) := by
        rw [mul_div_assoc', div_le_div_iff₀ hρ hQ]
        have h3 : 2 * rho n k p W.card * wt n k p M ≤ 4 * ρ * wt n k p M :=
          mul_le_mul_of_nonneg_right (by linarith) hw.le
        linarith
      have h4 : wt n k p M / Q ≤ Real.exp (κ * v3L n) * wt n k p M := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (Mid.Qm S D (sz_le hu) hM0) hw.le
      have h5 : 0 ≤ wt n k p (insert W M) / ρ := by positivity
      have h6 : 0 ≤ (Real.exp ε - 1) * (wt n k p M / Q) := mul_nonneg (by linarith) hwQ
      rw [abs_le]; constructor <;> linarith
    · rw [ite_eq_right hb, add_zero]
      obtain ⟨h1, h2⟩ := S.typ_insert d0 d1 d2 hMs hb hW hfit.1 hc1
      have h3 : Real.exp (-ε) * (wt n k p M / Q) ≤ wt n k p (insert W M) / ρ := by
        rw [mul_div_assoc', div_le_div_iff₀ hQ hρ]; linarith
      have h4 : wt n k p (insert W M) / ρ ≤ Real.exp ε * (wt n k p M / Q) := by
        rw [mul_div_assoc', div_le_div_iff₀ hρ hQ]; linarith
      have h5 : 2 - Real.exp ε ≤ Real.exp (-ε) := by
        have h6 := Real.add_one_le_exp (-ε)
        have h7 : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos ε, Real.exp_pos (-ε), sq_nonneg (Real.exp ε - 1)]
      have h8 := mul_le_mul_of_nonneg_right h5 hwQ
      rw [abs_le]; constructor <;> linarith
  rw [e1, e2, ← sub_div, abs_div, abs_of_pos hZ, div_le_iff₀ hZ, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.mul_sum]
  have h9 : ∑ M ∈ A.filter (BadT n k p δ), wt n k p M ≤ qbad n k p δ Y * ZZ n k p Y := by
    unfold qbad
    rw [div_mul_cancel₀ _ hZ.ne']
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun M _ _ => (wt_pos n k p M).le
    exact Finset.filter_subset_filter _ (Finset.filter_subset _ _)
  have h10 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 4 * Real.exp (κ * v3L n) by positivity)
  rw [add_mul, mul_assoc (Real.exp ε - 1), div_mul_cancel₀ _ hZ.ne']
  linarith

/-- **Proposition 16.5 for one layer.** -/
theorem Mid.layerC {κ c : ℝ} (S : SZ n k p) (D : Mid n k p κ c) {u : ℕ} (hu : u ∈ sz n p) :
    ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => (yyC n k p (hrho n k p) Y W - 1) ^ 2)
      ≤ (n.choose u : ℝ) * errH n κ p := by
  have hr := S.prob01
  obtain ⟨h1, h2⟩ := Mid.Pf_ms S D hu
  have h3 := Mid.typ S D
  set ε := 1000 * v3H p * (1 / v3L n) with hε
  set B := Real.exp (κ * v3L n) with hB
  have hpt : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
      EI n p (fun Y => (yyC n k p (hrho n k p) Y W - 1) ^ 2)
      ≤ 3 * EI n p (fun Y => (Pf n k p Y W - 1) ^ 2)
        + 3 * (Real.exp ε - 1) ^ 2 * EI n p (fun Y => Pf n k p Y W ^ 2)
        + 48 * B ^ 2 * EI n p (qbad n k p (1 / v3L n)) := by
    intro W hW
    have hWΛ : W ∈ labels n (v3ACut n p) := by
      rw [labels_eq_setsOf]; exact mem_setsOf.mpr ((Finset.mem_powersetCard.mp hW).2 ▸ hu)
    unfold EI
    rw [← pe_mul, ← pe_mul, ← pe_mul, ← pe_add, ← pe_add]
    refine pe_mono hr fun Y hY => ?_
    have a1 := yyC_Pf S D hY hWΛ
    obtain ⟨q0, q1⟩ := qbad_mem n k p (1 / v3L n) Y
    set P := Pf n k p Y W
    set y := yyC n k p (hrho n k p) Y W
    set q := qbad n k p (1 / v3L n) Y
    have a2 : (y - P) ^ 2 ≤ ((Real.exp ε - 1) * P + 4 * B * q) ^ 2 := by
      rw [← sq_abs (y - P)]; exact pow_le_pow_left₀ (abs_nonneg _) a1 2
    have a3 : q ^ 2 ≤ q := by nlinarith
    have hB0 : 0 ≤ 48 * B ^ 2 := by positivity
    have a4 := mul_le_mul_of_nonneg_left a3 hB0
    -- `(y - 1)² ≤ 3 (P - 1)² + (3/2) (y - P)²`
    have a5 : (y - 1) ^ 2 ≤ 3 * (P - 1) ^ 2 + 3 / 2 * (y - P) ^ 2 := by
      nlinarith [sq_nonneg (2 * (P - 1) - (y - P))]
    have a6 : ((Real.exp ε - 1) * P + 4 * B * q) ^ 2 ≤ 2 * ((Real.exp ε - 1) * P) ^ 2 + 2 * (4 * B * q) ^ 2 := by
      nlinarith [sq_nonneg ((Real.exp ε - 1) * P - 4 * B * q)]
    nlinarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hch : (0 : ℝ) ≤ (n.choose u : ℝ) := Nat.cast_nonneg _
  have b1 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 3 by norm_num)
  have b2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * (Real.exp ε - 1) ^ 2 by positivity)
  have b3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (show 0 ≤ 48 * B ^ 2 by positivity)) hch
  refine (add_le_add (add_le_add b1 b2) b3).trans (le_of_eq ?_)
  unfold errH
  rw [← hε, ← hB]; ring

/-! ### The scale at different `k` -/

theorem band_two (S : SZ n k p) {k' : ℕ} (S' : SZ n k' p) :
    |Real.log k' - Real.log k| + 24 * |(n : ℝ) / k' - (n : ℝ) / k| ≤ 50 / Real.sqrt (v3L n) := by
  have hk := S.k_pos
  have hk' := S'.k_pos
  have hn := S.n_pos
  have hq := S.L_sqrt
  have hsb := S.s0_big
  obtain ⟨a1, a2⟩ := abs_le.mp S.band
  obtain ⟨b1, b2⟩ := abs_le.mp S'.band
  have hb : 1 / Real.sqrt (v3L n) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h1 : |(n : ℝ) / k' - (n : ℝ) / k| ≤ 2 * (1 / Real.sqrt (v3L n)) := by
    rw [abs_le]; constructor <;> linarith
  have x0 : 1 ≤ (n : ℝ) / k := by linarith
  have x0' : 1 ≤ (n : ℝ) / k' := by linarith
  have h2 : |Real.log k' - Real.log k| ≤ |(n : ℝ) / k' - (n : ℝ) / k| := by
    have e1 : Real.log ((n : ℝ) / k) = Real.log n - Real.log k := Real.log_div hn.ne' hk.ne'
    have e2 : Real.log ((n : ℝ) / k') = Real.log n - Real.log k' := Real.log_div hn.ne' hk'.ne'
    have e3 : Real.log k' - Real.log k = Real.log ((n : ℝ) / k) - Real.log ((n : ℝ) / k') := by rw [e1, e2]; ring
    have key : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → Real.log x - Real.log y ≤ |x - y| := by
      intro x y hx hy
      have h3 := Real.log_le_sub_one_of_pos (show 0 < x / y by positivity)
      rw [Real.log_div (by linarith) (by linarith)] at h3
      have h4 : x / y - 1 = (x - y) / y := by field_simp
      have h5 : (x - y) / y ≤ |x - y| := by
        rw [div_le_iff₀ (by linarith)]
        have := le_abs_self (x - y); have := abs_nonneg (x - y); nlinarith
      linarith
    rw [e3, abs_le]
    have k1 := key _ _ x0 x0'
    have k2 := key _ _ x0' x0
    rw [abs_sub_comm] at k1
    constructor <;> linarith
  have e : 50 / Real.sqrt (v3L n) = 25 * (2 * (1 / Real.sqrt (v3L n))) := by ring
  rw [e]; linarith

/-- `Â` hardly depends on `k`. -/
theorem AC_lip (S : SZ n k p) {k' : ℕ} (S' : SZ n k' p) :
    AC n p (hrho n k' p) ≤ Real.exp (50 / Real.sqrt (v3L n)) * AC n p (hrho n k p) := by
  have hδ := S.band_two S'
  set δ := 50 / Real.sqrt (v3L n) with hδd
  have hδ0 : 0 ≤ δ := by have := S.L_sqrt; positivity
  obtain ⟨s1, s2⟩ := S.s_bounds
  obtain ⟨t1, t2⟩ := S'.s_bounds
  have hlay : ∀ u ∈ sz n p, layC n p (hrho n k' p) u ≤ Real.exp δ ^ 2 * layC n p (hrho n k p) u := by
    intro u hu
    have hm := S.mu_pos ((sz_le hu).trans S.aCut_loc.2.2.2)
    have hd := (S.size_dist hu).1
    have r1 := S.coef_pos S.coef_hat hu
    have r2 := S'.coef_pos S'.coef_hat hu
    have p1 := hpi_pos n k p u
    have p2 := hpi_pos n k' p u
    have h1 : |Real.log (hpi n k' p u) - Real.log (hpi n k p u)| ≤ 24 * |(n : ℝ) / k' - (n : ℝ) / k| := by
      rcases le_total ((n : ℝ) / k') ((n : ℝ) / k) with h | h
      · have := S.pi_lipC S.capb.1 S.capb.2.1 (by linarith) h s2 hd
        rw [abs_sub_comm, abs_sub_comm ((n : ℝ) / k'), abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) / k - (n : ℝ) / k')]
        exact this
      · have := S.pi_lipC S.capb.1 S.capb.2.1 (by linarith) h t2 hd
        rw [abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) / k' - (n : ℝ) / k)]
        exact this
    have h2 : hrho n k' p u ≤ Real.exp δ * hrho n k p u := by
      rw [← Real.log_le_log_iff r2 (by positivity), Real.log_mul (Real.exp_pos _).ne' r1.ne', Real.log_exp]
      unfold hrho
      rw [Real.log_div (mul_pos S'.k_pos p2).ne' hm.ne', Real.log_div (mul_pos S.k_pos p1).ne' hm.ne',
        Real.log_mul S'.k_pos.ne' p2.ne', Real.log_mul S.k_pos.ne' p1.ne']
      have := (abs_le.mp h1).2
      have := le_abs_self (Real.log k' - Real.log k)
      linarith
    have h3 : Real.log (1 + hrho n k' p u) ≤ Real.exp δ * Real.log (1 + hrho n k p u) :=
      (Real.log_le_log (by linarith) (by linarith)).trans (log_scale r1.le hδ0)
    unfold layC
    calc _ ≤ v3Mu n p u * (Real.exp δ * Real.log (1 + hrho n k p u)) ^ 2 := by
          have : 0 ≤ Real.log (1 + hrho n k' p u) := Real.log_nonneg (by linarith)
          gcongr
      _ = _ := by ring
  have hA := (S.AC_bounds S.coef_hat).2.2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, S'.AC_sq, S.AC_sq, mul_add]
  exact add_le_add (hlay _ (by simp [sz])) (hlay _ (by simp [sz]))

end SZ

/-! ### Part 2: Sequences -/

namespace CSeq

variable {N K : ℕ → ℕ} {P : ℕ → ℝ}

/-- Phases in a compact part of `(0.002, 1)` satisfy `Mid` with `κ = 0.002`, without any growth of `H`. -/
theorem mid_disc (Q : CSeq N K P) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 100)
    (hlo : ∀ᶠ j in atTop, (1 / 500 + c) * v3L (N j) ≤ Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))))
    (hhi : ∀ᶠ j in atTop, Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))) ≤ (1 - c) * v3L (N j)) :
    ∀ᶠ j in atTop, SZ.Mid (N j) (K j) (P j) (1 / 500) c := by
  filter_upwards [hlo, hhi, Q.poly_ev hc] with j j1 j2 j3
  refine ⟨by norm_num, by norm_num, hc, hc1, fun u hu => ?_, j1, j2, j3.1, j3.2⟩
  refine ((Q.S j).Qinv_le hu).2.trans (Real.exp_le_exp.mpr (by linarith))

theorem errH_zero (Q : CSeq N K P) : Tendsto (fun j => SZ.errH (N j) (1 / 500) (P j)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => Real.exp (2 / v3L (N j))) atTop (𝓝 1) := by
    have h2 := (Q.one_div_L.const_mul 2)
    rw [mul_zero] at h2
    have h3 := (Real.continuous_exp.tendsto _).comp h2
    rw [Real.exp_zero] at h3
    exact h3.congr fun j => by simp only [Function.comp]; congr 1; ring
  have h2 : Tendsto (fun j => Real.exp (1 / 500 * v3L (N j) - v3L (N j) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => (Real.exp_pos _).le) (fun j => ?_)
      (Q.exp_neg_L (show (0 : ℝ) < 1 by norm_num))
    refine Real.exp_le_exp.mpr ?_
    have := (Q.S j).hL
    nlinarith
  have h3 : Tendsto (fun j => Real.exp (-((m0 (N j) (P j) - 1 : ℕ) : ℝ) / 10)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => (Real.exp_pos _).le) (fun j => ?_)
      (Q.exp_neg_L (show (0 : ℝ) < 1 / 100 by norm_num))
    refine Real.exp_le_exp.mpr ?_
    have h1 := (Q.S j).demand_pred.1
    have h2 := (Q.S j).mT_bounds.2.2.2
    have h3 : v3TwoLayerT (N j) (P j) / 1000 ≤ demand (N j) (K j) (P j) (SZ.sz (N j) (P j)) := by
      refine ((Q.S j).dem_T (u := v3ACut (N j) (P j)) (by simp [SZ.sz])).1.trans ?_
      rw [SZ.demand_eq]
      exact Finset.single_le_sum (f := SZ.dem (N j) (K j) (P j)) (fun u _ => ((Q.S j).dem_pos u).le)
        (by simp [SZ.sz])
    unfold SZ.sz at h3
    have := (Q.S j).L_pos
    linarith
  have h4 : Tendsto (fun j => Real.exp (1000 * v3H (P j) * (1 / v3L (N j))) - 1) atTop (𝓝 0) := by
    have h5 : Tendsto (fun j => 1000 * v3H (P j) * (1 / v3L (N j))) atTop (𝓝 0) := by
      have h6 : Tendsto (fun j => 1000 * (1 / Real.sqrt (v3L (N j)))) atTop (𝓝 0) := by
        have h7 := ((Real.tendsto_sqrt_atTop.comp Q.hL).inv_tendsto_atTop).const_mul 1000
        rw [mul_zero] at h7
        exact h7.congr fun j => by simp [one_div]
      refine squeeze_zero (fun j => ?_) (fun j => ?_) h6
      · have := (Q.S j).H_pos; have := (Q.S j).L_pos; positivity
      · have hH := (Q.S j).H_pos
        have hL := (Q.S j).L_pos
        have h8 := (Q.S j).Hpow (i := 2) (by norm_num)
        have h9 : v3H (P j) ≤ Real.sqrt (v3L (N j)) := by
          refine Real.le_sqrt_of_sq_le ?_
          have := pow_pos hH 2; linarith
        have h10 : Real.sqrt (v3L (N j)) * Real.sqrt (v3L (N j)) = v3L (N j) := Real.mul_self_sqrt hL.le
        have h11 : 0 < Real.sqrt (v3L (N j)) := Real.sqrt_pos.mpr hL
        rw [mul_one_div, mul_one_div, div_le_div_iff₀ hL h11]
        nlinarith
    have h6 := (Real.continuous_exp.tendsto _).comp h5
    rw [Real.exp_zero] at h6
    simpa using h6.sub_const 1
  have h5 : Tendsto (fun j => Real.exp (1 / 500 * v3L (N j)) ^ 2 * (3 * Real.exp (-(v3L (N j) ^ 2)))) atTop (𝓝 0) := by
    have h6 := (Q.exp_neg_L (show (0 : ℝ) < 1 by norm_num)).const_mul 3
    rw [mul_zero] at h6
    refine squeeze_zero (fun j => by positivity) (fun j => ?_) h6
    rw [← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have := (Q.S j).hL
    push_cast; nlinarith
  have h := ((((h1.sub_const 1).add (h2.const_mul 3)).add (h3.const_mul 2)).const_mul 3).add
    (((h4.pow 2).const_mul 3).mul (h1.add (h2.const_mul 3)))
  have h' := h.add (h5.const_mul 48)
  refine (h'.congr fun j => ?_).trans (by simp)
  unfold SZ.errH; ring

/-- **Proposition 16.5**: the normal limit of `𝔉_k` with the scale `Â`, for bounded or varying `H ≥ 6`. -/
theorem clt_discrete (Q : CSeq N K P) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 100)
    (hlo : ∀ᶠ j in atTop, (1 / 500 + c) * v3L (N j) ≤ Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))))
    (hhi : ∀ᶠ j in atTop, Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))) ≤ (1 - c) * v3L (N j)) (x : ℝ) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G => F (N j) (K j) (P j) G
        - gnpExp (N j) (P j) (F (N j) (K j) (P j)) ≤ x * SZ.AC (N j) (P j) (SZ.hrho (N j) (K j) (P j))))
      atTop (𝓝 (stdNormalCDF x)) := by
  refine Q.clt_of_linC (R := fun j => SZ.hrho (N j) (K j) (P j)) (fun j => (Q.S j).coef_hat) ?_ x
  have h1 := Q.errH_zero
  have h2 := h1.add (h1.mul ((Q.exp_neg_L (show (0 : ℝ) < 46 / 100 by norm_num)).const_mul 16))
  simp only [mul_zero, add_zero] at h2
  refine squeeze_zero' (Filter.Eventually.of_forall fun j =>
    div_nonneg (prodVar_nonneg (Q.S j).prob01 _) (sq_nonneg _)) ?_ h2
  filter_upwards [Q.mid_disc hc hc1 hlo hhi] with j D
  refine (Q.S j).lin_errC (Q.S j).coef_hat (fun u hu => SZ.Mid.layerC (Q.S j) D ?_)
    (SZ.Mid.layerC (Q.S j) D (by simp [SZ.sz])) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    unfold SZ.sz; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · have h3 : 1 ≤ Real.exp (2 / v3L (N j)) := Real.one_le_exp (by have := (Q.S j).L_pos; positivity)
    unfold SZ.errH
    have h4 : 0 ≤ Real.exp (2 / v3L (N j)) - 1 := by linarith
    positivity

end CSeq

namespace RG

/-- The scale `σ̂ = Â / D` at the integer `⌊z⌋`. -/
noncomputable def hsig (n : ℕ) (p : ℝ) : ℝ := SZ.AC n p (SZ.hrho n (k0 n p) p) / v3D n p

variable {n : ℕ} {p : ℝ}

theorem hsig_bounds (R : RG 3000 n p) : sig n p / 2 ≤ hsig n p ∧ hsig n p ≤ 2 * sig n p ∧ 0 < hsig n p := by
  have S := R.sz_k0
  obtain ⟨h1, h2, h3⟩ := S.AC_bounds S.coef_hat
  have hD := R.sig_facts.1
  unfold sig hsig
  refine ⟨?_, ?_, by positivity⟩
  · rw [div_right_comm]; exact div_le_div_of_nonneg_right h1 hD.le
  · rw [mul_div_assoc']; exact div_le_div_of_nonneg_right h2 hD.le

end RG

namespace RSeq

variable {N : ℕ → ℕ} {P : ℕ → ℝ}

theorem sub (Q : RSeq N P) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : RSeq (N ∘ φ) (P ∘ φ) :=
  ⟨fun j => Q.R (φ j), Q.hL.comp hφ⟩

/-- **Limit laws in both models on a general scale** `s ≥ σ / 4`. -/
theorem both_scale (Q : RSeq N P) {s : ℕ → ℝ} (hs : ∀ j, RG.sig (N j) (P j) / 4 ≤ s j) {x c : ℝ}
    (h : ∀ d : ℕ → ℝ, Tendsto (fun j => d j / s j) atTop (𝓝 x) →
      Tendsto (fun j => gnpProb (N j) (P j) (fun G => chiR G ≤ center 3000 (N j) (P j) + d j)) atTop (𝓝 c))
    (M : V3Model) {d : ℕ → ℝ} (hd : Tendsto (fun j => d j / s j) atTop (𝓝 x)) :
    Tendsto (fun j => v3Prob M (N j) (P j) (fun G => chiR G ≤ center 3000 (N j) (P j) + d j)) atTop (𝓝 c) := by
  have hts : Tendsto (fun j => (tL (N j) : ℝ) / s j) atTop (𝓝 0) := by
    have h1 := Q.tL_sig.const_mul 4
    rw [mul_zero] at h1
    refine squeeze_zero (fun j => ?_) (fun j => ?_) h1
    · have := (Q.R j).sig_facts.2.2.1; have := hs j
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    · have h2 := (Q.R j).sig_facts.2.2.1
      have h3 := hs j
      have h4 : 0 < s j := by linarith
      rw [mul_div_assoc', div_le_div_iff₀ h4 h2]
      have : (0 : ℝ) ≤ tL (N j) := Nat.cast_nonneg _
      nlinarith
  cases M with
  | gnp => exact h d hd
  | gnm =>
    have h1 := h (fun j => d j + tL (N j)) (by
      have := hd.add hts
      rw [add_zero] at this
      exact this.congr fun j => by ring)
    have h2 := h (fun j => d j - tL (N j)) (by
      have := hd.sub hts
      rw [sub_zero] at this
      exact this.congr fun j => by ring)
    have e := Q.inv_logL 7
    have h1' := h1.add e
    have h2' := h2.sub e
    rw [add_zero] at h1'
    rw [sub_zero] at h2'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2' h1' (fun j => ?_) (fun j => ?_)
    · have := ((Q.R j).sz_k0.chiR_gnm (center 3000 (N j) (P j) + d j)).2
      change _ ≤ gnmProb _ _ _
      rw [show center 3000 (N j) (P j) + (d j - tL (N j)) = center 3000 (N j) (P j) + d j - tL (N j) by ring]
      linarith
    · have := ((Q.R j).sz_k0.chiR_gnm (center 3000 (N j) (P j) + d j)).1
      change gnmProb _ _ _ ≤ _
      rw [show center 3000 (N j) (P j) + (d j + tL (N j)) = center 3000 (N j) (P j) + d j + tL (N j) by ring]
      exact this

/-- **Theorem 1.11(c) for `G(n, p)`**, for all shifts asymptotic to `x σ̂`. -/
theorem chi_discrete_gnp (Q : RSeq N P) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 100)
    (hlo : ∀ᶠ j in atTop, (1 / 500 + c) * v3L (N j) ≤ Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))))
    (hhi : ∀ᶠ j in atTop, Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))) ≤ (1 - c) * v3L (N j)) (x : ℝ)
    {d : ℕ → ℝ} (hd : Tendsto (fun j => d j / RG.hsig (N j) (P j)) atTop (𝓝 x)) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G => chiR G ≤ center 3000 (N j) (P j) + d j)) atTop
      (𝓝 (stdNormalCDF x)) := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  -- a subsequence along which `σ̂ / σ` converges
  set r : ℕ → ℝ := fun j => RG.hsig (N j) (P j) / RG.sig (N j) (P j) with hr
  have hrI : ∀ j, r (ns j) ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    intro j
    obtain ⟨h1, h2, -⟩ := (Q.R (ns j)).hsig_bounds
    have h3 := (Q.R (ns j)).sig_facts.2.2.1
    exact ⟨by rw [hr, le_div_iff₀ h3]; linarith, by rw [hr, div_le_iff₀ h3]; linarith⟩
  obtain ⟨r₀, ⟨hr1, hr2⟩, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hrI
  have hr0 : 0 < r₀ := by linarith
  refine ⟨φ, ?_⟩
  set ψ : ℕ → ℕ := fun j => ns (φ j) with hψ
  have hψt : Tendsto ψ atTop atTop := hns.comp hφ.tendsto_atTop
  have Q' := Q.sub hψt
  have hlim' : Tendsto (fun j => r (ψ j)) atTop (𝓝 r₀) := hlim
  have hcont : Continuous fun y : ℝ => stdNormalCDF (y / r₀) := continuous_stdNormalCDF.comp (continuous_id.div_const _)
  have h := Q'.chi_shift (Ψ := fun y => stdNormalCDF (y / r₀)) (x := x * r₀) hcont.continuousAt
    (d := fun j => d (ψ j)) (by
      have h1 := (hd.comp hψt).mul hlim'
      refine h1.congr fun j => ?_
      have h2 := (Q.R (ψ j)).hsig_bounds.2.2
      simp only [hr, Function.comp]
      field_simp) ?_
  · have e : 1 - stdNormalCDF (-(x * r₀) / r₀) = stdNormalCDF x := by
      rw [neg_div, mul_div_cancel_right₀ _ hr0.ne']; linarith [stdNormalCDF_symm x]
    simp only [e] at h
    exact h
  · intro K QK y _
    -- the ratio at `K`
    have hE : Tendsto (fun j => Real.exp (50 / Real.sqrt (v3L ((N ∘ ψ) j)))) atTop (𝓝 1) := by
      have h7 := ((Real.tendsto_sqrt_atTop.comp QK.hL).inv_tendsto_atTop).const_mul 50
      rw [mul_zero] at h7
      have h8 := (Real.continuous_exp.tendsto _).comp h7
      rw [Real.exp_zero] at h8
      exact h8.congr fun j => by simp [div_eq_mul_inv]
    have hratio : Tendsto (fun j => SZ.AA ((N ∘ ψ) j) (K j) ((P ∘ ψ) j)
        / SZ.AC ((N ∘ ψ) j) ((P ∘ ψ) j) (SZ.hrho ((N ∘ ψ) j) (K j) ((P ∘ ψ) j))) atTop (𝓝 (1 / r₀)) := by
      have hinv : Tendsto (fun j => 1 / r (ψ j)) atTop (𝓝 (1 / r₀)) := tendsto_const_nhds.div hlim' hr0.ne'
      have hup := (hinv.mul hE).mul hE
      have hE' := hE.inv₀ one_ne_zero
      have hdn := (hinv.mul hE').mul hE'
      simp only [mul_one, inv_one] at hup hdn
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hdn hup (fun j => ?_) (fun j => ?_)
      all_goals
        have S := QK.S j
        have S0 := (Q'.R j).sz_k0
        have a1 := S.AA_pos
        have a2 := S0.AA_pos
        have a3 := (S.AC_bounds S.coef_hat).2.2
        have a4 := (S0.AC_bounds S0.coef_hat).2.2
        have b1 := S0.AA_lip S (S0.band_two S)
        have b2 := S.AA_lip S0 (S.band_two S0)
        have b3 := S0.AC_lip S
        have b4 := S.AC_lip S0
        have hD := (Q'.R j).sig_facts.1
        have hEp := Real.exp_pos (50 / Real.sqrt (v3L ((N ∘ ψ) j)))
        have e1 : 1 / r (ψ j) = SZ.AA ((N ∘ ψ) j) (RG.k0 ((N ∘ ψ) j) ((P ∘ ψ) j)) ((P ∘ ψ) j)
            / SZ.AC ((N ∘ ψ) j) ((P ∘ ψ) j) (SZ.hrho ((N ∘ ψ) j) (RG.k0 ((N ∘ ψ) j) ((P ∘ ψ) j)) ((P ∘ ψ) j)) := by
          simp only [hr, RG.hsig, RG.sig, Function.comp] at hD a2 a4 ⊢
          field_simp
        rw [e1]
        set E := Real.exp (50 / Real.sqrt (v3L ((N ∘ ψ) j)))
        set A := SZ.AA ((N ∘ ψ) j) (K j) ((P ∘ ψ) j)
        set A0 := SZ.AA ((N ∘ ψ) j) (RG.k0 ((N ∘ ψ) j) ((P ∘ ψ) j)) ((P ∘ ψ) j)
        set C := SZ.AC ((N ∘ ψ) j) ((P ∘ ψ) j) (SZ.hrho ((N ∘ ψ) j) (K j) ((P ∘ ψ) j))
        set C0 := SZ.AC ((N ∘ ψ) j) ((P ∘ ψ) j) (SZ.hrho ((N ∘ ψ) j) (RG.k0 ((N ∘ ψ) j) ((P ∘ ψ) j)) ((P ∘ ψ) j))
      · have e2 : A0 / C0 * E⁻¹ * E⁻¹ = A0 / (E * (E * C0)) := by field_simp
        rw [e2, div_le_div_iff₀ (by positivity) a3]
        calc A0 * C ≤ E * A * (E * C0) := mul_le_mul b2 b3 a3.le (by positivity)
          _ = _ := by ring
      · have e2 : A0 / C0 * E * E = A0 * E * E / C0 := by ring
        rw [e2, div_le_div_iff₀ a3 a4]
        calc A * C0 ≤ E * A0 * (E * C) := mul_le_mul b1 b4 a4.le (by positivity)
          _ = _ := by ring
    have hthr : Tendsto (fun j => y * (SZ.AA ((N ∘ ψ) j) (K j) ((P ∘ ψ) j)
        / SZ.AC ((N ∘ ψ) j) ((P ∘ ψ) j) (SZ.hrho ((N ∘ ψ) j) (K j) ((P ∘ ψ) j)))) atTop (𝓝 (y / r₀)) := by
      have := hratio.const_mul y
      rwa [mul_one_div] at this
    refine v3_moving_threshold (F := fun j u => gnpProb ((N ∘ ψ) j) ((P ∘ ψ) j) (fun G =>
        F ((N ∘ ψ) j) (K j) ((P ∘ ψ) j) G - gnpExp ((N ∘ ψ) j) ((P ∘ ψ) j) (F ((N ∘ ψ) j) (K j) ((P ∘ ψ) j))
          ≤ u * SZ.AC ((N ∘ ψ) j) ((P ∘ ψ) j) (SZ.hrho ((N ∘ ψ) j) (K j) ((P ∘ ψ) j))))
      (fun u => QK.clt_discrete hc hc1 (hψt.eventually hlo) (hψt.eventually hhi) u) hthr ?_ ?_
    · refine Eventually.of_forall fun j u hu => ?_
      have a3 := ((QK.S j).AC_bounds (QK.S j).coef_hat).2.2
      refine gnpProb_mono (QK.S j).hp0.le (QK.S j).hp1.le fun G hG => hG.trans ?_
      have := mul_le_mul_of_nonneg_right hu.le a3.le
      rw [mul_assoc, div_mul_cancel₀ _ a3.ne'] at this
      exact this
    · refine Eventually.of_forall fun j u hu => ?_
      have a3 := ((QK.S j).AC_bounds (QK.S j).coef_hat).2.2
      refine gnpProb_mono (QK.S j).hp0.le (QK.S j).hp1.le fun G hG => hG.trans ?_
      have := mul_le_mul_of_nonneg_right hu a3.le
      rw [mul_assoc, div_mul_cancel₀ _ a3.ne'] at this
      exact this

/-- **Theorem 1.11(c) in both models**, for all shifts asymptotic to `x σ̂`. -/
theorem chi_discrete (Q : RSeq N P) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 100)
    (hlo : ∀ᶠ j in atTop, (1 / 500 + c) * v3L (N j) ≤ Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))))
    (hhi : ∀ᶠ j in atTop, Real.log (v3Mu (N j) (P j) (v3ACut (N j) (P j))) ≤ (1 - c) * v3L (N j)) (x : ℝ)
    (M : V3Model) {d : ℕ → ℝ} (hd : Tendsto (fun j => d j / RG.hsig (N j) (P j)) atTop (𝓝 x)) :
    Tendsto (fun j => v3Prob M (N j) (P j) (fun G => chiR G ≤ center 3000 (N j) (P j) + d j)) atTop
      (𝓝 (stdNormalCDF x)) :=
  Q.both_scale (fun j => by
      have := (Q.R j).hsig_bounds.1; have := (Q.R j).sig_facts.2.2.1; linarith)
    (fun _ hd' => Q.chi_discrete_gnp hc hc1 hlo hhi x hd') M hd

end RSeq

end ChiGnpE2E.Corr
