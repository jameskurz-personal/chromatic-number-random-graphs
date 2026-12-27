module

public import ChiGnpE2E.V3CorrChi
public import ChiGnpE2E.V3Window52
import Mathlib.Tactic

/-!
# The Change at `c₀ = 2` for the Chromatic Number (`V3CorrFixed`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

* `RSeq.chi_cheap_14`: Theorem 1.11(b) for `G(n, p)` under condition (14) of Paper 13 v4,
  `2H - log log n - ½ log H → ∞`.
* `chi_crowding_fixed_c0`: Theorem 1.12(b) for `G(n, p)`.
* `chi_normal_iff`: for `p = c₀ / log log n` with fixed `c₀ > 0`, the normal law on the scale `σ_n`
  holds as `n → ∞` through all integers if and only if `c₀ < 2`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-- `P_∘ ≤ 4 exp(-(2H - log L - ½ log H))`. -/
theorem SZ.Pcirc_le {n k : ℕ} {p : ℝ} (S : SZ n k p) :
    Pcirc n p ≤ 4 * Real.exp (-(2 * v3H p - Real.log (v3L n) - Real.log (v3H p) / 2)) := by
  have hs0 := S.s0_pos
  have hn := S.n_pos
  have hL0 := S.L_pos
  have hH0 := S.H_pos
  have hr : 0 < Real.sqrt (v3H p) := Real.sqrt_pos.mpr hH0
  have hrr := Real.mul_self_sqrt hH0.le
  have hxG := S.xG_pos
  have h1 : Pcirc n p ≤ 2 * (v3S0 n p * SZ.xG p) := by
    unfold Pcirc
    rw [div_le_iff₀ hn]
    calc _ ≤ 2 * (n / v3S0 n p * SZ.xG p) * v3S0 n p ^ 2 := by
          gcongr; exact S.T_xG.2
      _ = _ := by field_simp
  have h2 : v3S0 n p * SZ.xG p ≤ 2 * v3L n * Real.sqrt (v3H p) * Real.exp (-(2 * v3H p)) := by
    unfold SZ.xG
    rw [mul_div_assoc', div_le_iff₀ hr]
    calc _ ≤ 2 * v3H p * v3L n * Real.exp (-(2 * v3H p)) := by
          gcongr; exact S.s0_bounds.2
      _ = 2 * (Real.sqrt (v3H p) * Real.sqrt (v3H p)) * v3L n * Real.exp (-(2 * v3H p)) := by rw [hrr]
      _ = _ := by ring
  have h3 : Real.exp (-(2 * v3H p - Real.log (v3L n) - Real.log (v3H p) / 2))
      = v3L n * Real.sqrt (v3H p) * Real.exp (-(2 * v3H p)) := by
    have e1 : Real.sqrt (v3H p) = Real.exp (Real.log (v3H p) / 2) := by
      rw [← Real.log_sqrt hH0.le, Real.exp_log hr]
    nth_rewrite 2 [← Real.exp_log hL0]
    rw [e1, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [h3]; linarith

namespace RSeq

variable {N : ℕ → ℕ} {P : ℕ → ℝ}

/-- **Theorem 1.11(b) for `G(n, p)` under condition (14)**: if `2H - log log n - ½ log H → ∞`, then
`(χ - z_n) / σ_n → N(0, 1)` in distribution. -/
theorem chi_cheap_14 (Q : RSeq N P)
    (h14 : Tendsto (fun j => 2 * v3H (P j) - Real.log (v3L (N j)) - Real.log (v3H (P j)) / 2) atTop atTop)
    (x : ℝ) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G =>
      chiR G ≤ center 3000 (N j) (P j) + x * RG.sig (N j) (P j))) atTop (𝓝 (stdNormalCDF x)) := by
  refine Q.chi_cheap ?_ ?_ x
  · refine tendsto_atTop_mono (fun j => ?_) (h14.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
    have h1 := (Q.R j).logL_pos
    have h2 : 0 ≤ Real.log (v3H (P j)) := Real.log_nonneg (by linarith [(Q.R j).hH])
    linarith
  · have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h14).const_mul 4
    rw [mul_zero] at h1
    refine squeeze_zero (fun j => ?_) (fun j => (Q.R j).sz_k0.Pcirc_le) h1
    have S := (Q.R j).sz_k0
    unfold Pcirc
    have := S.T_pos; have := S.n_pos; positivity

end RSeq

/-- `p = c₀ / log log n` is in the corridor for large `n`. -/
theorem rg_fixed {c₀ : ℝ} (hc : 0 < c₀) : ∃ M : ℕ, ∀ n ≥ M, Big c₀ n ∧ RG 3000 n (pc c₀ n) := by
  obtain ⟨L₀, h0⟩ := exists_RG (1 / c₀) 3000 (by positivity) (by norm_num)
  obtain ⟨M, hM⟩ := big_mono hc
  have hL : Tendsto (fun n : ℕ => v3L n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M', hM'⟩ := eventually_atTop.mp (hL.eventually_ge_atTop L₀)
  refine ⟨max M M', fun n hn => ?_⟩
  have B := hM n ((le_max_left _ _).trans hn)
  obtain ⟨p0, p1⟩ := B.p_bounds hc
  obtain ⟨-, b2, b3⟩ := B.H_bounds hc
  refine ⟨B, h0 n _ (hM' n ((le_max_right _ _).trans hn)) p0 (by linarith) (by linarith) ?_⟩
  rw [one_div, inv_mul_eq_div]; exact b2

/-- Condition (14) holds along `p = c₀ / log log n` for fixed `c₀ < 2`. -/
theorem cond14_fixed {c₀ : ℝ} (hc : 0 < c₀) (hc2 : c₀ < 2) {M : ℕ}
    (hM : ∀ n ≥ M, Big c₀ n ∧ RG 3000 n (pc c₀ n)) :
    Tendsto (fun j : ℕ => 2 * v3H (pc c₀ (j + M)) - Real.log (v3L (j + M))
      - Real.log (v3H (pc c₀ (j + M))) / 2) atTop atTop := by
  have hL : Tendsto (fun n : ℕ => v3L n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLs : Tendsto (fun j : ℕ => v3L (j + M)) atTop atTop := hL.comp (tendsto_add_atTop_nat M)
  have hℓ : Tendsto (fun j : ℕ => Real.log (v3L (j + M))) atTop atTop := Real.tendsto_log_atTop.comp hLs
  set b := 2 / c₀ - 1 with hb
  have hb0 : 0 < b := by rw [hb, sub_pos, lt_div_iff₀ hc]; linarith
  -- `½ log H ≤ (b/2) ℓ + const`
  have hlin : Tendsto (fun j : ℕ => b / 2 * Real.log (v3L (j + M))
      - (2 + Real.log (1 / (c₀ * b)) / 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (hℓ.const_mul_atTop (by positivity))
  refine tendsto_atTop_mono (fun j => ?_) hlin
  obtain ⟨B, R⟩ := hM (j + M) (by omega)
  set n := j + M
  set ℓ := Real.log (v3L n)
  have hℓ0 : 100 ≤ ℓ := B.ℓ_pos hc
  obtain ⟨p0, p1⟩ := B.p_bounds hc
  obtain ⟨-, b2, b3⟩ := B.H_bounds hc
  have hH0 : 0 < v3H (pc c₀ n) := by linarith
  have hHlo : ℓ / c₀ - 1 ≤ v3H (pc c₀ n) := by
    have q2 := v3q_le_p_add_sq p0.le (by linarith)
    have hq := v3q_pos p0 (show pc c₀ n < 1 by linarith)
    have e1 : ℓ / c₀ = 1 / pc c₀ n := by rw [Big.pc_eq, one_div_div]
    rw [e1]; unfold v3H
    rw [le_div_iff₀ hq, sub_mul, div_mul_eq_mul_div, one_mul, sub_le_iff_le_add, div_le_iff₀ p0]
    nlinarith [sq_nonneg (pc c₀ n), mul_pos p0 hq, v3q_ge_p (p := pc c₀ n) (by linarith)]
  have hlog : Real.log (v3H (pc c₀ n)) ≤ b * ℓ + Real.log (1 / (c₀ * b)) := by
    have h1 : v3H (pc c₀ n) ≤ (b * ℓ) * (1 / (c₀ * b)) := by
      refine b2.trans (le_of_eq ?_); field_simp; rfl
    have h2 := Real.log_le_log hH0 h1
    rw [Real.log_mul (by positivity) (by positivity)] at h2
    linarith [Real.log_le_sub_one_of_pos (show 0 < b * ℓ by positivity)]
  have e2 : b * ℓ = 2 * (ℓ / c₀) - ℓ := by rw [hb]; ring
  change b / 2 * ℓ - _ ≤ 2 * v3H (pc c₀ n) - ℓ - _
  linarith

/-- **Theorem 1.11(b), fixed `c₀ < 2`**: for `p = c₀ / log log n` the normal law for `χ(G(n, p))` holds as
`n → ∞` through all integers. -/
theorem chi_normal_fixed_c0 {c₀ : ℝ} (hc : 0 < c₀) (hc2 : c₀ < 2) (x : ℝ) :
    Tendsto (fun n => gnpProb n (pc c₀ n) (fun G =>
      chiR G ≤ center 3000 n (pc c₀ n) + x * RG.sig n (pc c₀ n))) atTop (𝓝 (stdNormalCDF x)) := by
  obtain ⟨M, hM⟩ := rg_fixed hc
  have hL : Tendsto (fun n : ℕ => v3L n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have Q : RSeq (fun j => j + M) (fun j => pc c₀ (j + M)) :=
    ⟨fun j => (hM _ (by omega)).2, hL.comp (tendsto_add_atTop_nat M)⟩
  rw [← tendsto_add_atTop_iff_nat M]
  exact Q.chi_cheap_14 (cond14_fixed hc hc2 hM) x

/-- **Theorem 1.12(b) for `G(n, p)`**: for `p = c₀ / log log n` with fixed `c₀ ≥ 2` there is an infinite sequence of
integers `n` along which `(χ - z_n) / σ_n → 0` in probability. -/
theorem chi_crowding_fixed_c0 {c₀ : ℝ} (hc : 2 ≤ c₀) : ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ η > 0,
    Tendsto (fun j => gnpProb (N j) (pc c₀ (N j)) (fun G => η * RG.sig (N j) (pc c₀ (N j))
      < |chiR G - center 3000 (N j) (pc c₀ (N j))|)) atTop (𝓝 0) := by
  obtain ⟨N, K, h1, Q, -, h3, h4, h5⟩ := window_realized hc
  obtain ⟨M, hM⟩ := rg_fixed (show 0 < c₀ by linarith)
  refine ⟨N, h1, fun η hη => ?_⟩
  have hsh := tendsto_add_atTop_nat M
  have Q' : RSeq (fun j => N (j + M)) (fun j => pc c₀ (N (j + M))) :=
    ⟨fun j => (hM _ (by have h6 : j + M ≤ N (j + M) := h1.id_le _; omega)).2, Q.hL.comp hsh⟩
  rw [← tendsto_add_atTop_iff_nat M]
  exact Q'.chi_collapse (fun j => Or.inl rfl) (h3.comp hsh) (h4.comp hsh) (h5.comp hsh) hη

/-- **The change at `c₀ = 2`.** For `p = c₀ / log log n` with fixed `c₀ > 0`, `(χ(G(n, p)) - z_n) / σ_n` converges to
`N(0, 1)` in distribution as `n → ∞` through all integers if and only if `c₀ < 2`. -/
theorem chi_normal_iff {c₀ : ℝ} (hc : 0 < c₀) :
    (∀ x : ℝ, Tendsto (fun n => gnpProb n (pc c₀ n) (fun G =>
      chiR G ≤ center 3000 n (pc c₀ n) + x * RG.sig n (pc c₀ n))) atTop (𝓝 (stdNormalCDF x))) ↔ c₀ < 2 := by
  refine ⟨fun h => ?_, fun h x => chi_normal_fixed_c0 hc h x⟩
  by_contra h2
  obtain ⟨N, hN, hcol⟩ := chi_crowding_fixed_c0 (not_lt.mp h2)
  obtain ⟨M, hM⟩ := rg_fixed hc
  have h3 := (h 1).comp hN.tendsto_atTop
  have h4 := (hcol (1 / 2) (by norm_num)).const_sub 1
  rw [sub_zero] at h4
  have h5 : (1 : ℝ) ≤ stdNormalCDF 1 := by
    refine le_of_tendsto_of_tendsto h4 h3 ?_
    filter_upwards [eventually_ge_atTop M] with j hj
    have R := (hM (N j) (hj.trans (hN.id_le j))).2
    have hs := R.sig_facts.2.2.1
    simp only [Function.comp]
    rw [← gnpProb_compl]
    refine gnpProb_mono R.hp0.le R.hp1.le fun G hG => ?_
    have := (le_abs_self _).trans (not_lt.mp hG)
    linarith
  exact absurd h5 (not_le.mpr (stdNormalCDF_mem_Ioo 1).2)

end ChiGnpE2E.Corr
