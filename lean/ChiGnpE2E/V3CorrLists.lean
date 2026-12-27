module

public import ChiGnpE2E.V3CorrClt
import Mathlib.Tactic

/-!
# Fluctuations of the Matching Sum (`V3CorrLists`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Section 16 of Paper 13 v4 up to the normal limits.

* Lemma 16.1 is `seamTransfer` in `V3CorrTransfer`.
* Lemma 16.2 is `SZ.dens`, `Dens.mgf`, `Dens.tail` in `V3CorrEntropy`.
* Lemma 16.3 is `Mid.layer` in `V3CorrDraws`; the interior phases (Theorem 1.11(a), logarithmic side)
  are `CSeq.clt_interior` in `V3CorrInterior`.
* `CSeq.clt_cheap`: the normal limit of `𝔉_k` at **every** phase when `H → ∞` and `P_∘ → 0`
  (Theorem 1.11(b), logarithmic side).
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-- The packing parameter `P_∘ = T s₀² / n`. -/
noncomputable def Pcirc (n : ℕ) (p : ℝ) : ℝ := v3TwoLayerT n p * v3S0 n p ^ 2 / n

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-- The typical size of a matching, up to a constant. -/
noncomputable def mT (n : ℕ) (p : ℝ) : ℕ := ⌈400 * v3TwoLayerT n p⌉₊

theorem mT_bounds (S : SZ n k p) : 400 * v3TwoLayerT n p ≤ mT n p ∧
    (mT n p : ℝ) + 1 ≤ 402 * v3TwoLayerT n p ∧ 1000 ≤ mT n p ∧ 100 * v3L n ≤ v3TwoLayerT n p := by
  have hT := S.T_pos
  have hTg := S.T_ge.1
  have hL := S.hL
  have h1 := Nat.le_ceil (400 * v3TwoLayerT n p)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ 400 * v3TwoLayerT n p by positivity)
  have h3 : 100 * v3L n ≤ v3TwoLayerT n p := by
    refine le_trans ?_ hTg
    have h4 := S.Lpow (i := 2) (by norm_num)
    have h5 : Real.exp (v3L n / 10 ^ 20) ≤ Real.exp (9999 / 10000 * v3L n) :=
      Real.exp_le_exp.mpr (by linarith)
    nlinarith
  refine ⟨h1, by unfold mT; linarith, ?_, h3⟩
  have : (1000 : ℝ) ≤ mT n p := by unfold mT; linarith
  exact_mod_cast this

theorem thP_le (S : SZ n k p) : 0 ≤ thP n p (mT n p) ∧ thP n p (mT n p) ≤ 900 * Pcirc n p := by
  have hn := S.n_pos
  have hs := S.s0_pos
  have hT := S.T_pos
  have ha := S.aCut_loc.2.1
  have hsH := S.s0_bigH
  have hsb := S.s0_big
  have hm := S.mT_bounds.2.1
  refine ⟨by unfold thP; positivity, ?_⟩
  unfold thP Pcirc
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hn.le
  have h1 : (v3ACut n p : ℝ) ^ 2 ≤ (101 / 100 * v3S0 n p) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
  calc 2 * (v3ACut n p : ℝ) ^ 2 * (mT n p + 1) ≤ 2 * (101 / 100 * v3S0 n p) ^ 2 * (402 * v3TwoLayerT n p) := by
        gcongr
    _ ≤ _ := by have := mul_pos hT (pow_pos hs 2); nlinarith

theorem layer_to_lay (S : SZ n k p) {u : ℕ} {e : ℝ}
    (h : ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => (yy n k p Y W - 1) ^ 2)
      ≤ (n.choose u : ℝ) * e) :
    Real.log (1 + rho n k p u) ^ 2 * ((1 - p) ^ (u.choose 2)
      * ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => (yy n k p Y W - 1) ^ 2))
      ≤ lay n k p u * e := by
  have h1p : 0 < 1 - p := by linarith [S.hp1]
  calc _ ≤ Real.log (1 + rho n k p u) ^ 2 * ((1 - p) ^ (u.choose 2) * ((n.choose u : ℝ) * e)) := by
        gcongr
    _ = _ := by unfold lay v3Mu; ring

/-- The normalised linearisation error, once the two main layers are close to `1` in mean square. -/
theorem lin_err (S : SZ n k p) {e : ℝ}
    (h : ∀ u ∈ ({v3ACut n p, v3ACut n p - 1} : Finset ℕ),
      ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, EI n p (fun Y => (yy n k p Y W - 1) ^ 2)
        ≤ (n.choose u : ℝ) * e) :
    prodVar (labels n (v3ACut n p)) (lr p) (fun Y => Real.log (ZZ n k p Y) - Lin n k p Y)
        / AA n k p ^ 2 ≤ e + 4 * Real.exp (-(4 / 10 * v3L n)) := by
  obtain ⟨e1, e2, e3⟩ := S.sizes_ne
  have hA := S.AA_pos
  have hL := S.L_pos
  have h1 := S.lin_var_layers
  unfold sz at h1
  rw [Finset.sum_insert (by simp [e1, e2]), Finset.sum_insert (by simp [e3]), Finset.sum_singleton] at h1
  have a1 := S.layer_to_lay (h (v3ACut n p) (by simp))
  have a2 := S.layer_to_lay (h (v3ACut n p - 1) (by simp))
  have a3 := S.layer_to_lay (S.layer_crude (u := v3ACut n p - 2) (by simp [sz]))
  rw [div_le_iff₀ (by positivity)]
  have hr := S.lay_ratio.2
  rw [div_le_iff₀ (by positivity)] at hr
  have hA2 := S.AA_sq
  have h2 : lay n k p (v3ACut n p - 2) * (4 * Real.exp (v3L n / 250))
      ≤ 4 * Real.exp (-(4 / 10 * v3L n)) * AA n k p ^ 2 := by
    calc _ ≤ Real.exp (-(46 / 100 * v3L n)) * AA n k p ^ 2 * (4 * Real.exp (v3L n / 250)) := by gcongr
      _ = 4 * Real.exp (-(46 / 100 * v3L n) + v3L n / 250) * AA n k p ^ 2 := by rw [Real.exp_add]; ring
      _ ≤ _ := by gcongr; linarith
  calc _ ≤ _ := h1
    _ ≤ (lay n k p (v3ACut n p) + lay n k p (v3ACut n p - 1)) * e
        + lay n k p (v3ACut n p - 2) * (4 * Real.exp (v3L n / 250)) := by linarith
    _ ≤ _ := by rw [← hA2]; linarith

end SZ

namespace CSeq

variable {N K : ℕ → ℕ} {P : ℕ → ℝ}

theorem eps_zero (hH : Tendsto (fun j => v3H (P j)) atTop atTop) :
    Tendsto (fun j => SZ.epsH (P j)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => v3H (P j) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp hH
  have h2 := h1.inv_tendsto_atTop.const_mul 160
  rw [mul_zero] at h2
  exact h2.congr fun j => by rw [Pi.inv_apply]; unfold SZ.epsH; rw [div_eq_mul_inv]

theorem errB_zero (Q : CSeq N K P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop)
    (hP : Tendsto (fun j => Pcirc (N j) (P j)) atTop (𝓝 0)) :
    Tendsto (fun j => SZ.errB (N j) (P j) (SZ.mT (N j) (P j))) atTop (𝓝 0) := by
  have hε := eps_zero hH
  have hθ : Tendsto (fun j => SZ.thP (N j) (P j) (SZ.mT (N j) (P j))) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => (Q.S j).thP_le.1) (fun j => (Q.S j).thP_le.2) ?_
    simpa using hP.const_mul 900
  have hg : Tendsto (fun j => Real.exp (SZ.epsH (P j) + SZ.thP (N j) (P j) (SZ.mT (N j) (P j))) - 1)
      atTop (𝓝 0) := by
    have h1 := (Real.continuous_exp.tendsto _).comp (hε.add hθ)
    rw [add_zero, Real.exp_zero] at h1
    simpa using h1.sub_const 1
  have ht1 : Tendsto (fun j => 21 * Real.exp (v3L (N j) / 250)
      * Real.exp (-(SZ.mT (N j) (P j) : ℝ) / 10)) atTop (𝓝 0) := by
    have h1 := (Q.exp_neg_L (show (0 : ℝ) < 1 by norm_num)).const_mul 21
    rw [mul_zero] at h1
    refine squeeze_zero (fun j => by positivity) (fun j => ?_) h1
    have h2 := (Q.S j).mT_bounds
    have h3 := (Q.S j).L_pos
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    linarith
  have ht2 : Tendsto (fun j => Real.exp (-((m0 (N j) (P j) - 1 : ℕ) : ℝ) / 10)) atTop (𝓝 0) := by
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
  have h := ((((hg.pow 2).const_mul 2).add hg).add hε).add ht1 |>.add ht2
  simpa [SZ.errB] using h

/-- **The normal limit at every phase when packing is cheap** (Theorem 1.11(b), logarithmic side):
if `H → ∞` and `P_∘ = T s₀² / n → 0`, then `(𝔉_k - E_p 𝔉_k) / A → N(0, 1)` under `G(n, p)`, for every
sequence of integers `k` in the band. No condition on the phase is needed. -/
theorem clt_cheap (Q : CSeq N K P) (hH : Tendsto (fun j => v3H (P j)) atTop atTop)
    (hP : Tendsto (fun j => Pcirc (N j) (P j)) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun j => gnpProb (N j) (P j) (fun G => F (N j) (K j) (P j) G
        - gnpExp (N j) (P j) (F (N j) (K j) (P j)) ≤ x * SZ.AA (N j) (K j) (P j)))
      atTop (𝓝 (stdNormalCDF x)) := by
  refine Q.clt_of_lin ?_ x
  have he := Q.errB_zero hH hP
  have hb : Tendsto (fun j => SZ.errB (N j) (P j) (SZ.mT (N j) (P j))
      + 4 * Real.exp (-(4 / 10 * v3L (N j)))) atTop (𝓝 0) := by
    simpa using he.add ((Q.exp_neg_L (show (0 : ℝ) < 4 / 10 by norm_num)).const_mul 4)
  refine squeeze_zero' (Filter.Eventually.of_forall fun j =>
    div_nonneg (prodVar_nonneg (Q.S j).prob01 _) (by positivity)) ?_ hb
  filter_upwards [hP.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 1000 by norm_num))] with j hj
  have S := Q.S j
  refine S.lin_err fun u hu => ?_
  have hT := S.T_pos
  obtain ⟨m1, m2, m3, -⟩ := S.mT_bounds
  have hroom : 2 * (v3ACut (N j) (P j) * (SZ.mT (N j) (P j) + 1)) ≤ N j := by
    have h1 := S.thP_le.2
    have h2 : SZ.thP (N j) (P j) (SZ.mT (N j) (P j)) ≤ 1 := by
      have h3 : Pcirc (N j) (P j) ≤ 1 / 1000 := hj
      linarith
    unfold SZ.thP at h2
    rw [div_le_one S.n_pos] at h2
    have ha : (1 : ℝ) ≤ v3ACut (N j) (P j) := by exact_mod_cast (show 1 ≤ v3ACut (N j) (P j) by
      have := S.a_nat; omega)
    have h4 : (2 : ℝ) * (v3ACut (N j) (P j) * (SZ.mT (N j) (P j) + 1)) ≤ N j := by
      refine le_trans ?_ h2
      have h5 : (0 : ℝ) ≤ v3ACut (N j) (P j) * (SZ.mT (N j) (P j) + 1) := by positivity
      nlinarith
    exact_mod_cast h4
  refine S.layer_cheap m3 ?_ hroom S.demand_pred.2 S.demand_pred.1 ?_
  · have := S.demand_T; linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    unfold SZ.sz; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

end CSeq

end ChiGnpE2E.Corr
