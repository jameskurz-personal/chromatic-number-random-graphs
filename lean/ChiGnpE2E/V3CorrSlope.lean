module

public import ChiGnpE2E.V3CorrInsert
import Mathlib.Tactic

/-!
# The Slope in the Number of Colours (`V3CorrSlope`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The slope statement in Lemma 13.3 of Paper 13 v4: one more colour changes `𝔉_k`, `𝔉_k^∘` and their
means by `D + O(s₀) = (1 + O(1/L)) D`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

theorem log_factorial_bounds {c : ℕ} (hc : 1 ≤ c) :
    (c : ℝ) * Real.log c - c ≤ Real.log (c.factorial : ℝ) ∧
      Real.log (c.factorial : ℝ) ≤ c * Real.log c := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hf : (0 : ℝ) < (c.factorial : ℝ) := by positivity
  constructor
  · have h1 := Real.pow_div_factorial_le_exp (c : ℝ) hc0.le c
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h2
    linarith
  · have h1 : (c.factorial : ℝ) ≤ (c : ℝ) ^ c := by exact_mod_cast Nat.factorial_le_pow c
    have h2 := Real.log_le_log hf h1
    rwa [Real.log_pow] at h2

/-- `log A = s²/(2H) + O(s)` for the constant `A` of the Gaussian comparison. -/
theorem log_ratC {H s β : ℝ} (hH : 6 ≤ H) (hs : 100 * H ≤ s) (hβ : |β| ≤ 1 / (25 * H)) :
    |Real.log (ratC H s β) - s ^ 2 / (2 * H)| ≤ 2 * s := by
  have hH0 : 0 < H := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨b1, b2⟩ := abs_le.mp hβ
  have hb : 1 / (25 * H) ≤ 1 / 150 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set c := ⌊s⌋₊ with hc
  have hc1 := Nat.floor_le hs0.le
  have hc2 := Nat.lt_floor_add_one s
  rw [← hc] at hc1 hc2
  have hcp : 1 ≤ c := by
    rw [hc]; exact Nat.le_floor (by push_cast; linarith)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hcp
  obtain ⟨f1, f2⟩ := log_factorial_bounds hcp
  have hch : (c.choose 2 : ℝ) = (c : ℝ) * (c - 1) / 2 := Nat.cast_choose_two ℝ c
  have htw : Real.log (tiltedWeight (tl H s β) (1 / H) c)
      = c * (s / H + Real.log s - 1 / (2 * H) + β) - Real.log (c.factorial : ℝ)
        - 1 / H * ((c : ℝ) * (c - 1) / 2) := by
    unfold tiltedWeight tl
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_exp, Real.log_exp, hch]
    ring
  have hgw : Real.log (gw H β ((c : ℝ) - s)) = -((c : ℝ) - s) ^ 2 / (2 * H) + β * ((c : ℝ) - s) :=
    Real.log_exp _
  have hr : Real.log (ratC H s β) = Real.log (tiltedWeight (tl H s β) (1 / H) c)
      - Real.log (gw H β ((c : ℝ) - s)) :=
    Real.log_div (tiltedWeight_pos (tl_pos _ _ _) _ _).ne' (gw_pos _ _ _).ne'
  have hlog1 : 0 ≤ c * (Real.log s - Real.log c) :=
    mul_nonneg hc0.le (sub_nonneg.mpr (Real.log_le_log hc0 hc1))
  have hlog2 : c * (Real.log s - Real.log c) ≤ 1 := by
    rw [← Real.log_div hs0.ne' hc0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hs0 hc0)
    calc c * Real.log (s / c) ≤ c * (s / c - 1) := mul_le_mul_of_nonneg_left h1 hc0.le
      _ = s - c := by field_simp
      _ ≤ 1 := by linarith
  have e : Real.log (ratC H s β) - s ^ 2 / (2 * H)
      = c * (Real.log s - Real.log c) + (c * Real.log c - Real.log (c.factorial : ℝ)) + β * s := by
    rw [hr, htw, hgw]; field_simp; ring
  rw [e]
  have hbs : |β * s| ≤ s / 2 := by
    rw [abs_mul, abs_of_pos hs0]; nlinarith
  obtain ⟨b3, b4⟩ := abs_le.mp hbs
  rw [abs_le]; constructor <;> linarith

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem D_eq (S : SZ n k p) : v3D n p = v3S0 n p ^ 2 / (2 * v3H p) := by
  unfold v3D; rw [S.log_ns0]; ring

/-- `log Z = D + O(s₀)` at every mean that occurs. -/
theorem logZ_near (S : SZ n k p) {s' : ℝ} (h1 : v3S0 n p - 1 / 50 ≤ s')
    (h2 : s' ≤ v3S0 n p + 1 / 10 ^ 30) :
    |Real.log (tiltedZ (cap n p) (v3SaddleNu (cap n p) (v3q p) s') (v3q p)) - v3D n p|
      ≤ 6 * v3S0 n p := by
  have hH := S.hH
  have hH0 := S.H_pos
  have hsH := S.s0_bigH
  have hsb := S.s0_big
  have hs0 := S.s0_pos
  have G := S.gaussReg (s' := s') (h := cap n p) h1 h2 (by unfold cap; omega) (by unfold cap; omega)
  obtain ⟨β, B⟩ := G.sadB
  have hsq := G.sqrt_ge
  rw [S.q_eq, B.nu, S.D_eq]
  have hC := ratC_pos (v3H p) s' β
  obtain ⟨c1, c2⟩ := abs_le.mp (log_ratC hH (by linarith : 100 * v3H p ≤ s') B.hβ)
  set A := ratC (v3H p) s' β
  set Q := Real.sqrt (2 * Real.pi * v3H p)
  have hQ : Q ≤ 7 * v3H p := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hZ := tiltedZ_pos (cap n p) (tl_pos (v3H p) s' β) (1 / v3H p)
  have l1 := Real.log_le_log (by positivity) B.Zlo
  have l2 := Real.log_le_log hZ B.Zhi
  rw [Real.log_mul hC.ne' (by positivity)] at l1 l2
  have l3 : 0 ≤ Real.log (Q * (999 / 1000)) := Real.log_nonneg (by linarith)
  have l4 : Real.log (Q * (1001 / 1000)) ≤ 8 * v3H p := by
    have := Real.log_le_sub_one_of_pos (show 0 < Q * (1001 / 1000) by positivity)
    linarith
  have hq : |s' ^ 2 / (2 * v3H p) - v3S0 n p ^ 2 / (2 * v3H p)| ≤ v3S0 n p := by
    have e : s' ^ 2 / (2 * v3H p) - v3S0 n p ^ 2 / (2 * v3H p)
        = (s' - v3S0 n p) * (s' + v3S0 n p) / (2 * v3H p) := by field_simp; ring
    have h3 : |s' - v3S0 n p| ≤ 1 / 50 := by rw [abs_le]; constructor <;> linarith
    rw [e, abs_div, abs_of_pos (show 0 < 2 * v3H p by positivity), div_le_iff₀ (by positivity),
      abs_mul, abs_of_pos (show 0 < s' + v3S0 n p by linarith)]
    nlinarith
  obtain ⟨q1, q2⟩ := abs_le.mp hq
  rw [abs_le]; constructor <;> linarith

/-- The step in `j` of the saddle weight of a matching. -/
theorem wt_step (S : SZ n k p) (S' : SZ n (k + 1) p) {M : Finset (Finset (Fin n))}
    (hM : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p))) :
    Real.exp (v3D n p - 10 * v3S0 n p) * wt n k p M ≤ wt n (k + 1) p M ∧
      wt n (k + 1) p M ≤ Real.exp (v3D n p + 10 * v3S0 n p) * wt n k p M := by
  obtain ⟨hMΛ, hMd, hMc⟩ := mem_matchingsIn_iff.mp hM
  have hM0 : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) :=
    mem_matchingsIn_iff.mpr ⟨hMΛ, hMd, hMc.trans (Nat.le_succ _)⟩
  have F0 := S.mfacts hM0
  have F1 := S'.mfacts hM0
  obtain ⟨s1, s2⟩ := S.s_bounds
  obtain ⟨t1, t2⟩ := S'.s_bounds
  have hj1 : k + 1 - M.card = k - M.card + 1 := by have := F0.tle; omega
  have a1 := F0.lo
  have a2 := F0.hi
  have b1 := F1.lo
  have b2 := F1.hi
  rw [hj1] at b1 b2
  set v := n - (matchingVerts M).card
  set j := k - M.card
  have hj : 1 ≤ j := by have := F0.tle; change 1 ≤ k - _; omega
  have hv : 1 ≤ v := by have := F0.hv; change 1 ≤ n - _; omega
  have hcap : (v : ℝ) / j < (cap n p : ℝ) := by
    rw [S.cap_cast]; have := S.aCut_loc.1; have := S.hH; linarith
  obtain ⟨e1, e2⟩ := v3SInt_step_k_bounds (A₀ := cap n p) (v3q p)
    (by unfold cap; have := S.a_nat; omega) hv hj hcap
  have z0 := (abs_le.mp (S.logZ_near (s' := (v : ℝ) / j) (by linarith) (by linarith))).2
  have z1 := (abs_le.mp (S.logZ_near (s' := (v : ℝ) / ((j + 1 : ℕ) : ℝ)) (by linarith)
    (by linarith))).1
  have hlog0 : 0 ≤ Real.log ((j + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hlog1 : Real.log ((j + 1 : ℕ) : ℝ) ≤ v3S0 n p := by
    have hjn : j + 1 ≤ n := by
      have h1 := S.k_ge
      have h3 := S.s_bounds.1
      rw [le_div_iff₀ S.k_pos] at h3
      have h4 : (k : ℝ) + 1 ≤ n := by nlinarith [S.s0_big, S.k_pos]
      have : k + 1 ≤ n := by exact_mod_cast h4
      omega
    have h1 : Real.log ((j + 1 : ℕ) : ℝ) ≤ v3L n :=
      Real.log_le_log (by positivity) (by exact_mod_cast hjn)
    have := S.s0_ge; have := S.hH; have := S.L_pos
    nlinarith
  have hwM := wt_pos n k p M
  have hw : wt n (k + 1) p M
      = Real.exp (v3SInt (cap n p) (v3q p) v (j + 1) - v3SInt (cap n p) (v3q p) v j) * wt n k p M := by
    unfold wt; rw [← Real.exp_add, hj1]; congr 1; ring
  have hs := S.s0_pos
  rw [hw]
  constructor <;> refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hwM.le <;> linarith

/-- The slope of the logarithm of any matching sum over labels. -/
theorem flZ_slope (S : SZ n k p) (S' : SZ n (k + 1) p) {m : ℕ} (hm : m ≤ mStar n p)
    {X : Finset (Finset (Fin n))} (hX : X ⊆ labels n (v3ACut n p)) :
    |Real.log (flZ m (wt n (k + 1) p) X) - Real.log (flZ m (wt n k p) X) - v3D n p|
      ≤ 10 * v3S0 n p := by
  have h1 : ∀ M ∈ matchingsIn m X, M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)) :=
    fun M hM => by
      rw [mem_matchingsIn_iff] at hM ⊢
      exact ⟨hM.1.trans hX, hM.2.1, hM.2.2.trans hm⟩
  have p0 := flZ_pos (m := m) (wt_pos n k p) X
  have p1 := flZ_pos (m := m) (wt_pos n (k + 1) p) X
  have lo : Real.exp (v3D n p - 10 * v3S0 n p) * flZ m (wt n k p) X ≤ flZ m (wt n (k + 1) p) X := by
    unfold flZ; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun M hM => (S.wt_step S' (h1 M hM)).1
  have hi : flZ m (wt n (k + 1) p) X ≤ Real.exp (v3D n p + 10 * v3S0 n p) * flZ m (wt n k p) X := by
    unfold flZ; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun M hM => (S.wt_step S' (h1 M hM)).2
  have l1 := Real.log_le_log (by positivity) lo
  have l2 := Real.log_le_log p1 hi
  rw [Real.log_mul (Real.exp_pos _).ne' p0.ne', Real.log_exp] at l1 l2
  rw [abs_le]; constructor <;> linarith

theorem F_slope (S : SZ n k p) (S' : SZ n (k + 1) p) (G : SimpleGraph (Fin n)) :
    |F n (k + 1) p G - F n k p G - v3D n p| ≤ 10 * v3S0 n p :=
  S.flZ_slope S' le_rfl (Finset.filter_subset _ _)

theorem Phi_slope (S : SZ n k p) (S' : SZ n (k + 1) p) (G : SimpleGraph (Fin n)) :
    |Phi n (k + 1) p G - Phi n k p G - v3D n p| ≤ 10 * v3S0 n p :=
  S.flZ_slope S' (m0_le_mStar S.s0_pos S.H_pos) (Finset.filter_subset _ _)

theorem slope_err (S : SZ n k p) : 10 * v3S0 n p ≤ 11 / v3L n * v3D n p := by
  have hs := S.s0_pos
  have hL := S.L_pos
  have hH := S.H_pos
  have h1 := S.s0_bounds.1
  rw [S.D_eq, div_mul_div_comm, le_div_iff₀ (by positivity)]
  have : 0 < v3H p * v3L n := by positivity
  nlinarith

theorem gnpExp_slope (S : SZ n k p) {f g : SimpleGraph (Fin n) → ℝ} {D ε : ℝ}
    (h : ∀ G, |f G - g G - D| ≤ ε) : |gnpExp n p f - gnpExp n p g - D| ≤ ε := by
  have h1 := gnpExp_mono S.hp0.le S.hp1.le (f := f) (g := fun G => g G + (D + ε))
    fun G => by have := (abs_le.mp (h G)).2; linarith
  have h2 := gnpExp_mono S.hp0.le S.hp1.le (f := fun G => g G + (D - ε)) (g := f)
    fun G => by have := (abs_le.mp (h G)).1; linarith
  rw [gnpExp_add, gnpExp_const] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- **Lemma 13.3, slope**: `E[𝔉_{k+1}] - E[𝔉_k] = (1 + O(1/L)) D`. -/
theorem mean_slope (S : SZ n k p) (S' : SZ n (k + 1) p) :
    |gnpExp n p (F n (k + 1) p) - gnpExp n p (F n k p) - v3D n p| ≤ 11 / v3L n * v3D n p ∧
    |gnpExp n p (Phi n (k + 1) p) - gnpExp n p (Phi n k p) - v3D n p| ≤ 11 / v3L n * v3D n p :=
  ⟨(S.gnpExp_slope (S.F_slope S')).trans S.slope_err,
   (S.gnpExp_slope (S.Phi_slope S')).trans S.slope_err⟩

end SZ

end ChiGnpE2E.Corr
