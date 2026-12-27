module

public import ChiGnpE2E.V3CorrGauss
public import ChiGnpE2E.V3CorrSizes
import Mathlib.Tactic

/-!
# Insertion of a Label (`V3CorrInsert`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-! ### Part 1: The saddle at every relevant mean -/

/-- Every mean `s' ∈ [s₀ - 1/50, s₀ + 10⁻³⁰]` has a saddle at every cap between `a - 3` and `a`. -/
theorem gaussReg (S : SZ n k p) {s' : ℝ} {h : ℕ} (h1 : v3S0 n p - 1 / 50 ≤ s')
    (h2 : s' ≤ v3S0 n p + 1 / 10 ^ 30) (hh1 : v3ACut n p ≤ h + 3) (hh2 : h ≤ v3ACut n p) :
    GaussReg (v3H p) s' (Real.sqrt (v3L n) / 10 ^ 4) h := by
  have hH := S.hH
  have hH0 := S.H_pos
  have hL0 := S.L_pos
  have hsq := S.L_sqrt
  have hsq2 := Real.mul_self_sqrt hL0.le
  have hH2 : 10 ^ 60 * v3H p ^ 2 ≤ v3L n := S.Hpow (by norm_num)
  have hs0 := S.s0_ge
  have hsb := S.s0_big
  obtain ⟨ha1, ha2, -, -⟩ := S.aCut_loc
  have hh1' : (v3ACut n p : ℝ) ≤ h + 3 := by exact_mod_cast hh1
  have hh2' : (h : ℝ) ≤ v3ACut n p := by exact_mod_cast hh2
  set r := Real.sqrt (v3L n)
  have hHr : 10 ^ 29 * v3H p ≤ r := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hL0.le]; nlinarith
  have hs' : 0 < s' := by linarith
  refine ⟨hH, hs', ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_div_iff₀ hs' (by positivity)]
    have h3 : r / 10 ^ 4 + 1 ≤ 2 * (r / 10 ^ 4) := by
      have : 1 ≤ r / 10 ^ 4 := by rw [le_div_iff₀ (by norm_num)]; linarith
      linarith
    have h4 : (r / 10 ^ 4 + 1) ^ 2 ≤ (2 * (r / 10 ^ 4)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    have h5 : (2 * (r / 10 ^ 4)) ^ 2 = 4 / 10 ^ 8 * v3L n := by rw [← hsq2]; ring
    have h6 : (0 : ℝ) < 10 ^ 6 * v3H p := by positivity
    calc (r / 10 ^ 4 + 1) ^ 2 * (10 ^ 6 * v3H p) ≤ 4 / 10 ^ 8 * v3L n * (10 ^ 6 * v3H p) :=
          mul_le_mul_of_nonneg_right (h5 ▸ h4) h6.le
      _ = 4 / 100 * (v3H p * v3L n) := by ring
      _ ≤ 1 * s' := by nlinarith
  · have e : -(r / 10 ^ 4) ^ 2 / (4 * v3H p) = -(v3L n / (4 * 10 ^ 8 * v3H p)) := by
      rw [← hsq2]; field_simp
    rw [e, Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h7 : 10 ^ 6 * v3H p ≤ v3L n / (4 * 10 ^ 8 * v3H p) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith [Real.add_one_le_exp (v3L n / (4 * 10 ^ 8 * v3H p))]
  · linarith
  · have : 2 * v3H p + 2 ≤ r / 10 ^ 4 := by rw [le_div_iff₀ (by norm_num)]; linarith
    linarith

/-- Extrapolated weights change by at most a factor `1.3` over the range of means that occur. -/
theorem pi_ratio (S : SZ n k p) {s₁ s₂ : ℝ} {h u : ℕ} (h1 : v3S0 n p - 1 / 50 ≤ s₁)
    (h1' : s₁ ≤ v3S0 n p + 1 / 10 ^ 30) (h2 : v3S0 n p - 1 / 50 ≤ s₂)
    (h2' : s₂ ≤ v3S0 n p + 1 / 10 ^ 30) (hd : |s₁ - s₂| ≤ 11 / 1000)
    (hh1 : v3ACut n p ≤ h + 3) (hh2 : h ≤ v3ACut n p) (hu : |(u : ℝ) - v3S0 n p| ≤ 2 * v3H p + 2) :
    v3PiExtrap h (v3q p) s₁ u ≤ 13 / 10 * v3PiExtrap h (v3q p) s₂ u := by
  have hH := S.hH
  have hH0 := S.H_pos
  have g1 := S.gaussReg h1 h1' hh1 hh2
  have g2 := S.gaussReg h2 h2' hh1 hh2
  obtain ⟨β₁, B₁⟩ := g1.sadB
  obtain ⟨β₂, B₂⟩ := g2.sadB
  have hR := g2.hR
  rw [S.q_eq]
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  obtain ⟨d1, d2⟩ := abs_le.mp hd
  have hw : |(u : ℝ) - s₂| ≤ Real.sqrt (v3L n) / 10 ^ 4 := by
    rw [abs_le]; constructor <;> linarith
  have e1 := B₁.piHi u
  have e2 := B₂.piLo u hw
  have key : gd (v3H p) β₁ ((u : ℝ) - s₁) ≤ 1 / (78 / 100) * gd (v3H p) β₂ ((u : ℝ) - s₂) := by
    unfold gd
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    unfold gw
    set y₁ := (u : ℝ) - s₁ with hy₁
    set y₂ := (u : ℝ) - s₂ with hy₂
    have hy1 : |y₁| ≤ 2 * v3H p + 202 / 100 := by rw [abs_le]; constructor <;> linarith
    have hy2 : |y₂| ≤ 2 * v3H p + 202 / 100 := by rw [abs_le]; constructor <;> linarith
    have b1 : |β₁ * y₁| ≤ 1 / (25 * v3H p) * (2 * v3H p + 202 / 100) := by
      rw [abs_mul]; exact mul_le_mul B₁.hβ hy1 (abs_nonneg _) (by positivity)
    have b2 : |β₂ * y₂| ≤ 1 / (25 * v3H p) * (2 * v3H p + 202 / 100) := by
      rw [abs_mul]; exact mul_le_mul B₂.hβ hy2 (abs_nonneg _) (by positivity)
    have b3 : 1 / (25 * v3H p) * (2 * v3H p + 202 / 100) ≤ 94 / 1000 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    have b4 : |(y₂ ^ 2 - y₁ ^ 2) / (2 * v3H p)| ≤ 27 / 1000 := by
      have e : y₂ ^ 2 - y₁ ^ 2 = (s₁ - s₂) * (y₂ + y₁) := by rw [hy₁, hy₂]; ring
      rw [abs_div, abs_of_pos (show 0 < 2 * v3H p by positivity), e, abs_mul, div_le_iff₀ (by positivity)]
      calc |s₁ - s₂| * |y₂ + y₁| ≤ 11 / 1000 * (2 * (2 * v3H p + 202 / 100)) :=
            mul_le_mul hd ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by norm_num)
        _ ≤ _ := by linarith
    have e : -y₁ ^ 2 / (2 * v3H p) + β₁ * y₁
        = (-y₂ ^ 2 / (2 * v3H p) + β₂ * y₂) + ((y₂ ^ 2 - y₁ ^ 2) / (2 * v3H p) + β₁ * y₁ - β₂ * y₂) := by
      ring
    set x := (y₂ ^ 2 - y₁ ^ 2) / (2 * v3H p) + β₁ * y₁ - β₂ * y₂
    have hx1 : x ≤ 22 / 100 := by
      have := (abs_le.mp b1).2; have := (abs_le.mp b2).1; have := (abs_le.mp b4).2
      linarith
    rw [e, Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h3 := Real.add_one_le_exp (-x)
    have h4 : Real.exp x = 1 / Real.exp (-x) := by rw [Real.exp_neg, one_div, inv_inv]
    rw [h4]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hg0 : 0 < gd (v3H p) β₂ ((u : ℝ) - s₂) :=
    div_pos (gw_pos _ _ _) (Real.sqrt_pos.mpr (by positivity))
  calc _ ≤ _ := e1
    _ ≤ 1002 / 1000 * (1 / (78 / 100) * gd (v3H p) β₂ ((u : ℝ) - s₂)) :=
        mul_le_mul_of_nonneg_left key (by norm_num)
    _ ≤ 13 / 10 * (998 / 1000 * gd (v3H p) β₂ ((u : ℝ) - s₂)) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left e2 (by norm_num)

theorem pi_pos (h : ℕ) (q s : ℝ) (u : ℕ) : 0 < v3PiExtrap h q s u := by
  have hν : 0 < v3SaddleNu h q s := by
    unfold v3SaddleNu
    split_ifs with hc
    · exact (exists_tiltedMean_eq hc.1 q hc.2.1 hc.2.2).choose_spec.1
    · exact one_pos
  exact div_pos (tiltedWeight_pos hν _ _) (tiltedZ_pos _ hν _)

theorem label_dist (S : SZ n k p) {W : Finset (Fin n)} (hW : W ∈ labels n (v3ACut n p)) :
    |(W.card : ℝ) - v3S0 n p| ≤ 2 * v3H p + 2 := by
  obtain ⟨h1, h2⟩ := S.label_loc hW
  have := S.hH
  rw [abs_le]; constructor <;> linarith

theorem Qfit_eq {x u : ℕ} (hu : u ≤ n) (hp1 : p < 1) :
    Qfit n x u = v3Mu x p u / v3Mu n p u := by
  unfold Qfit v3Mu
  have h1 : (x.descFactorial u : ℝ) = (u.factorial : ℝ) * (x.choose u : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose x u
  have h2 : (n.descFactorial u : ℝ) = (u.factorial : ℝ) * (n.choose u : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n u
  have h3 : (u.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (n.choose u : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hu).ne'
  have h5 : (1 - p) ^ (u.choose 2) ≠ 0 := pow_ne_zero _ (by linarith)
  rw [h1, h2]; field_simp

/-- The exact two-sided insertion bound: `Q_u w_{M ∪ W} / w_M` lies between `j π_u / μ_u` at the means
after and before the insertion. -/
theorem insert_exact (S : SZ n k p) {M : Finset (Finset (Fin n))} {W : Finset (Fin n)}
    (hM : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)))
    (hW : W ∈ labels n (v3ACut n p)) (hdis : ∀ U ∈ M, Disjoint U W) :
    let v := n - (matchingVerts M).card
    let j := k - M.card
    let v' := n - (matchingVerts (insert W M)).card
    let j' := k - (insert W M).card
    (j : ℝ) * v3PiExtrap (cap n p) (v3q p) ((v' : ℝ) / j') W.card / v3Mu n p W.card * wt n k p M
        ≤ Qfit n v W.card * wt n k p (insert W M) ∧
    Qfit n v W.card * wt n k p (insert W M)
        ≤ (j : ℝ) * v3PiExtrap (cap n p) (v3q p) ((v : ℝ) / j) W.card / v3Mu n p W.card
          * wt n k p M := by
  intro v j v' j'
  obtain ⟨hMΛ, hMd, hMc⟩ := mem_matchingsIn_iff.mp hM
  have hWpos : 0 < W.card := by
    have h1 := (S.label_loc hW).1
    have h2 := S.s0_big
    have h3 := S.hH
    have : (0 : ℝ) < W.card := by linarith
    exact_mod_cast this
  have hWM : W ∉ M := fun h => by
    have := hdis W h
    rw [Finset.disjoint_self_iff_empty] at this
    rw [this] at hWpos; simp at hWpos
  have hM1 : insert W M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) := by
    rw [mem_matchingsIn_iff]
    refine ⟨Finset.insert_subset hW hMΛ, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact hMd.insert fun U hU _ => (hdis U hU).symm
    · rw [Finset.card_insert_of_notMem hWM]; omega
  have hM0 : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) :=
    mem_matchingsIn_iff.mpr ⟨hMΛ, hMd, hMc.trans (Nat.le_succ _)⟩
  have F0 := S.mfacts hM0
  have F1 := S.mfacts hM1
  have hua : W.card ≤ v3ACut n p := card_le_of_mem_labels hW
  have hvv : (matchingVerts (insert W M)).card = (matchingVerts M).card + W.card := by
    rw [card_verts (mem_matchingsIn_iff.mp hM1).2.1, card_verts hMd, Finset.sum_insert hWM, add_comm]
  have hcc : (insert W M).card = M.card + 1 := Finset.card_insert_of_notMem hWM
  have hv' : v' = v - W.card := by
    change n - _ = n - _ - _; rw [hvv]; omega
  have hj' : j' = j - 1 := by change k - _ = k - _ - _; rw [hcc]; omega
  have hsb := S.s_bounds.2
  have hcap := S.cap_cast
  have hloc := S.aCut_loc.1
  have hH := S.hH
  have hsA : (v : ℝ) / j < (cap n p : ℝ) := by rw [hcap]; exact lt_of_le_of_lt F0.hi (by linarith)
  have hsA' : (v' : ℝ) / j' < (cap n p : ℝ) := by
    rw [hcap]; exact lt_of_le_of_lt F1.hi (by linarith)
  have hv2 := F0.hv
  have hj2 : 2 ≤ j := by have := F0.tle; change 2 ≤ k - _; omega
  have hcap1 : 1 ≤ cap n p := by unfold cap; have := S.a_nat; omega
  have huv : W.card < v := by change _ < n - _; omega
  have hR := v3SInt_remove_a_bounds (A₀ := cap n p) (v := v) (l := j) (a := W.card) S.hp1 hcap1 huv hj2
    hsA (by rw [← hv', ← hj']; exact hsA')
  simp only at hR
  rw [← hv', ← hj'] at hR
  have hun : W.card ≤ n := hua.trans S.aCut_loc.2.2.2
  have hmun := S.mu_pos hun
  have hmuv : 0 < v3Mu v p W.card := by
    unfold v3Mu
    have : 0 < v.choose W.card := Nat.choose_pos huv.le
    have : 0 < 1 - p := by linarith [S.hp1]
    positivity
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hw : wt n k p (insert W M)
      = Real.exp (v3SInt (cap n p) (v3q p) v' j' - v3SInt (cap n p) (v3q p) v j) * wt n k p M := by
    unfold wt; rw [← Real.exp_add]; congr 1; ring
  rw [Qfit_eq hun S.hp1, hw]
  have hwM := wt_pos n k p M
  have hup := Real.exp_le_exp.mpr hR.2
  have hlo := Real.exp_le_exp.mpr hR.1
  rw [Real.exp_log (div_pos (mul_pos hj0 (pi_pos _ _ _ _)) hmuv)] at hup hlo
  constructor
  · calc _ = v3Mu v p W.card / v3Mu n p W.card
          * ((j : ℝ) * v3PiExtrap (cap n p) (v3q p) ((v' : ℝ) / j') W.card / v3Mu v p W.card)
          * wt n k p M := by field_simp
      _ ≤ v3Mu v p W.card / v3Mu n p W.card
          * Real.exp (v3SInt (cap n p) (v3q p) v' j' - v3SInt (cap n p) (v3q p) v j)
          * wt n k p M := by gcongr
      _ = _ := by ring
  · calc _ = v3Mu v p W.card / v3Mu n p W.card
          * Real.exp (v3SInt (cap n p) (v3q p) v' j' - v3SInt (cap n p) (v3q p) v j)
          * wt n k p M := by ring
      _ ≤ v3Mu v p W.card / v3Mu n p W.card
          * ((j : ℝ) * v3PiExtrap (cap n p) (v3q p) ((v : ℝ) / j) W.card / v3Mu v p W.card)
          * wt n k p M := by gcongr
      _ = _ := by field_simp

/-- (144). -/
theorem insert_two (S : SZ n k p) {M : Finset (Finset (Fin n))} {W : Finset (Fin n)}
    (hM : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)))
    (hW : W ∈ labels n (v3ACut n p)) (hdis : ∀ U ∈ M, Disjoint U W) (hc : M.card + 1 ≤ mStar n p) :
    rho n k p W.card / 2 * wt n k p M
        ≤ Qfit n (n - (matchingVerts M).card) W.card * wt n k p (insert W M) ∧
    Qfit n (n - (matchingVerts M).card) W.card * wt n k p (insert W M)
        ≤ 2 * rho n k p W.card * wt n k p M := by
  obtain ⟨hlo, hup⟩ := S.insert_exact hM hW hdis
  obtain ⟨hMΛ, hMd, hMc⟩ := mem_matchingsIn_iff.mp hM
  have hM0 : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) :=
    mem_matchingsIn_iff.mpr ⟨hMΛ, hMd, hMc.trans (Nat.le_succ _)⟩
  have hM1 : insert W M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) := by
    rw [mem_matchingsIn_iff]
    refine ⟨Finset.insert_subset hW hMΛ, ?_, (Finset.card_insert_le _ _).trans (by omega)⟩
    rw [Finset.coe_insert]
    exact hMd.insert fun U hU _ => (hdis U hU).symm
  have F0 := S.mfacts hM0
  have F1 := S.mfacts hM1
  obtain ⟨hs1, hs2⟩ := S.s_bounds
  have hun : W.card ≤ n := (card_le_of_mem_labels hW).trans S.aCut_loc.2.2.2
  have hmun := S.mu_pos hun
  have hcap1 : v3ACut n p ≤ cap n p + 3 := by unfold cap; omega
  have hcap2 : cap n p ≤ v3ACut n p := by unfold cap; omega
  have hd := S.label_dist hW
  have hk := S.k_pos
  have hwM := wt_pos n k p M
  have hjk : ((k - M.card : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
  have hjge := F0.jge
  have hF0 := F0.lo
  have hF0' := F0.hi
  have hF1 := F1.lo
  have hF1' := F1.hi
  have r1 := S.pi_ratio (s₁ := ((n - (matchingVerts M).card : ℕ) : ℝ) / ((k - M.card : ℕ) : ℝ))
    (s₂ := (n : ℝ) / k) (h := cap n p) (u := W.card) (by linarith) (by linarith) (by linarith) hs2
    (by rw [abs_le]; constructor <;> linarith) hcap1 hcap2 hd
  have r2 := S.pi_ratio (s₁ := (n : ℝ) / k)
    (s₂ := ((n - (matchingVerts (insert W M)).card : ℕ) : ℝ) / ((k - (insert W M).card : ℕ) : ℝ))
    (h := cap n p) (u := W.card) (by linarith) hs2 (by linarith) (by linarith)
    (by rw [abs_le]; constructor <;> linarith) hcap1 hcap2 hd
  have p0 := pi_pos (cap n p) (v3q p) ((n : ℝ) / k) W.card
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hwM.le) hlo
    unfold rho rhoCap
    rw [div_div, mul_comm (v3Mu n p W.card) 2, ← div_div]
    refine div_le_div_of_nonneg_right ?_ hmun.le
    have p1 := pi_pos (cap n p) (v3q p)
      (((n - (matchingVerts (insert W M)).card : ℕ) : ℝ) / ((k - (insert W M).card : ℕ) : ℝ)) W.card
    calc _ ≤ (k : ℝ) * (13 / 10 * v3PiExtrap (cap n p) (v3q p)
            (((n - (matchingVerts (insert W M)).card : ℕ) : ℝ) / ((k - (insert W M).card : ℕ) : ℝ))
              W.card) / 2 := by gcongr
      _ ≤ 998 / 1000 * (k : ℝ) * v3PiExtrap (cap n p) (v3q p)
            (((n - (matchingVerts (insert W M)).card : ℕ) : ℝ) / ((k - (insert W M).card : ℕ) : ℝ))
              W.card := by have := mul_pos hk p1; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hjge p1.le
  · refine le_trans hup (mul_le_mul_of_nonneg_right ?_ hwM.le)
    unfold rho rhoCap
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hmun.le
    calc _ ≤ (k : ℝ) * (13 / 10 * v3PiExtrap (cap n p) (v3q p) ((n : ℝ) / k) W.card) :=
          mul_le_mul hjk r1 (pi_pos _ _ _ _).le hk.le
      _ ≤ _ := by have := mul_pos hk p0; linarith

end SZ

end ChiGnpE2E.Corr
