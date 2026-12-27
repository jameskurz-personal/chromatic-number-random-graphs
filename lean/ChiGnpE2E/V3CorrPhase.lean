module

public import ChiGnpE2E.V3CorrFixed
import Mathlib.Tactic

/-!
# Sequences with Interior Phase (`V3CorrPhase`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Theorem 1.11(a) and (c) of Paper 13 v4 speak about subsequences whose phase `x_n = log μ_{α₊} / log n`
converges to an interior point. This module shows that there are such subsequences:
* `phase_fixed`: for every constant density `0 < p ≤ 1 - e^{-1/6}` and every `x ∈ (0, 1)`;
* `phase_loglog`: for `p = c₀ / log log n`, every `c₀ ≥ 1` and every `x ∈ (0, 1)`.
In both cases follow one size `j` and take the first `n` with `μ_j ≥ n^x`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-- A size whose mean lies strictly between `1` and `n` is `α₊`. -/
theorem SZ.acut_of_mid {n k j : ℕ} {p c : ℝ} (S : SZ n k p) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (hc : 100 * v3H p + 100 * Real.log (v3L n) ≤ c * v3L n)
    (h1 : 1 ≤ v3Mu n p j) (h2 : v3Mu n p j ≤ Real.exp ((1 - c) * v3L n)) : v3ACut n p = j := by
  have hl := S.logL_ge
  have hH := S.H_pos
  have ha := S.a_nat
  have han := S.aCut_loc.2.2.2
  have hle : j ≤ v3ACut n p := by
    have h3 : 1 / Real.log (Real.log (n : ℝ)) ≤ v3Mu n p j := by
      refine le_trans ?_ h1
      change 1 / Real.log (v3L n) ≤ 1
      rw [div_le_one (by linarith)]; linarith
    unfold v3ACut
    exact Finset.le_sup (f := id) (b := j) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h3⟩)
  by_contra hne
  have hlt : j ≤ v3ACut n p - 1 := by omega
  have hun := mu_unimodal (n := n) (m := v3ACut n p - 1) S.hp0 S.hp1 hj1 hlt (by omega)
  have m1 : Real.exp ((1 - c) * v3L n) < v3Mu n p 1 := by
    have : v3Mu n p 1 = n := by simp [v3Mu]
    rw [this, ← S.exp_L]
    exact Real.exp_lt_exp.mpr (by linarith)
  have m2 : Real.exp ((1 - c) * v3L n) < v3Mu n p (v3ACut n p - 1) := by
    have hm := S.mu_pos (show v3ACut n p - 1 ≤ n by omega)
    rw [← Real.exp_log hm]
    refine Real.exp_lt_exp.mpr ?_
    obtain ⟨a1, -, a3⟩ := S.mu_sharp
    have := (abs_le.mp a1).1
    linarith
  exact absurd ((lt_min m1 m2).trans_le (hun.trans h2)) (lt_irrefl _)

/-- **Crossing.** If one step of `n` changes `μ_j` by a factor at most `2`, then every interior phase occurs
beyond every bound. -/
theorem exists_phase {p : ℕ → ℝ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {M₀ : ℕ}
    (hRG : ∀ n ≥ M₀, RG 3000 n (p n)) (hp2 : ∀ n ≥ M₀, p n ≤ 1 / 2)
    (hstep : ∀ n ≥ M₀, ∀ j : ℕ, (j : ℝ) ≤ v3L n ^ 4 → v3Mu (n + 1) (p (n + 1)) j ≤ 2 * v3Mu n (p n) j)
    (hsmall : ∀ n ≥ M₀, 100 * v3H (p n) + 100 * Real.log (v3L n) ≤ (1 - x) / 2 * v3L n) (M : ℕ) :
    ∃ n ≥ M, M₀ ≤ n ∧ Real.exp (x * v3L n) ≤ v3Mu n (p n) (v3ACut n (p n)) ∧
      v3Mu n (p n) (v3ACut n (p n)) ≤ 2 * Real.exp (x * v3L n) := by
  set n₀ := max M M₀ with hn₀
  have hge : ∀ n ≥ n₀, M₀ ≤ n := fun n hn => (le_max_right _ _).trans hn
  have S₀ := (hRG n₀ (le_max_right _ _)).sz_k0
  set j := v3ACut n₀ (p n₀) + 1 with hj
  have ha := S₀.a_nat
  have hLmono : ∀ m n : ℕ, n₀ ≤ m → m ≤ n → v3L m ≤ v3L n := fun m n hm hmn =>
    Real.log_le_log ((hRG m (hge m hm)).n_pos) (by exact_mod_cast hmn)
  have hjL : ∀ n ≥ n₀, (j : ℝ) ≤ v3L n ^ 4 := by
    intro n hn
    have h1 := S₀.a_le_cube
    have h2 := S₀.hL
    have h3 : (j : ℝ) ≤ v3L n₀ ^ 4 := by
      rw [hj]; push_cast
      have h4 : (1 : ℝ) ≤ v3L n₀ ^ 3 := one_le_pow₀ (by linarith)
      have h5 : v3L n₀ ^ 4 = v3L n₀ * v3L n₀ ^ 3 := by ring
      rw [h5]; nlinarith
    exact h3.trans (pow_le_pow_left₀ S₀.L_pos.le (hLmono n₀ n le_rfl hn) 4)
  have hexp1 : ∀ n ≥ n₀, 1 ≤ Real.exp (x * v3L n) := fun n hn =>
    Real.one_le_exp (by have := (hRG n (hge n hn)).sz_k0.L_pos; positivity)
  -- start
  have hstart : v3Mu n₀ (p n₀) j < Real.exp (x * v3L n₀) := by
    have h1 := hexp1 n₀ le_rfl
    have hℓ := S₀.logL_ge
    by_cases h : j ≤ n₀
    · have h2 : ¬ 1 / Real.log (Real.log (n₀ : ℝ)) ≤ v3Mu n₀ (p n₀) j := by
        intro h3
        have : j ≤ v3ACut n₀ (p n₀) := by
          unfold v3ACut
          exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h3⟩)
        omega
      have h3 : 1 / Real.log (Real.log (n₀ : ℝ)) < 1 := by
        change 1 / Real.log (v3L n₀) < 1
        rw [div_lt_one (by linarith)]; linarith
      linarith [not_le.mp h2]
    · have : v3Mu n₀ (p n₀) j = 0 := by
        unfold v3Mu; rw [Nat.choose_eq_zero_of_lt (not_le.mp h)]; simp
      linarith
  -- end
  have hend : ∃ n, n₀ ≤ n ∧ Real.exp (x * v3L n) ≤ v3Mu n (p n) j := by
    set κ : ℝ := (1 / 2 : ℝ) ^ (j.choose 2) with hκ
    have hκ0 : 0 < κ := by positivity
    set n := max (max n₀ (2 * j)) (max 2 ⌈4 * (j.factorial : ℝ) / κ⌉₊) with hn
    have b1 : n₀ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
    have b2 : 2 * j ≤ n := (le_max_right _ _).trans (le_max_left _ _)
    have b3 : 2 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have b4' : ⌈4 * (j.factorial : ℝ) / κ⌉₊ ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    have b4 : 4 * (j.factorial : ℝ) / κ ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr b4')
    have Sn := (hRG n (hge n b1)).sz_k0
    have hle : Real.exp (x * v3L n) ≤ n := by
      rw [← Sn.exp_L]; exact Real.exp_le_exp.mpr (by have := Sn.L_pos; nlinarith)
    refine ⟨n, b1, hle.trans ?_⟩
    have hp := hp2 n (hge n b1)
    have hf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
    have h1 : ((n : ℝ) / 2) ^ 2 ≤ (j.factorial : ℝ) * (n.choose j : ℝ) := by
      have h2 := Nat.pow_sub_le_descFactorial n j
      rw [Nat.descFactorial_eq_factorial_mul_choose] at h2
      have h3 : ((n + 1 - j : ℕ) : ℝ) ^ j ≤ (j.factorial : ℝ) * (n.choose j : ℝ) := by exact_mod_cast h2
      refine le_trans ?_ h3
      have h4 : (n : ℝ) / 2 ≤ ((n + 1 - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast
        have : (2 : ℝ) * j ≤ n := by exact_mod_cast b2
        linarith
      have h5 : (1 : ℝ) ≤ n / 2 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast b3
        linarith
      calc ((n : ℝ) / 2) ^ 2 ≤ ((n : ℝ) / 2) ^ j := pow_le_pow_right₀ h5 (by omega)
        _ ≤ _ := pow_le_pow_left₀ (by linarith) h4 _
    have h2 : κ ≤ (1 - p n) ^ (j.choose 2) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    rw [div_le_iff₀ hκ0] at b4
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    unfold v3Mu
    refine le_of_mul_le_mul_left ?_ hf
    calc (j.factorial : ℝ) * n ≤ ((n : ℝ) / 2) ^ 2 * κ := by nlinarith
      _ ≤ (j.factorial : ℝ) * (n.choose j : ℝ) * (1 - p n) ^ (j.choose 2) := by gcongr
      _ = _ := by ring
  -- the first crossing
  set n := Nat.find hend with hn
  obtain ⟨c1, c2⟩ := Nat.find_spec hend
  rw [← hn] at c1 c2
  have hne : n ≠ n₀ := fun h => by rw [h] at c2; linarith
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm0 : n₀ ≤ m := by omega
  have hprev : v3Mu m (p m) j < Real.exp (x * v3L m) := by
    have := Nat.find_min hend (show m < Nat.find hend by rw [← hn]; omega)
    rw [not_and, not_le] at this
    exact this hm0
  have s1 := hstep m (hge m hm0) j (hjL m hm0)
  rw [← hm] at s1
  have hmn : Real.exp (x * v3L m) ≤ Real.exp (x * v3L n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hLmono m n hm0 (by omega)) hx0.le)
  have hup : v3Mu n (p n) j ≤ 2 * Real.exp (x * v3L n) := by linarith
  have Sn := (hRG n (hge n c1)).sz_k0
  have hsm := hsmall n (hge n c1)
  have heq := Sn.acut_of_mid (j := j) (c := (1 - x) / 2) (by omega) (by
      by_contra h
      have : v3Mu n (p n) j = 0 := by unfold v3Mu; rw [Nat.choose_eq_zero_of_lt (not_le.mp h)]; simp
      linarith [hexp1 n c1]) hsm ((hexp1 n c1).trans c2) (hup.trans (by
      have h2 : (2 : ℝ) ≤ Real.exp ((1 - x) / 2 * v3L n) := by
        have h3 := Real.add_one_le_exp ((1 - x) / 2 * v3L n)
        have h4 := Sn.logL_ge; have h5 := Sn.H_pos; linarith
      calc 2 * Real.exp (x * v3L n) ≤ Real.exp ((1 - x) / 2 * v3L n) * Real.exp (x * v3L n) := by gcongr
        _ = _ := by rw [← Real.exp_add]; congr 1; ring))
  exact ⟨n, (le_max_left _ _).trans c1, hge n c1, by rw [heq]; exact c2, by rw [heq]; exact hup⟩

/-- The phases of the crossing points converge to `x`. -/
theorem phase_seq {p : ℕ → ℝ} {x : ℝ}
    (h : ∀ M : ℕ, ∃ n ≥ M, 2 ≤ n ∧ Real.exp (x * v3L n) ≤ v3Mu n (p n) (v3ACut n (p n)) ∧
      v3Mu n (p n) (v3ACut n (p n)) ≤ 2 * Real.exp (x * v3L n)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ Tendsto (fun j => Real.log (v3Mu (N j) (p (N j)) (v3ACut (N j) (p (N j))))
      / v3L (N j)) atTop (𝓝 x) := by
  obtain ⟨N, hNm, hN⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr h)
  refine ⟨N, hNm, ?_⟩
  have hL : Tendsto (fun j => v3L (N j)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hNm.tendsto_atTop
  have h1 : Tendsto (fun j => x + 1 / v3L (N j)) atTop (𝓝 x) := by
    have := (hL.inv_tendsto_atTop).const_add x
    rw [add_zero] at this
    exact this.congr fun j => by simp [one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun j => ?_) (fun j => ?_)
  all_goals
    obtain ⟨g0, g1, g2⟩ := hN j
    have hL0 : 0 < v3L (N j) := Real.log_pos (by exact_mod_cast g0)
    have hm : 0 < v3Mu (N j) (p (N j)) (v3ACut (N j) (p (N j))) := (Real.exp_pos _).trans_le g1
  · change x ≤ _
    rw [le_div_iff₀ hL0]
    have := Real.log_le_log (Real.exp_pos _) g1
    rwa [Real.log_exp] at this
  · rw [div_le_iff₀ hL0, add_mul, one_div, inv_mul_cancel₀ hL0.ne']
    have := Real.log_le_log hm g2
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
    linarith [Real.log_two_lt_d9]

/-- Smallness of `H` and `log L` against `L` along `RG`. -/
theorem small_ev {p : ℕ → ℝ} (hRG : ∀ᶠ n in atTop, RG 3000 n (p n)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, 100 * v3H (p n) + 100 * Real.log (v3L n) ≤ c * v3L n := by
  have hL : Tendsto (fun n : ℕ => v3L n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hRG, hL.eventually_ge_atTop ((300 / c) ^ 2)] with n R h1
  have S := R.sz_k0
  have hL0 := S.L_pos
  have hH0 := S.H_pos
  have hsq := Real.mul_self_sqrt hL0.le
  have h3 : 300 / c ≤ Real.sqrt (v3L n) := Real.le_sqrt_of_sq_le h1
  rw [div_le_iff₀ hc] at h3
  have hH : v3H (p n) ≤ Real.sqrt (v3L n) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := S.Hpow (i := 2) (by norm_num); have := pow_pos hH0 2; linarith
  have hlog := log_le_two_sqrt hL0
  have hs0 := Real.sqrt_nonneg (v3L n)
  nlinarith

/-- **Interior phases at constant density.** For every fixed `0 < p ≤ 1 - e^{-1/6}` and every `x ∈ (0, 1)` there
is an infinite sequence of integers along which the phase tends to `x`. -/
theorem phase_fixed {p x : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 - Real.exp (-1 / 6)) (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      Tendsto (fun j => Real.log (v3Mu (N j) p (v3ACut (N j) p)) / v3L (N j)) atTop (𝓝 x) := by
  have hH := six_le_v3H hp0 hp1
  have hplt : p < 1 := by have := Real.exp_pos (-1 / 6 : ℝ); linarith
  have hL : Tendsto (fun n : ℕ => v3L n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨L₀, h0⟩ := exists_RG (v3H p) 3000 (by linarith) (by norm_num)
  have hRG : ∀ᶠ n : ℕ in atTop, RG 3000 n p := by
    filter_upwards [hL.eventually_ge_atTop (max L₀ (Real.exp 1))] with n hn
    refine h0 n p ((le_max_left _ _).trans hn) hp0 hplt hH ?_
    have h1 : 1 ≤ Real.log (v3L n) := by
      rw [Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le ((le_max_right _ _).trans hn))]
      exact (le_max_right _ _).trans hn
    nlinarith
  have hsm := small_ev (p := fun _ => p) hRG (show 0 < (1 - x) / 2 by linarith)
  obtain ⟨M₀, hM⟩ := eventually_atTop.mp (hRG.and hsm)
  refine phase_seq (p := fun _ => p) fun M => ?_
  have hstep : ∀ n ≥ M₀, ∀ j : ℕ, (j : ℝ) ≤ v3L n ^ 4 → v3Mu (n + 1) p j ≤ 2 * v3Mu n p j := by
    intro n hn j hj
    have S := (hM n hn).1.sz_k0
    have hjn : 2 * j ≤ n + 1 := by
      have h1 := S.Lpow_n (i := 5) (by norm_num)
      have h2 : 2 * (j : ℝ) ≤ n := by
        calc 2 * (j : ℝ) ≤ v3L n * v3L n ^ 4 := by
              have := S.hL; have := pow_pos S.L_pos 4; nlinarith
          _ = v3L n ^ 5 := by ring
          _ ≤ n := h1
      have : 2 * j ≤ n := by exact_mod_cast h2
      omega
    have h1 : ((n + 1).choose j : ℝ) ≤ 2 * (n.choose j : ℝ) := by
      have h2 := Nat.choose_mul_succ_eq n j
      have h3 : (n.choose j : ℝ) * ((n : ℝ) + 1) = ((n + 1).choose j : ℝ) * ((n : ℝ) + 1 - j) := by
        have h4 : ((n + 1 - j : ℕ) : ℝ) = (n : ℝ) + 1 - j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [← h4]; exact_mod_cast h2
      have h5 : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) + 1 - j := by
        have : (2 : ℝ) * j ≤ n + 1 := by exact_mod_cast hjn
        linarith
      have h6 : (0 : ℝ) ≤ ((n + 1).choose j : ℝ) := Nat.cast_nonneg _
      have h7 := mul_le_mul_of_nonneg_left h5 h6
      have h8 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      refine le_of_mul_le_mul_right ?_ h8
      linarith
    unfold v3Mu
    have := mul_le_mul_of_nonneg_right h1 (pow_nonneg (show 0 ≤ 1 - p by linarith) (j.choose 2))
    linarith
  obtain ⟨n, h1, h2, h3, h4⟩ := exists_phase (p := fun _ => p) hx0 hx1 (M₀ := M₀) (fun n hn => (hM n hn).1)
    (fun n hn => (hM n hn).1.sz_k0.p_le_half) hstep (fun n hn => (hM n hn).2) M
  exact ⟨n, h1, (hM n h2).1.sz_k0.two_le_n, h3, h4⟩

/-- **Interior phases with `p → 0`.** For `p = c₀ / log log n` with fixed `c₀ ≥ 1` and every `x ∈ (0, 1)` there
is an infinite sequence of integers along which the phase tends to `x`. -/
theorem phase_loglog {c₀ x : ℝ} (hc : 1 ≤ c₀) (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ Tendsto (fun j => Real.log (v3Mu (N j) (pc c₀ (N j))
      (v3ACut (N j) (pc c₀ (N j)))) / v3L (N j)) atTop (𝓝 x) := by
  obtain ⟨M₁, hM₁⟩ := rg_fixed (show 0 < c₀ by linarith)
  have hRG : ∀ᶠ n : ℕ in atTop, RG 3000 n (pc c₀ n) := eventually_atTop.mpr ⟨M₁, fun n hn => (hM₁ n hn).2⟩
  have hsm := small_ev hRG (show 0 < (1 - x) / 2 by linarith)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp hsm
  refine phase_seq fun M => ?_
  have b1 : ∀ n ≥ max M₁ M₂, M₁ ≤ n := fun n hn => (le_max_left _ _).trans hn
  obtain ⟨n, h1, h2, h3, h4⟩ := exists_phase (p := pc c₀) hx0 hx1 (M₀ := max M₁ M₂)
    (fun n hn => (hM₁ n (b1 n hn)).2) (fun n hn => (hM₁ n (b1 n hn)).2.sz_k0.p_le_half)
    (fun n hn j hj => mu_step_n hc (hM₁ n (b1 n hn)).1 (hM₁ (n + 1) (by have := b1 n hn; omega)).1 hj)
    (fun n hn => hM₂ n ((le_max_right _ _).trans hn)) M
  exact ⟨n, h1, (hM₁ n (b1 n h2)).2.sz_k0.two_le_n, h3, h4⟩

end ChiGnpE2E.Corr
