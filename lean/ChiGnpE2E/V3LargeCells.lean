module

public import ChiGnpE2E.V3CoreSizes
public import ChiGnpE2E.V3NearNumerics
import Mathlib.Tactic

/-!
# Large cells on every core

The sum over large common cells is governed by the top size: it is small when
`(l π)² / μ` is small for the cap.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- The supply on the core, at the tilted density, is at least half the supply on `n` vertices. -/
theorem v3_core_supply {n v' a : ℕ} {p θ : ℝ} (hp : p ≤ 1 / 2) (hav : a ≤ v') (hn : 1 ≤ n)
    (h1 : (a : ℝ) * ((n : ℝ) - v' + a) ≤ n / 8) (h2 : (θ - v3q p) * (a.choose 2 : ℝ) ≤ 1 / 8)  :
    v3Mu n p a / 2 ≤ (v'.choose a : ℝ) * Real.exp (-θ * (a.choose 2 : ℝ)) := by
  have hn0 : 0 < (n : ℝ) := by positivity
  have hf : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
  have h3 : ((v' : ℝ) - a) ^ a / a.factorial ≤ v'.choose a := by
    have h := pow_sub_div_factorial_le_choose hav
    rwa [Nat.cast_sub hav] at h
  have h4 : (n.choose a : ℝ) ≤ (n : ℝ) ^ a / a.factorial := choose_le_pow_div_factorial n a
  have hav' : (a : ℝ) ≤ v' := by exact_mod_cast hav
  have h5 : (n : ℝ) ^ a * (7 / 8) ≤ ((v' : ℝ) - a) ^ a := by
    have h6 : (v' : ℝ) - a = n * (1 + -(((n : ℝ) - v' + a) / n)) := by field_simp; ring
    have h7 : ((n : ℝ) - v' + a) / n ≤ 1 := by rw [div_le_one hn0]; linarith only [hav']
    rw [h6, mul_pow]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (one_add_mul_le_pow (by linarith only [h7]) a)) (by positivity)
    have h8 : (a : ℝ) * (((n : ℝ) - v' + a) / n) ≤ 1 / 8 := by
      rw [← mul_div_assoc, div_le_iff₀ hn0]; linarith only [h1]
    linarith only [h8]
  have h1p : 0 < 1 - p := by linarith only [hp]
  have h9 : (1 - p) ^ (a.choose 2) = Real.exp (-v3q p * (a.choose 2 : ℝ)) := by
    unfold v3q; rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h1p]
  have h10 : Real.exp (-v3q p * (a.choose 2 : ℝ)) * (7 / 8) ≤ Real.exp (-θ * (a.choose 2 : ℝ)) := by
    rw [show -θ * (a.choose 2 : ℝ) = -v3q p * (a.choose 2 : ℝ) + -((θ - v3q p) * (a.choose 2 : ℝ)) by ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith only [Real.add_one_le_exp (-((θ - v3q p) * (a.choose 2 : ℝ))), h2]
  have h11 : (n.choose a : ℝ) * (7 / 8) ≤ v'.choose a := by
    refine le_trans (mul_le_mul_of_nonneg_right h4 (by norm_num)) (le_trans ?_ h3)
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h5 hf.le
  have h12 := mul_le_mul h11 h10 (by positivity) (Nat.cast_nonneg _)
  unfold v3Mu
  rw [h9]
  have h13 : 0 ≤ (n.choose a : ℝ) * Real.exp (-v3q p * (a.choose 2 : ℝ)) := by positivity
  linarith only [h12, h13]

/-- One step of the core supply. -/
theorem v3_core_step {v' h : ℕ} {θ B y : ℝ} (hh : 1 ≤ h) (hv : h ≤ v') (hB : (v' : ℝ) ≤ B * h)
    (hy : B * Real.exp (-θ * h) ≤ y) (hB0 : 0 ≤ B) :
    ((v'.choose (h + 1) : ℝ) * Real.exp (-θ * ((h + 1).choose 2 : ℝ))) /
      ((v'.choose h : ℝ) * Real.exp (-θ * (h.choose 2 : ℝ))) ≤ y := by
  have hc : (0 : ℝ) < (v'.choose h : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hv)
  have hh0 : (0 : ℝ) < h := by positivity
  rw [div_le_iff₀ (by positivity)]
  have h1 : (v'.choose (h + 1) : ℝ) * (h + 1) = v'.choose h * ((v' : ℝ) - h) := by
    have := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq v' h)
    push_cast [Nat.cast_sub hv] at this; exact this
  have h2 : (v'.choose (h + 1) : ℝ) ≤ v'.choose h * B := by
    have h3 : (v'.choose h : ℝ) * ((v' : ℝ) - h) ≤ v'.choose h * (B * (h + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hB, hB0, hh0]) hc.le
    rw [← h1, ← mul_assoc] at h3
    exact le_of_mul_le_mul_right h3 (by positivity)
  have h4 : ((h + 1).choose 2 : ℝ) = h.choose 2 + h := by rw [choose_two_cast, choose_two_cast]; push_cast; ring
  rw [h4, mul_add, Real.exp_add]
  have h5 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ Real.exp (-θ * (h.choose 2 : ℝ)) * Real.exp (-θ * h) by positivity)
  have h6 := mul_le_mul_of_nonneg_left hy (show 0 ≤ (v'.choose h : ℝ) * Real.exp (-θ * (h.choose 2 : ℝ)) by positivity)
  linarith only [h5, h6]

theorem v3_large_cells {δ₀ : ℝ} (hδ : 0 < δ₀) : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    ∀ A₀ : ℕ, A₀ = v3ACut n p ∨ A₀ = v3ACut n p - 1 → ∀ v l (b : Fin l → ℕ), V3Prof n p A₀ v l b →
    ∀ v' U M : ℕ, V3CorePt n p v l v' U M → V3CoreB (1 / 1000) n p A₀ v l v' U M b →
    (l * v3PiExtrap A₀ (v3q p) ((v : ℝ) / l) A₀) ^ 2 ≤ ρ₀ * v3Mu n p A₀ →
    ∀ θ : ℝ, -Real.log (1 - (M : ℝ) / U) ≤ θ → θ ≤ -Real.log (1 - (M : ℝ) / U) + 300 * v3L n ^ 2 / n →
    ∑ h ∈ Icc (v3Cut v l) A₀, ((∑ i, ((b i).choose h : ℝ)) * (∑ j, ((b j).choose h : ℝ))) /
      ((v'.choose h : ℝ) * Real.exp (-θ * (h.choose 2 : ℝ))) ≤ δ₀ := by
  obtain ⟨Λ₀, h0, hwin⟩ := v3_window_pi (show (0 : ℝ) < 1 by norm_num) le_rfl
  obtain ⟨Λ₁, _, hΛ₁⟩ := v3_poly_exp 5 (10 ^ 6 * Real.exp 200 / δ₀) (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨min (δ₀ / 8) 1, by positivity, max Λ₀ (max Λ₁ (10 ^ 9)), h0.trans (le_max_left _ _),
    fun n p h A₀ hA v l b hb v' U M hc hB hR θ hθ1 hθ2 => ?_⟩
  have hP := hΛ₁ _ (((le_max_left _ _).trans (le_max_right _ _)).trans h.big)
  have hL9 : 10 ^ 9 ≤ v3L n := ((le_max_right _ _).trans (le_max_right _ _)).trans h.big
  have hband := hc.band
  obtain ⟨hs0, _, _, _, _, hπ⟩ := hwin n p (h.mono (le_max_left _ _)) A₀ hA ((v : ℝ) / l) (hband.trans (by norm_num))
  clear hΛ₁ hwin
  have hL := h.L0
  have hn := h.n0
  have g := hB.geo
  have hl0 : 0 < (l : ℝ) := by have := hB.l2; positivity
  have hv'0 : 0 < (v' : ℝ) := by linarith only [g.nv, hn]
  set s := (v : ℝ) / l
  set π := v3PiExtrap A₀ (v3q p) s
  set μ := v3Mu n p A₀ with hμ
  set W : ℕ → ℝ := fun j => (v'.choose j : ℝ) * Real.exp (-θ * (j.choose 2 : ℝ)) with hW
  have hpow : ∀ i j : ℕ, i ≤ j → v3L n ^ i ≤ v3L n ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hL9]) hij
  have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL9])
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsqL : 10 ^ 12 * v3L n ^ 20 ≤ Real.sqrt n := by linarith only [hB.poly]
  have hsqexp : Real.sqrt n = Real.exp (1 / 2 * v3L n) := by
    conv_lhs => rw [h.nexp, ← Real.exp_half]
    congr 1; ring
  have hnL : 10 ^ 24 * v3L n ^ 20 ≤ n := by
    have := mul_le_mul hsqL (show 10 ^ 12 ≤ Real.sqrt n by linarith only [hsqL, hpow1 20]) (by positivity) hsq0.le
    rw [hss] at this; linarith only [this]
  have hAv : A₀ ≤ v' := by
    have : (A₀ : ℝ) ≤ v' := by linarith only [hB.A5, hnL, g.nv, hpow 2 20 (by norm_num), hpow1 20]
    exact_mod_cast this
  have hcut1 : 86 / 100 * s ≤ v3Cut v l := Nat.le_ceil _
  have hcut2 : (v3Cut v l : ℝ) < 86 / 100 * s + 1 := Nat.ceil_lt_add_one (by positivity)
  have hcutA : v3Cut v l + 5 ≤ A₀ := by
    have h1 := hB.As
    have : ((v3Cut v l + 5 : ℕ) : ℝ) ≤ A₀ := by push_cast; linarith only [hcut2, h1, h.H1, hL9, hs0]
    exact_mod_cast this
  have hcut0 : 1 ≤ v3Cut v l := by
    have h1 := hB.s4
    have h2 := g.s2
    have : (1 : ℝ) ≤ v3Cut v l := by linarith only [hcut1, h1, h2]
    exact_mod_cast this
  have hdθ : θ - v3q p ≤ 304 * v3L n ^ 2 / n := by
    have h1 := (abs_le.mp g.qq).2
    have h2 : 4 * v3L n / n ≤ 4 * v3L n ^ 2 / n := div_le_div_of_nonneg_right (by have := hpow 1 2 (by norm_num); linarith only [this, pow_one (v3L n)]) hn.le
    have h3 : 304 * v3L n ^ 2 / n = 4 * v3L n ^ 2 / n + 300 * v3L n ^ 2 / n := by ring
    linarith only [h1, h2, h3, hθ2]
  have hchoose : (A₀.choose 2 : ℝ) ≤ 25 * v3L n ^ 4 := by
    have h1 : (A₀.choose 2 : ℝ) ≤ (A₀ : ℝ) ^ 2 := by rw [choose_two_cast]; nlinarith only [sq_nonneg (A₀ : ℝ), Nat.cast_nonneg (α := ℝ) A₀]
    refine h1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hB.A5 2).trans_eq (by ring))
  have hWtop : μ / 2 ≤ W A₀ := by
    refine v3_core_supply h.ph hAv (by have := h.n2; omega) ?_ ?_
    · have h1 := hc.gap
      have h2 : (n : ℝ) - v' + A₀ ≤ 2 * (Real.sqrt n * v3L n ^ 3) := by
        have h3 : 5 * v3L n ^ 2 ≤ Real.sqrt n * v3L n ^ 3 := by
          have h4 := mul_le_mul (show 5 ≤ Real.sqrt n by linarith only [hsqL, hpow1 20]) (hpow 2 3 (by norm_num)) (by positivity) hsq0.le
          exact h4
        linarith only [h1, h3, hB.A5]
      have h3 : 0 ≤ (n : ℝ) - v' + A₀ := by
        have h4 : (v' : ℝ) ≤ n := by exact_mod_cast hc.vv.trans hc.vn
        linarith only [h4, Nat.cast_nonneg (α := ℝ) A₀]
      have h4 := mul_le_mul hB.A5 h2 h3 (by positivity)
      have h5 := mul_le_mul_of_nonneg_left hsqL hsq0.le
      rw [hss] at h5
      have h6 := mul_le_mul_of_nonneg_left (hpow 5 20 (by norm_num)) hsq0.le
      have h7 : 0 ≤ Real.sqrt n * v3L n ^ 20 := by positivity
      linarith only [h4, h5, h6, h7, show 5 * v3L n ^ 2 * (2 * (Real.sqrt n * v3L n ^ 3)) = 10 * (Real.sqrt n * v3L n ^ 5) by ring]
    · refine (mul_le_mul_of_nonneg_right hdθ (Nat.cast_nonneg _)).trans ?_
      have h1 := mul_le_mul_of_nonneg_left hchoose (show 0 ≤ 304 * v3L n ^ 2 / n by positivity)
      refine h1.trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hn]
      linarith only [hnL, hpow 6 20 (by norm_num), hpow1 20, show 304 * v3L n ^ 2 * (25 * v3L n ^ 4) = 7600 * v3L n ^ 6 by ring]
  have hμL : 1 ≤ v3L n * μ := by
    have h1 := h.muL
    rcases hA with hA | hA
    · rw [hμ, hA]; exact h1
    · rw [hμ, hA]
      refine h1.trans (mul_le_mul_of_nonneg_left (le_trans ?_ h.m3) hL.le)
      refine le_mul_of_one_le_left h.mu0.le ?_
      rw [le_div_iff₀ h.s0, one_mul]
      linarith only [h.s2, hnL, hpow 2 20 (by norm_num), hpow1 20]
  have hμ0 : 0 < μ := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos hL.le (not_lt.mp hneg)
    linarith only [this, hμL]
  have hWpos : ∀ j ≤ v', 0 < W j := fun j hj => mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj)) (Real.exp_pos _)
  set x := (v' : ℝ) ^ (6 / 10 : ℝ)
  have hx0 : 0 < x := Real.rpow_pos_of_pos hv'0 _
  have hxinv : (v' : ℝ) ^ (-(6 / 10 : ℝ)) = 1 / x := by rw [Real.rpow_neg hv'0.le, one_div]
  -- monotone supply
  have hstep : ∀ h' : ℕ, v3Cut v l ≤ h' → h' < A₀ → W (h' + 1) / W h' ≤ (v' : ℝ) ^ (-(6 / 10 : ℝ)) := by
    intro j hj1 hj2
    have hj : 86 / 100 * s ≤ j := hcut1.trans (by exact_mod_cast hj1)
    refine v3_core_step (B := 6 / 5 * l) (hcut0.trans hj1) (hj2.le.trans hAv) ?_ ?_ (by positivity)
    · have h1 : (v' : ℝ) = l * ((v' : ℝ) / l) := by field_simp
      have h2 := mul_le_mul_of_nonneg_left (g.s2.trans (show s ≤ 6 / 5 * (j : ℝ) by linarith only [hj, hs0])) hl0.le
      linarith only [h1, h2]
    · rw [Real.rpow_def_of_pos hv'0]
      have hl' : 6 / 5 * (l : ℝ) = Real.exp (Real.log (6 / 5) + Real.log l) := by
        rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hl0]
      rw [hl', ← Real.exp_add, Real.exp_le_exp]
      have h1 : Real.log (6 / 5) ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have h2 : 86 / 100 * (2 * Real.log l - 1 / 1000) ≤ θ * j := by
        have h3 := (abs_le.mp g.qs).1
        have h4 := mul_le_mul hθ1 (show 86 / 100 * ((v' : ℝ) / l) ≤ j by linarith only [hj, g.s2]) (by positivity) (hB.q0.le.trans hθ1)
        linarith only [h3, h4]
      have h3 : Real.log v' ≤ Real.log l + 1 / 1000 * v3L n := by
        have h4 : (v' : ℝ) ≤ l * (3 * v3L n ^ 2) := by
          have h5 : (v' : ℝ) = l * ((v' : ℝ) / l) := by field_simp
          have h6 := mul_le_mul_of_nonneg_left (g.s2.trans g.sU) hl0.le
          linarith only [h5, h6]
        have h5 := Real.log_le_log hv'0 h4
        rw [Real.log_mul hl0.ne' (by positivity)] at h5
        linarith only [h5, hB.lL]
      linarith only [h1, h2, h3, g.ll, hL9]
  have hmono : ∀ d : ℕ, v3Cut v l + d ≤ A₀ → W A₀ * x ^ d ≤ W (A₀ - d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hstep (A₀ - (d + 1)) (by omega) (by omega)
      rw [show A₀ - (d + 1) + 1 = A₀ - d by omega, hxinv, div_le_div_iff₀ (hWpos _ (by omega)) hx0, one_mul] at h2
      rw [pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h1 hx0.le).trans h2
  have hsv : Real.sqrt n / 2 ≤ Real.sqrt v' := by
    rw [div_le_iff₀ (by norm_num), ← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith only [g.nv, hv'0])
  have hsv0 : 0 < Real.sqrt v' := Real.sqrt_pos.mpr hv'0
  have hv1 : 1 ≤ (v' : ℝ) := by have := hB.v2; exact_mod_cast (by omega : 1 ≤ v')
  have hxs : Real.sqrt v' ≤ x := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hx1 : 1 ≤ x := (Real.one_le_sqrt.mpr hv1).trans hxs
  have hx5 : x ^ 5 = (v' : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv'0.le]; norm_num
  let m : ℕ → ℕ := fun j => (univ.filter (fun i => b i = j)).card
  have hml : ∀ j, (m j : ℝ) ≤ l := fun j => by
    have := card_le_univ (univ.filter (fun i => b i = j)); rw [Fintype.card_fin] at this; exact_mod_cast this
  have hπ0 : ∀ j, 0 ≤ π j := fun j => by
    obtain ⟨hν, _⟩ := v3SaddleNu_spec hB.A1 (v3q p) hs0 (by linarith only [hB.As, h.H0] : s < A₀)
    exact (div_pos (tiltedWeight_pos hν _ j) (tiltedZ_pos _ hν _)).le
  have hRtop : (m A₀ : ℝ) ^ 2 / W A₀ ≤ 2 * min (δ₀ / 8) 1 := by
    rw [div_le_iff₀ (hWpos _ hAv)]
    have h1 := (pow_le_pow_left₀ (Nat.cast_nonneg _) hb.top 2).trans hR
    have h2 := mul_le_mul_of_nonneg_left hWtop (show 0 ≤ 2 * min (δ₀ / 8) 1 by positivity)
    linarith only [h1, h2]
  -- lower sizes
  set ξ := (8 * v3L n + 8 * Real.exp 200) / Real.sqrt v' with hξ
  have hRlow : ∀ j ∈ Icc (v3Cut v l) (A₀ - 1), (m j : ℝ) ^ 2 / W j ≤ ξ := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
    have hjA : j < A₀ := by omega
    obtain ⟨d, hd⟩ : ∃ d, A₀ - d = j ∧ d = A₀ - j := ⟨A₀ - j, by omega, rfl⟩
    have hW1 := hmono d (by omega)
    rw [hd.1] at hW1
    have hWj := hWpos j (by omega)
    rw [hξ, div_le_div_iff₀ hWj hsv0]
    have hWA0 : 0 < W A₀ := hWpos _ hAv
    by_cases hd5 : 5 ≤ d
    · have h1 : (m j : ℝ) ^ 2 ≤ 4 * (v' : ℝ) ^ 2 := by
        have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ((hml j).trans (g.ln.trans g.nv)) 2
        linarith only [h2]
      have h2 : (v' : ℝ) ^ 3 ≤ 2 * v3L n * W j := by
        have h3 : x ^ 5 ≤ x ^ d := pow_le_pow_right₀ hx1 hd5
        have h4 : 1 ≤ 2 * v3L n * W A₀ := by
          have h5 := mul_le_mul_of_nonneg_left hWtop hL.le; linarith only [h5, hμL]
        have h6 := mul_le_mul h4 h3 (by positivity) (by positivity)
        have h7 := mul_le_mul_of_nonneg_left hW1 (show 0 ≤ 2 * v3L n by positivity)
        rw [hx5] at h6
        linarith only [h6, h7]
      have h3 : Real.sqrt v' ≤ v' := (Real.sqrt_le_left hv'0.le).mpr (by nlinarith only [hv1])
      have h4 := mul_le_mul h1 h3 hsv0.le (by positivity)
      have h5 : 0 ≤ Real.exp 200 * W j := by positivity
      linarith only [h4, h2, h5]
    · have hjs : |(j : ℝ) - s| ≤ 10 * v3L n ∧ |(A₀ : ℝ) - s| ≤ 10 * v3L n ∧ (A₀ : ℝ) - 4 ≤ j := by
        have h1 : (A₀ : ℝ) ≤ j + 4 := by exact_mod_cast (show A₀ ≤ j + 4 by omega)
        have h2 : (j : ℝ) ≤ A₀ := by exact_mod_cast hjA.le
        have h3 := hB.As
        have h4 := hB.Ah
        have h5 := h.H0
        refine ⟨?_, ?_, by linarith only [h1]⟩ <;> rw [abs_le] <;> constructor <;> linarith only [h1, h2, h3, h4, h5, hL9]
      have h1 := (abs_le.mp (hπ j hjs.1)).2
      have h2 := (abs_le.mp (hπ A₀ hjs.2.1)).1
      have hπp : ∀ i, 0 < π i := fun i => by
        obtain ⟨hν, _⟩ := v3SaddleNu_spec hB.A1 (v3q p) hs0 (by linarith only [hB.As, h.H0] : s < A₀)
        exact div_pos (tiltedWeight_pos hν _ i) (tiltedZ_pos _ hν _)
      have h3 : Real.log (π j) ≤ Real.log (π A₀) + 100 := by
        have hjA' : (j : ℝ) ≤ A₀ := by exact_mod_cast hjA.le
        have h4 : ((A₀ : ℝ) - s) ^ 2 - ((j : ℝ) - s) ^ 2 ≤ 8 * (3 * v3L n) := by
          have h5 : ((A₀ : ℝ) - s) ^ 2 - ((j : ℝ) - s) ^ 2 = ((A₀ : ℝ) - j) * (((A₀ : ℝ) - s) + ((j : ℝ) - s)) := by ring
          rw [h5]
          have h6 := hB.As
          have h7 := hB.Ah
          have h8 := hjs.2.2
          have h9 : 0 ≤ ((A₀ : ℝ) - s) + ((j : ℝ) - s) := by linarith only [h6, h8, h.H1, hL9]
          have h10 : ((A₀ : ℝ) - s) + ((j : ℝ) - s) ≤ 2 * (3 * v3L n) := by linarith only [h7, hjA']
          have := mul_le_mul (show (A₀ : ℝ) - j ≤ 4 by linarith only [h8]) h10 h9 (by norm_num)
          linarith only [this]
        have h5 : (v3q p + 1 / s) / 2 ≤ 3 / v3L n := by
          have h6 : v3q p ≤ 5 / v3L n := by rw [le_div_iff₀ hL]; exact h.q5
          have h7 : 1 / s ≤ 1 / v3L n := by
            apply one_div_le_one_div_of_le hL
            have h8 := g.sL
            have h9 := g.s2
            nlinarith only [h8, h9, hL9]
          have h10 : 3 / v3L n = (5 / v3L n + 1 / v3L n) / 2 := by ring
          rw [h10]; linarith only [h6, h7]
        have h6 : (v3q p + 1 / s) / 2 * (((A₀ : ℝ) - s) ^ 2 - ((j : ℝ) - s) ^ 2) ≤ 3 / v3L n * (8 * (3 * v3L n)) :=
          (mul_le_mul_of_nonneg_left h4 (by have := h.q0; positivity)).trans (mul_le_mul_of_nonneg_right h5 (by positivity))
        have h7 : 3 / v3L n * (8 * (3 * v3L n)) = 72 := by field_simp; norm_num
        rw [h7] at h6
        linarith only [h1, h2, h6]
      have h4 : π j ≤ π A₀ * Real.exp 100 := by
        rw [← Real.log_le_log_iff (hπp j) (mul_pos (hπp _) (Real.exp_pos _)), Real.log_mul (hπp _).ne' (Real.exp_pos _).ne', Real.log_exp]
        exact h3
      have h5 : (m j : ℝ) ≤ 2 * Real.exp 100 * (l * π A₀) := by
        have h6 := hb.cnt j hjA.le
        have h7 := mul_le_mul_of_nonneg_left h4 hl0.le
        have h8 : (m j : ℝ) ≤ 2 * (l * π j) := h6
        linarith only [h7, h8]
      have h6 : (m j : ℝ) ^ 2 ≤ 8 * Real.exp 200 * W A₀ := by
        have h7 := pow_le_pow_left₀ (Nat.cast_nonneg _) h5 2
        have h8 : (Real.exp 100) ^ 2 = Real.exp 200 := by rw [← Real.exp_natCast_mul]; norm_num
        have h9 : (l * π A₀) ^ 2 ≤ μ := hR.trans (mul_le_of_le_one_left hμ0.le (min_le_right _ _))
        have h10 : (l * π A₀) ^ 2 ≤ 2 * W A₀ := by linarith only [h9, hWtop]
        have h11 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ 4 * Real.exp 200 by positivity)
        linarith only [h7, h11, show (2 * Real.exp 100 * (l * π A₀)) ^ 2 = 4 * (Real.exp 100) ^ 2 * (l * π A₀) ^ 2 by ring, congrArg (4 * · * (l * π A₀) ^ 2) h8]
      have h7 : x ≤ x ^ d := le_self_pow₀ hx1 (by omega)
      have h8 : W A₀ * Real.sqrt v' ≤ W j := (mul_le_mul_of_nonneg_left (hxs.trans h7) hWA0.le).trans hW1
      have h9 := mul_le_mul_of_nonneg_right h6 hsv0.le
      have h10 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 8 * Real.exp 200 by positivity)
      have h11 : 0 ≤ v3L n * W j := by positivity
      linarith only [h9, h10, h11]
  have key := v3_S_large_le (v := v') (θ := θ) b m (by have := hB.v2; omega) hB.A1 hcut0 (by omega) hAv hb.hi
    (fun j _ => rfl) hstep hB.Av
  refine key.trans ?_
  have hsum : ∑ j ∈ Icc (v3Cut v l) (A₀ - 1), (m j : ℝ) ^ 2 / W j ≤ A₀ * ξ := by
    refine (sum_le_card_nsmul _ _ _ hRlow).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Nat.card_Icc]; exact_mod_cast (by omega)
  have hinv : (v' : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt v' := by rw [Real.rpow_neg hv'0.le, ← Real.sqrt_eq_rpow, one_div]
  have hmin1 : min (δ₀ / 8) 1 ≤ δ₀ / 8 := min_le_left _ _
  have hmin2 : min (δ₀ / 8) 1 ≤ (1 : ℝ) := min_le_right _ _
  have h2 : 2 * ((A₀ + 1 : ℕ) : ℝ) * (1 / Real.sqrt v' * ((m A₀ : ℝ) ^ 2 / W A₀) + ∑ j ∈ Icc (v3Cut v l) (A₀ - 1), (m j : ℝ) ^ 2 / W j) ≤ δ₀ / 2 := by
    have h3 : ((A₀ + 1 : ℕ) : ℝ) ≤ 6 * v3L n ^ 2 := by push_cast; linarith only [hB.A5, hpow1 2]
    have h4 : 1 / Real.sqrt v' * ((m A₀ : ℝ) ^ 2 / W A₀) + ∑ j ∈ Icc (v3Cut v l) (A₀ - 1), (m j : ℝ) ^ 2 / W j ≤
        (2 + 5 * v3L n ^ 2 * (8 * v3L n + 8 * Real.exp 200)) / Real.sqrt v' := by
      have h5 := mul_le_mul_of_nonneg_left (hRtop.trans (show 2 * min (δ₀ / 8) 1 ≤ 2 by linarith only [hmin2])) (show 0 ≤ 1 / Real.sqrt v' by positivity)
      have h6 := hsum.trans (mul_le_mul_of_nonneg_right hB.A5 (show 0 ≤ ξ by positivity))
      rw [add_div, mul_div_assoc]
      refine add_le_add (h5.trans_eq (by ring)) h6
    have h5 : 0 ≤ 1 / Real.sqrt v' * ((m A₀ : ℝ) ^ 2 / W A₀) + ∑ j ∈ Icc (v3Cut v l) (A₀ - 1), (m j : ℝ) ^ 2 / W j := by
      refine add_nonneg (mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (hWpos _ hAv).le)) (sum_nonneg fun j hj => ?_)
      exact div_nonneg (sq_nonneg _) (hWpos j (by have := (mem_Icc.mp hj).2; omega)).le
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) h4 h5 (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hsv0]
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ, ← hsqexp] at hP
    have h6 := mul_le_mul_of_nonneg_left hsv hδ.le
    have he1 : 1 ≤ Real.exp 200 := Real.one_le_exp (by norm_num)
    have h7 : 2 ≤ 2 * (Real.exp 200 * v3L n ^ 3) := by
      have := one_le_mul_of_one_le_of_one_le he1 (hpow1 3); linarith only [this]
    have h8 : v3L n ^ 3 ≤ Real.exp 200 * v3L n ^ 3 := le_mul_of_one_le_left (by positivity) he1
    have h9 : Real.exp 200 * v3L n ^ 2 ≤ Real.exp 200 * v3L n ^ 3 := mul_le_mul_of_nonneg_left (hpow 2 3 (by norm_num)) (Real.exp_pos _).le
    have h10 : 2 + 5 * v3L n ^ 2 * (8 * v3L n + 8 * Real.exp 200) ≤ 82 * (Real.exp 200 * v3L n ^ 3) := by
      linarith only [h7, h8, h9, show 5 * v3L n ^ 2 * (8 * v3L n + 8 * Real.exp 200) = 40 * v3L n ^ 3 + 40 * (Real.exp 200 * v3L n ^ 2) by ring]
    have h11 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ 2 * (6 * v3L n ^ 2) by positivity)
    have h12 : 0 ≤ Real.exp 200 * v3L n ^ 5 := by positivity
    linarith only [h11, hP, h6, h12, show 2 * (6 * v3L n ^ 2) * (82 * (Real.exp 200 * v3L n ^ 3)) = 984 * (Real.exp 200 * v3L n ^ 5) by ring]
  dsimp only
  rw [hinv]
  refine le_trans (add_le_add hRtop h2) ?_
  linarith only [hmin1, hδ]

end ChiGnpE2E
