module

public import ChiGnpE2E.V3LargeCells
import Mathlib.Tactic

/-!
# Far pairs on every core

The bound of `v3_two_profile_avg_le` is `1 + o(1)` as soon as the expected
number of classes of the top size is small against the square root of the supply.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- The error exponent of the light part. -/
theorem v3_errI_le {ζ : ℝ} {n v' U M : ℕ} {L pr F₁ F₂ : ℝ} (hn : 1 ≤ n) (hL1 : 1 ≤ L)
    (hv : (n : ℝ) ≤ 2 * v') (hvn : v' ≤ n) (hgap : (n : ℝ) - v' ≤ Real.sqrt n * L ^ 3) (hU1 : (n : ℝ) ^ 2 / 5 ≤ U)
    (hU2 : (U : ℝ) ≤ (n : ℝ) ^ 2 / 2) (hUv : v'.choose 2 ≤ U) (hv2 : 20000 ≤ v') (hM : (M : ℝ) / U ≤ 1)
    (hpr0 : 0 ≤ pr) (hpr : pr ≤ 1) (hF10 : 0 ≤ F₁) (hF20 : 0 ≤ F₂) (hF1 : F₁ ≤ 3 * n * L ^ 2) (hF2 : F₂ ≤ 3 * n * L ^ 2)
    (hpoly : 10 ^ 9 * L ^ 20 ≤ ζ * Real.sqrt n) :
    pr * (F₁ * F₂) * (((U : ℝ) - (v'.choose 2 : ℝ)) / ((v'.choose 2 : ℝ) * U))
        + 4 * (F₁ * F₂ / (v'.choose 2 : ℝ)) * (pr * ((F₁ + F₂) / U))
        + (pr * ((F₁ + F₂) / (2 * U)) + 8 * ((M : ℝ) / U) * (F₁ ^ 3 + F₂ ^ 3) / (U : ℝ) ^ 2) ≤ ζ := by
  have hn0 : 0 < (n : ℝ) := by positivity
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  set c : ℝ := (v'.choose 2 : ℝ) with hc
  have hv'2 : (20000 : ℝ) ≤ v' := by exact_mod_cast hv2
  have hv'n : (v' : ℝ) ≤ n := by exact_mod_cast hvn
  have hc1 : (n : ℝ) ^ 2 / 9 ≤ c := by
    rw [hc, choose_two_cast]
    have h1 : (n : ℝ) ^ 2 ≤ (2 * v') ^ 2 := pow_le_pow_left₀ hn0.le hv 2
    nlinarith only [h1, hv'2]
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc1
  have hU0 : 0 < (U : ℝ) := lt_of_lt_of_le (by positivity) hU1
  set r := Real.sqrt n
  have hrr : r * r = n := Real.mul_self_sqrt hn0.le
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr hn1
  have hr0 : 0 < r := by linarith only [hr1]
  have hUc : (U : ℝ) - c ≤ 2 * n * r * L ^ 3 := by
    have h1 : (n : ℝ) ^ 2 / 2 - c ≤ n * (n - v') + n / 2 := by
      rw [hc, choose_two_cast]
      nlinarith only [sq_nonneg ((n : ℝ) - v'), hv'n]
    have h2 := mul_le_mul_of_nonneg_left hgap hn0.le
    have h3 : (n : ℝ) ≤ n * (r * L ^ 3) := le_mul_of_one_le_right hn0.le
      (one_le_mul_of_one_le_of_one_le hr1 (one_le_pow₀ hL1))
    linarith only [h1, h2, h3, hU2, show 2 * (n : ℝ) * r * L ^ 3 = 2 * (n * (r * L ^ 3)) by ring]
  have hUc0 : 0 ≤ (U : ℝ) - c := sub_nonneg.mpr (Nat.cast_le.mpr hUv)
  have hpow : ∀ i j : ℕ, i ≤ j → L ^ i ≤ L ^ j := fun i j hij => pow_le_pow_right₀ hL1 hij
  have hFF : F₁ * F₂ ≤ 9 * (n : ℝ) ^ 2 * L ^ 4 := (mul_le_mul hF1 hF2 hF20 (by positivity)).trans_eq (by ring)
  have hFF0 : 0 ≤ F₁ * F₂ := mul_nonneg hF10 hF20
  have t1 : pr * (F₁ * F₂) * (((U : ℝ) - c) / (c * U)) ≤ 900 * L ^ 7 / r := by
    have h1 : ((U : ℝ) - c) / (c * U) ≤ 90 * L ^ 3 * r / (n : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : (n : ℝ) ^ 2 / 9 * ((n : ℝ) ^ 2 / 5) ≤ c * U := mul_le_mul hc1 hU1 (by positivity) hc0.le
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 90 * L ^ 3 * r by positivity)
      have h4 := mul_le_mul_of_nonneg_right hUc (show 0 ≤ (n : ℝ) ^ 3 by positivity)
      linarith only [h3, h4, show 90 * L ^ 3 * r * ((n : ℝ) ^ 2 / 9 * ((n : ℝ) ^ 2 / 5)) = 2 * n * r * L ^ 3 * (n : ℝ) ^ 3 by ring]
    have h5 : pr * (F₁ * F₂) ≤ 1 * (9 * (n : ℝ) ^ 2 * L ^ 4) := mul_le_mul hpr hFF hFF0 (by norm_num)
    refine (mul_le_mul h5 h1 (div_nonneg hUc0 (by positivity)) (by positivity)).trans ?_
    have h7 : 1 * (9 * (n : ℝ) ^ 2 * L ^ 4) * (90 * L ^ 3 * r / (n : ℝ) ^ 3) = 810 * L ^ 7 * (r / n) := by field_simp; ring
    have h6 : r / n = 1 / r := by rw [← hrr]; field_simp
    rw [h7, h6, mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith only [show 0 ≤ L ^ 7 by positivity]) hr0.le
  have hFs : (F₁ + F₂) / U ≤ 30 * L ^ 2 / n := by
    rw [div_le_div_iff₀ hU0 hn0]
    have h1 := mul_le_mul_of_nonneg_left hU1 (show 0 ≤ 30 * L ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right (add_le_add hF1 hF2) hn0.le
    linarith only [h1, h2]
  have hFs0 : 0 ≤ (F₁ + F₂) / U := by positivity
  have hprF : pr * ((F₁ + F₂) / U) ≤ 30 * L ^ 2 / n := (mul_le_of_le_one_left hFs0 hpr).trans hFs
  have hrn : ∀ x : ℝ, 0 ≤ x → x / n ≤ x / r := fun x hx =>
    div_le_div_of_nonneg_left hx hr0 (by rw [← hrr]; exact le_mul_of_one_le_right hr0.le hr1)
  have t2 : 4 * (F₁ * F₂ / c) * (pr * ((F₁ + F₂) / U)) ≤ 9720 * L ^ 6 / r := by
    have h1 : F₁ * F₂ / c ≤ 81 * L ^ 4 := by
      rw [div_le_iff₀ hc0]
      have := mul_le_mul_of_nonneg_left hc1 (show 0 ≤ 81 * L ^ 4 by positivity)
      linarith only [this, hFF]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hprF (by positivity) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (hrn (9720 * L ^ 6) (by positivity))
    ring
  have t3 : pr * ((F₁ + F₂) / (2 * U)) ≤ 15 * L ^ 2 / r := by
    have h1 : pr * ((F₁ + F₂) / (2 * U)) = pr * ((F₁ + F₂) / U) / 2 := by field_simp
    rw [h1]
    refine le_trans ?_ (hrn (15 * L ^ 2) (by positivity))
    refine (div_le_div_of_nonneg_right hprF (by norm_num)).trans_eq (by ring)
  have t4 : 8 * ((M : ℝ) / U) * (F₁ ^ 3 + F₂ ^ 3) / (U : ℝ) ^ 2 ≤ 10800 * L ^ 6 / r := by
    have h1 : F₁ ^ 3 + F₂ ^ 3 ≤ 54 * (n : ℝ) ^ 3 * L ^ 6 := by
      have e1 := pow_le_pow_left₀ hF10 hF1 3
      have e2 := pow_le_pow_left₀ hF20 hF2 3
      linarith only [e1, e2, show (3 * (n : ℝ) * L ^ 2) ^ 3 = 27 * (n : ℝ) ^ 3 * L ^ 6 by ring]
    have h2 : 8 * ((M : ℝ) / U) ≤ 8 := by linarith only [hM]
    refine le_trans ?_ (hrn (10800 * L ^ 6) (by positivity))
    rw [div_le_div_iff₀ (by positivity) hn0]
    have h3 : 8 * ((M : ℝ) / U) * (F₁ ^ 3 + F₂ ^ 3) ≤ 8 * (54 * (n : ℝ) ^ 3 * L ^ 6) :=
      mul_le_mul h2 h1 (by positivity) (by norm_num)
    have h4 : ((n : ℝ) ^ 2 / 5) ^ 2 ≤ (U : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hU1 2
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 10800 * L ^ 6 by positivity)
    have h6 := mul_le_mul_of_nonneg_right h3 hn0.le
    linarith only [h5, h6, show 10800 * L ^ 6 * ((n : ℝ) ^ 2 / 5) ^ 2 = 8 * (54 * (n : ℝ) ^ 3 * L ^ 6) * n by ring]
  have hfin : 900 * L ^ 7 / r + 9720 * L ^ 6 / r + (15 * L ^ 2 / r + 10800 * L ^ 6 / r) ≤ ζ := by
    rw [← add_div, ← add_div, ← add_div, div_le_iff₀ hr0]
    linarith only [hpoly, hpow 7 20 (by norm_num), hpow 6 20 (by norm_num), hpow 2 20 (by norm_num), one_le_pow₀ hL1 (n := 20)]
  linarith only [t1, t2, t3, t4, hfin]

/-- Combining the error terms. -/
theorem v3_far_combine {ζ δ e m s x g : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1 / 100) (hδ : 60 * ζ ≤ δ)
    (he : e ≤ ζ) (hm0 : 0 ≤ m) (hm : m ≤ ζ) (hs0 : 0 ≤ s) (hs : s ≤ ζ) (hx : x ≤ ζ) (hg0 : 0 ≤ g) (hg : g ≤ ζ) :
    (1 + x) * Real.exp e + 6 * Real.exp e * ((Real.exp m - 1) + Real.exp m * ((Real.exp (2 * s) - 1) + g)) ≤ 1 + δ := by
  have h1 : Real.exp e ≤ 1 + 2 * ζ := by
    refine (Real.exp_le_exp.mpr he).trans ((exp_le_one_add_add_sq hζ0 (by linarith only [hζ1])).trans ?_)
    nlinarith only [hζ0, hζ1]
  have h2 : Real.exp m ≤ 1 + 2 * ζ := by
    refine (Real.exp_le_exp.mpr hm).trans ((exp_le_one_add_add_sq hζ0 (by linarith only [hζ1])).trans ?_)
    nlinarith only [hζ0, hζ1]
  have h3 : Real.exp (2 * s) ≤ 1 + 3 * ζ := by
    refine (Real.exp_le_exp.mpr (show 2 * s ≤ 2 * ζ by linarith only [hs])).trans
      ((exp_le_one_add_add_sq (by linarith only [hζ0]) (by linarith only [hζ1])).trans ?_)
    nlinarith only [hζ0, hζ1]
  have p1 := Real.one_le_exp hm0
  have p2 := Real.one_le_exp (show 0 ≤ 2 * s by linarith only [hs0])
  have q1 : Real.exp m * ((Real.exp (2 * s) - 1) + g) ≤ 6 / 5 * (4 * ζ) :=
    mul_le_mul (by linarith only [h2, hζ1]) (by linarith only [h3, hg]) (by linarith only [p2, hg0]) (by norm_num)
  have q2 : 0 ≤ (Real.exp m - 1) + Real.exp m * ((Real.exp (2 * s) - 1) + g) :=
    add_nonneg (by linarith only [p1]) (mul_nonneg (Real.exp_pos _).le (by linarith only [p2, hg0]))
  have q3 : 6 * Real.exp e * ((Real.exp m - 1) + Real.exp m * ((Real.exp (2 * s) - 1) + g)) ≤ 6 * (6 / 5) * (7 * ζ) :=
    mul_le_mul (by linarith only [h1, hζ1]) (by linarith only [q1, h2, hζ0]) q2 (by norm_num)
  have q4 : (1 + x) * Real.exp e ≤ (1 + ζ) * (1 + 2 * ζ) :=
    mul_le_mul (by linarith only [hx]) h1 (Real.exp_pos _).le (by linarith only [hζ0])
  nlinarith only [q3, q4, hδ, hζ0, hζ1]

/-- The hypothesis `hfar` of `v3_pair_sum`. -/
theorem v3_far_numerics {δ : ℝ} (hδ : 0 < δ) : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    ∀ A₀ : ℕ, A₀ = v3ACut n p ∨ A₀ = v3ACut n p - 1 → ∀ v l (b : Fin l → ℕ), V3Prof n p A₀ v l b →
    ∀ v' U M : ℕ, V3CorePt n p v l v' U M →
    (l * v3PiExtrap A₀ (v3q p) ((v : ℝ) / l) A₀) ^ 2 ≤ ρ₀ * v3Mu n p A₀ →
    ∀ σ₀ : Fin v' → Fin l, (∀ i, (colorClassFinset σ₀ i).card ≤ b i) →
    ∀ c : Fin l → ℕ, (∀ i, c i ≤ b i) → ∀ τ₀ ∈ mapsWithProfile (n := v') c,
    (∑ τ ∈ mapsWithProfile (n := v') c,
        if (v3LargeMass (v3Cut v l) σ₀ τ : ℝ) ≤ (1 - Real.exp (-100)) * (v' : ℝ)
        then v3PairRatio U M (monoEdges σ₀).card (monoEdges τ₀).card (overlapBadEdges σ₀ τ)
        else 0) / ((mapsWithProfile (n := v') c).card : ℝ) ≤ 1 + δ := by
  set ζ := min (δ / 60) (Real.exp (-100) / 10 ^ 5) with hζ
  have hζ0 : 0 < ζ := by positivity
  have he0 : Real.exp (-100) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hepos : 0 < Real.exp (-100) := Real.exp_pos _
  have hζe : ζ ≤ Real.exp (-100) / 10 ^ 5 := min_le_right _ _
  have hζ1 : ζ ≤ 1 / 10 ^ 5 := hζe.trans (div_le_div_of_nonneg_right he0 (by norm_num))
  have hζδ : 60 * ζ ≤ δ := by have : ζ ≤ δ / 60 := min_le_left _ _; linarith only [this]
  obtain ⟨Λ₁, h1, hsz⟩ := v3_core_sizes hζ0 (hζ1.trans (by norm_num))
  obtain ⟨Λ₂, _, hsz2⟩ := v3_core_sizes (show (0 : ℝ) < 1 / 1000 by norm_num) le_rfl
  obtain ⟨ρ₀, hρ, Λ₃, _, hlarge⟩ := v3_large_cells hζ0
  refine ⟨ρ₀, hρ, max Λ₁ (max Λ₂ (max Λ₃ (10 ^ 6 / ζ))), h1.trans (le_max_left _ _),
    fun n p h A₀ hA v l b hb v' U M hc hR σ₀ hσ c hcb τ₀ hτ₀ => ?_⟩
  have hB := hsz n p (h.mono (le_max_left _ _)) A₀ hA v l b hb v' U M hc
  have hB2 := hsz2 n p (h.mono ((le_max_left _ _).trans (le_max_right _ _))) A₀ hA v l b hb v' U M hc
  have hLg := hlarge n p (h.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
    A₀ hA v l b hb v' U M hc hB2 hR
  have hLζ : 10 ^ 6 / ζ ≤ v3L n := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h.big
  clear hsz hsz2 hlarge hR
  have hL := h.L0
  have hn := h.n0
  have g := hB.geo
  have hLζ' : 10 ^ 6 ≤ v3L n * ζ := (div_le_iff₀ hζ0).mp hLζ
  have hL9 : 10 ^ 11 ≤ v3L n := by
    have := mul_le_mul_of_nonneg_left hζ1 hL.le; linarith only [this, hLζ']
  have hpow : ∀ i j : ℕ, i ≤ j → v3L n ^ i ≤ v3L n ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hL9]) hij
  have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL9])
  have hl0 : 0 < (l : ℝ) := by have := hB.l2; positivity
  have hv'0 : 0 < (v' : ℝ) := by linarith only [g.nv, hn]
  have hA0 : (0 : ℝ) < A₀ := Nat.cast_pos.mpr hB.A1
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hpoly := hB.poly
  have hζs : 10 ^ 9 * v3L n ^ 20 ≤ Real.sqrt n := by
    have := mul_le_mul_of_nonneg_right hζ1 hsq0.le; linarith only [this, hpoly, hsq0]
  have hζn : 10 ^ 9 * v3L n ^ 20 * Real.sqrt n ≤ ζ * n := by
    have := mul_le_mul_of_nonneg_right hpoly hsq0.le
    rwa [mul_assoc ζ, hss] at this
  have hζn' : 10 ^ 9 * v3L n ^ 20 ≤ ζ * n := by
    refine le_trans (le_mul_of_one_le_right (by positivity) ?_) hζn
    linarith only [hζs, hpow1 20]
  have hv'l : (v' : ℝ) = l * ((v' : ℝ) / l) := by field_simp
  -- edge counts
  have hF₁N : (monoEdges σ₀).card ≤ ∑ i, (b i).choose 2 := by
    rw [card_monoEdges]; exact sum_le_sum fun i _ => Nat.choose_le_choose 2 (hσ i)
  have hτsz : ∀ i, (colorClassFinset τ₀ i).card = c i := (mem_filter.mp hτ₀).2
  have hF₂N : (monoEdges τ₀).card ≤ ∑ i, (b i).choose 2 := by
    rw [card_monoEdges]; exact sum_le_sum fun i _ => Nat.choose_le_choose 2 (by rw [hτsz i]; exact hcb i)
  have hFsum : 4 * ((monoEdges σ₀).card + (monoEdges τ₀).card) ≤ U := by have := hB.FU; omega
  have hF₁ : ((monoEdges σ₀).card : ℝ) ≤ 3 * n * v3L n ^ 2 := le_trans (by exact_mod_cast hF₁N) hB.F
  have hF₂ : ((monoEdges τ₀).card : ℝ) ≤ 3 * n * v3L n ^ 2 := le_trans (by exact_mod_cast hF₂N) hB.F
  have hF₁0 : (0 : ℝ) ≤ (monoEdges σ₀).card := Nat.cast_nonneg _
  have hF₂0 : (0 : ℝ) ≤ (monoEdges τ₀).card := Nat.cast_nonneg _
  have hU0 : (0 : ℝ) < U := lt_of_lt_of_le (by positivity) hc.U1
  have hps10 : (M : ℝ) / U / (1 - (M : ℝ) / U) ≤ 1 := by
    refine hB.ps.trans ?_; rw [div_le_one hL]; linarith only [hL9]
  have hMU : (M : ℝ) / U ≤ 1 := by
    refine g.pU1.trans ?_; rw [div_le_one hL]; linarith only [hL9]
  -- the tilt increment
  set Δθ := (M : ℝ) / U / (1 - (M : ℝ) / U) * ((((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / U) with hΔ
  have hFU : (((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / U ≤ 30 * v3L n ^ 2 / n := by
    rw [div_le_div_iff₀ hU0 hn]
    have h1 := mul_le_mul_of_nonneg_left hc.U1 (show 0 ≤ 30 * v3L n ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right (add_le_add hF₁ hF₂) hn.le
    linarith only [h1, h2]
  have hFU0 : 0 ≤ (((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / U := by positivity
  have hΔ0 : 0 ≤ Δθ := mul_nonneg hB.ps0.le hFU0
  have hΔ1 : Δθ ≤ 30 * v3L n ^ 2 / n := (mul_le_of_le_one_left hFU0 hps10).trans hFU
  have hΔsmall : Δθ * (5 * v3L n ^ 2) ≤ ζ := by
    refine (mul_le_mul_of_nonneg_right hΔ1 (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    linarith only [hζn', hpow 4 20 (by norm_num), hpow1 20, show 30 * v3L n ^ 2 * (5 * v3L n ^ 2) = 150 * v3L n ^ 4 by ring]
  have hΔq : Δθ ≤ 1 / 2 * -Real.log (1 - (M : ℝ) / U) := by
    have h1 : (((monoEdges σ₀).card : ℝ) + ((monoEdges τ₀).card : ℝ)) / U ≤ 1 / 4 := by
      rw [div_le_iff₀ hU0]
      have h2 : ((4 * ((monoEdges σ₀).card + (monoEdges τ₀).card) : ℕ) : ℝ) ≤ U := by exact_mod_cast hFsum
      push_cast at h2; linarith only [h2]
    have h2 := mul_le_mul hB.pq h1 hFU0 (by have := hB.q0; positivity)
    linarith only [h2]
  have hqU := hB.q0
  obtain ⟨hqs1, hqs2⟩ := abs_le.mp g.qs
  have hs'0 : 0 < (v' : ℝ) / l := by positivity
  have hs5 : (v' : ℝ) / l ≤ 5 * v3L n ^ 2 := (g.s2.trans g.sU).trans (by linarith only [sq_nonneg (v3L n)])
  have hcut1 : 86 / 100 * ((v : ℝ) / l) ≤ v3Cut v l := Nat.le_ceil _
  have hcut2 : (v3Cut v l : ℝ) < 86 / 100 * ((v : ℝ) / l) + 1 := Nat.ceil_lt_add_one (by linarith only [g.s2, hs'0])
  have hcut3 : 3 ≤ v3Cut v l := by
    have : (3 : ℝ) ≤ v3Cut v l := by linarith only [hcut1, hB.s4, g.s2]
    exact_mod_cast this
  have hAlo : (v' : ℝ) / l ≤ A₀ := by linarith only [hB.As, g.s2, h.H0]
  set gc := (v' : ℝ) / v3L n ^ 8 with hgc
  have hgc0 : 0 < gc := by positivity
  have hgcl : l / (4 * v3L n ^ 6) ≤ gc := by
    rw [hgc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left g.sL hl0.le
    have h2 : (l : ℝ) * v3L n ^ 2 ≤ 4 * v' := by linarith only [h1, hv'l]
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ v3L n ^ 6 by positivity)
    linarith only [h3, show (l : ℝ) * v3L n ^ 2 * v3L n ^ 6 = l * v3L n ^ 8 by ring]
  have hθs : (-Real.log (1 - (M : ℝ) / U) + Δθ) * ((v' : ℝ) / l) ≤ 2 * Real.log l + 2 * ζ := by
    have h1 := mul_le_mul_of_nonneg_left hs5 hΔ0
    linarith only [h1, hΔsmall, hqs2]
  have hv'n : v' ≤ n := hc.vv.trans hc.vn
  have key := v3_two_profile_avg_le (g_cut := gc) hB.v2 hB.l2 hB.A1 hcut3 (v3Cut_two hB) hc.Uv hc.UM c σ₀ τ₀
    (fun i => (hσ i).trans (hb.hi i)) hτ₀ (fun i => (hcb i).trans (hb.hi i)) hFsum hB.A8 (by linarith only [hB.l5]) hAlo
    (by linarith only [hB.Ab, hs'0]) (by linarith only [hcut1, g.s2, hs'0])
    (by
      have h1 := g.ll
      have h2 := mul_le_mul_of_nonneg_right hζ1 hL.le
      linarith only [hB.lA, h1, h2, hL])
    hqU (by linarith only [hΔq, hqU]) (by linarith only [hΔq, hB.qz, hζe, hepos]) (by linarith only [hqs1, hζ1])
    (hθs.trans (by linarith only [hζe, hepos])) hgc0
    (by
      rw [hgc]; apply div_le_div_of_nonneg_left hv'0.le (by norm_num)
      linarith only [hL9, hpow 1 8 (by norm_num), pow_one (v3L n)])
    (by
      -- the error of a small total size of large cells
      rw [div_le_iff₀ hv'0]
      have h1 : gc * v3L n ^ 8 = v' := by rw [hgc]; field_simp
      have h2 : (M : ℝ) / U / (1 - (M : ℝ) / U) + 4 * Δθ ≤ 2 := by
        have h3 : Δθ ≤ 1 / 4 := by linarith only [hΔq, hB.qz, hζ1]
        linarith only [hps10, h3]
      have h3 := pow_le_pow_left₀ hA0.le hB.A5 2
      have h4 : 8 * ((M : ℝ) / U / (1 - (M : ℝ) / U) + 4 * Δθ) * (A₀ : ℝ) ^ 2 ≤ 16 * (5 * v3L n ^ 2) ^ 2 :=
        mul_le_mul (by linarith only [h2]) h3 (sq_nonneg _) (by norm_num)
      have h5 : (2 * gc + 8 * ((M : ℝ) / U / (1 - (M : ℝ) / U) + 4 * Δθ) * (A₀ : ℝ) ^ 2) * A₀ ≤
          (2 * gc + 16 * (5 * v3L n ^ 2) ^ 2) * (5 * v3L n ^ 2) :=
        mul_le_mul (by linarith only [h4]) hB.A5 hA0.le (by positivity)
      refine h5.trans ?_
      have h6 : 1000 * v3L n ^ 2 ≤ v3L n ^ 8 := by
        have h7 := mul_le_mul_of_nonneg_left (show 1000 ≤ v3L n ^ 6 by linarith only [hL9, hpow 1 6 (by norm_num), pow_one (v3L n)]) (sq_nonneg (v3L n))
        linarith only [h7, show v3L n ^ 2 * v3L n ^ 6 = v3L n ^ 8 by ring]
      have h7 := mul_le_mul_of_nonneg_left h6 hgc0.le
      have h8 : 10 ^ 9 * v3L n ^ 6 ≤ v' := by
        have h9 : 10 ^ 9 * v3L n ^ 20 ≤ 1 / 10 ^ 5 * n := hζn'.trans (mul_le_mul_of_nonneg_right hζ1 hn.le)
        linarith only [h9, g.nv, hpow 6 20 (by norm_num), hpow1 20, hv'0]
      linarith only [h1, h7, h8, hv'0, show (2 * gc + 16 * (5 * v3L n ^ 2) ^ 2) * (5 * v3L n ^ 2) = 10 * (gc * v3L n ^ 2) + 2000 * v3L n ^ 6 by ring])
    (by
      -- the cost of a single cell
      have hm0 : (0 : ℝ) < v3Cut v l := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hm0]
      have h1 : 2 * ((A₀ : ℝ) - (v' : ℝ) / l) * Real.log A₀ ≤ 2 * (4 * v3L n) * (ζ * v3L n) := by
        refine mul_le_mul ?_ hB.lA (Real.log_nonneg (by exact_mod_cast hB.A1)) (by positivity)
        linarith only [hB.Ah, g.s1, hζ1, hL9]
      have h2 : Real.log (2 * Real.pi * A₀) ≤ 8 + ζ * v3L n := by
        rw [Real.log_mul (by positivity) hA0.ne']
        have h3 := Real.log_le_sub_one_of_pos (show 0 < 2 * Real.pi by positivity)
        linarith only [h3, Real.pi_lt_four, hB.lA]
      have h3 : Real.log ((l : ℝ) ^ 2 * ((A₀ : ℝ) + 1)) ≤ 3 * v3L n := by
        have h4 : (A₀ : ℝ) + 1 ≤ 2 * A₀ := by have : (1 : ℝ) ≤ A₀ := by exact_mod_cast hB.A1
                                              linarith only [this]
        have h5 := Real.log_le_log (by positivity) h4
        rw [Real.log_mul (by norm_num) hA0.ne'] at h5
        have h6 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        have h7 := mul_le_mul_of_nonneg_right hζ1 hL.le
        push_cast
        linarith only [h5, h6, hB.lA, g.lu, h7, hL9]
      have h4 : v3L n ^ 2 / 5 ≤ v3Cut v l := by linarith only [hcut1, g.s2, g.sL, sq_nonneg (v3L n)]
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ Real.exp (-100) / 8 by positivity)
      have h6 := mul_le_mul_of_nonneg_right hζe (sq_nonneg (v3L n))
      have h7 := mul_le_mul_of_nonneg_right hLζ' hL.le
      have h8 : v3L n * ζ * v3L n = ζ * v3L n ^ 2 := by ring
      have h9 := mul_le_mul_of_nonneg_right hζ1 hL.le
      linarith only [h1, h2, h3, h5, h6, h7, h8, h9, hL9, hepos, mul_nonneg hepos.le (sq_nonneg (v3L n)),
        show 2 * (4 * v3L n) * (ζ * v3L n) = 8 * (ζ * v3L n ^ 2) by ring])
    (by
      -- the upper tail of the class sizes
      set qA := -Real.log (1 - (M : ℝ) / U) * (A₀ : ℝ) with hqA
      have hqA0 : 0 < qA := mul_pos hqU hA0
      have hthr : Real.exp (-100) / 40 * v3H p + ζ ≤ Real.exp (-100) / 16 * (v3Cut v l : ℝ) / qA := by
        rw [le_div_iff₀ hqA0]
        have h1 : qA ≤ 101 / 100 * v3q p * (10001 / 10000 * ((v' : ℝ) / l)) :=
          mul_le_mul hB.q1 (by linarith only [hB.Ab]) hA0.le (by have := h.q0; positivity)
        have h2 : v3H p * qA ≤ 1011 / 1000 * ((v' : ℝ) / l) := by
          have h3 := mul_le_mul_of_nonneg_left h1 h.H0.le
          have h4 : v3H p * (101 / 100 * v3q p * (10001 / 10000 * ((v' : ℝ) / l))) =
            101 / 100 * (10001 / 10000 * ((v' : ℝ) / l)) * (v3q p * v3H p) := by ring
          rw [h4, h.qH] at h3
          linarith only [h3, hs'0]
        have h3 : ζ * qA ≤ Real.exp (-100) / 1000 * ((v' : ℝ) / l) := by
          have h4 : qA ≤ 2 * ((v' : ℝ) / l) := by
            have h5 : v3q p ≤ 1 := h.q_small.trans (by norm_num)
            have h6 := mul_le_mul_of_nonneg_right h5 hs'0.le
            linarith only [h1, h6, hs'0, show 101 / 100 * v3q p * (10001 / 10000 * ((v' : ℝ) / l)) = 1010101 / 1000000 * (v3q p * ((v' : ℝ) / l)) by ring]
          have h7 := mul_le_mul hζe h4 hqA0.le (by positivity)
          have h8 : 0 ≤ Real.exp (-100) * ((v' : ℝ) / l) := by positivity
          linarith only [h7, h8]
        have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Real.exp (-100) / 40 by positivity)
        have h5 := mul_le_mul_of_nonneg_left (show 86 / 100 * ((v' : ℝ) / l) ≤ v3Cut v l by linarith only [hcut1, g.s2]) (show 0 ≤ Real.exp (-100) / 16 by positivity)
        have h8 : 0 ≤ Real.exp (-100) * ((v' : ℝ) / l) := by positivity
        linarith only [h3, h4, h5, h8]
      have h1 : ∑ i, max (((colorClassFinset σ₀ i).card : ℝ) - (v' : ℝ) / l - Real.exp (-100) / 16 * (v3Cut v l : ℝ) / qA) 0 ≤ l / v3L n ^ 8 := by
        refine le_trans (sum_le_sum fun i _ => ?_) hb.tail
        refine max_le_max ?_ le_rfl
        have h2 : ((colorClassFinset σ₀ i).card : ℝ) ≤ b i := by exact_mod_cast hσ i
        linarith only [h2, hthr, g.s1]
      have h2 : qA ≤ 3 * v3L n := by
        have h3 := mul_le_mul_of_nonneg_left hB.Ah hqU.le
        have h4 := mul_le_mul_of_nonneg_left g.s1 hqU.le
        have h5 : -Real.log (1 - (M : ℝ) / U) * v3L n ≤ 6 := by
          have h6 := mul_le_mul_of_nonneg_right hB.q1 hL.le
          linarith only [h6, h.q5]
        have h6 : -Real.log (1 - (M : ℝ) / U) * ζ ≤ 1 := by
          have := mul_le_mul hB.qz hζ1 hζ0.le hζ0.le; linarith only [this, hζ1]
        linarith only [h3, h4, h5, h6, hqs2, g.lu, hζ1, hL9]
      refine (mul_le_mul h2 h1 (sum_nonneg fun i _ => le_max_right _ _) (by positivity)).trans ?_
      have h3 := mul_le_mul_of_nonneg_left hgcl (show 0 ≤ Real.exp (-100) / 16 by positivity)
      refine le_trans ?_ h3
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : 10 ^ 11 ≤ v3L n * Real.exp (-100) := by
        have h5 := mul_le_mul_of_nonneg_left hζe hL.le
        linarith only [h5, hLζ']
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (l : ℝ) * v3L n ^ 7 by positivity)
      have h6 : 0 ≤ (l : ℝ) * v3L n ^ 7 := by positivity
      linarith only [h5, h6, show Real.exp (-100) / 16 * l * v3L n ^ 8 = l * v3L n ^ 7 * (v3L n * Real.exp (-100)) / 16 by ring])
    (by
      refine g.lu.trans ?_
      have h1 : 10 ^ 8 * v3L n ^ 12 ≤ ζ * v' := by
        have h2 := mul_le_mul_of_nonneg_left g.nv hζ0.le
        linarith only [h2, hζn', hpow 12 20 (by norm_num), hpow1 20]
      have h2 : 10 ^ 8 * v3L n ^ 4 ≤ ζ * gc := by
        rw [hgc, ← mul_div_assoc, le_div_iff₀ (by positivity)]
        linarith only [h1, show 10 ^ 8 * v3L n ^ 4 * v3L n ^ 8 = 10 ^ 8 * v3L n ^ 12 by ring]
      have h3 := mul_le_mul_of_nonneg_right hζe hgc0.le
      linarith only [h2, h3, hpow 1 4 (by norm_num), pow_one (v3L n), hL9, mul_pos hepos hgc0])
  refine le_trans key ?_
  -- the four error terms
  have hdiv0 : 0 ≤ (v' : ℝ) := hv'0.le
  have hsv : Real.sqrt n / 2 ≤ Real.sqrt v' := by
    rw [div_le_iff₀ (by norm_num), ← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith only [g.nv, hv'0])
  have hsv0 : 0 < Real.sqrt v' := Real.sqrt_pos.mpr hv'0
  have hbu : ∀ i, ((colorClassFinset σ₀ i).card : ℝ) ≤ b i := fun i => by exact_mod_cast hσ i
  have hbw : ∀ j, ((colorClassFinset τ₀ j).card : ℝ) ≤ b j := fun j => by rw [hτsz j]; exact_mod_cast hcb j
  have hmed := v3_S_med_le (v := v') (m₂ := v3Cut v l) (θ := -Real.log (1 - (M : ℝ) / U) + Δθ) b hB.l2 (by have := hB.v2; omega) hB.A1 hcut3 hb.hi
    hAlo hB.Ab hB.Al (by rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hcut2, g.s1, hζ1, hB.s4]) hB.l5
    (by linarith only [hqU, hΔ0]) (by linarith only [hΔq, hB.qz, hζ1]) (by linarith only [hθs, hζ1])
  have hlg := hLg (-Real.log (1 - (M : ℝ) / U) + Δθ) (by linarith only [hΔ0])
    (by
      have : 30 * v3L n ^ 2 / n ≤ 300 * v3L n ^ 2 / n := div_le_div_of_nonneg_right (by linarith only [sq_nonneg (v3L n)]) hn.le
      linarith only [hΔ1, this])
  have hx1 : 1 / (A₀ : ℝ) + 800 * (A₀ : ℝ) ^ 3 / Real.sqrt v' + 4 * Real.exp (-((A₀ : ℝ) ^ 2)) ≤ ζ := by
    have hAL : v3L n ≤ A₀ := by
      have h1 := g.sL
      have h2 := mul_le_mul_of_nonneg_left hL9 hL.le
      linarith only [hAlo, h1, h2, hL, show v3L n * v3L n = v3L n ^ 2 by ring]
    have h1 : 1 / (A₀ : ℝ) ≤ ζ / 10 := by
      rw [div_le_iff₀ hA0]
      have h2 := mul_le_mul_of_nonneg_left hAL hζ0.le
      linarith only [h2, hLζ']
    have h2 : 800 * (A₀ : ℝ) ^ 3 / Real.sqrt v' ≤ ζ / 10 := by
      rw [div_le_iff₀ hsv0]
      have h3 := pow_le_pow_left₀ hA0.le hB.A5 3
      have h4 := mul_le_mul_of_nonneg_left hsv hζ0.le
      linarith only [h3, h4, hpoly, hpow 6 20 (by norm_num), hpow1 20, show (5 * v3L n ^ 2) ^ 3 = 125 * v3L n ^ 6 by ring]
    have h3 : Real.exp (-((A₀ : ℝ) ^ 2)) ≤ 1 / (A₀ : ℝ) := by
      rw [Real.exp_neg, one_div]
      apply inv_anti₀ hA0
      have h4 := Real.add_one_le_exp ((A₀ : ℝ) ^ 2)
      have h5 : (A₀ : ℝ) ≤ (A₀ : ℝ) ^ 2 := le_self_pow₀ (by exact_mod_cast hB.A1) (by norm_num)
      linarith only [h4, h5]
    linarith only [h1, h2, h3, hζ0]
  have herr := v3_errI_le (ζ := ζ) (n := n) (v' := v') (U := U) (M := M) (L := v3L n)
    (pr := (M : ℝ) / U / (1 - (M : ℝ) / U)) (F₁ := (monoEdges σ₀).card) (F₂ := (monoEdges τ₀).card)
    (by have := h.n2; omega) (by linarith only [hL9]) g.nv hv'n hc.gap hc.U1 hc.U2 hc.Uv hB.v2 hMU hB.ps0.le hps10
    hF₁0 hF₂0 hF₁ hF₂ hpoly
  have hgexp : Real.exp (-(Real.exp (-100) / 4) * gc) ≤ ζ := by
    have h1 : 10 ^ 8 * v3L n ^ 12 ≤ ζ * v' := by
      have h2 := mul_le_mul_of_nonneg_left g.nv hζ0.le
      linarith only [h2, hζn', hpow 12 20 (by norm_num), hpow1 20]
    have h2 : 10 ^ 8 * v3L n ^ 4 ≤ ζ * gc := by
      rw [hgc, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith only [h1, show 10 ^ 8 * v3L n ^ 4 * v3L n ^ 8 = 10 ^ 8 * v3L n ^ 12 by ring]
    have h3 := mul_le_mul_of_nonneg_right hζe hgc0.le
    have h4 : v3L n ≤ Real.exp (-100) / 4 * gc := by
      linarith only [h2, h3, hpow 1 4 (by norm_num), pow_one (v3L n), hL9, mul_pos hepos hgc0]
    have h5 := Real.add_one_le_exp (Real.exp (-100) / 4 * gc)
    rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h7 : v3L n ≤ Real.exp (Real.exp (-100) / 4 * gc) := by linarith only [h4, h5]
    have h6 := mul_le_mul_of_nonneg_left h7 hζ0.le
    linarith only [h6, hLζ']
  have hcomb := v3_far_combine (ζ := ζ) (δ := δ) hζ0.le (hζ1.trans (by norm_num)) hζδ herr
    (m := ∑ i : Fin l, ∑ j : Fin l, ∑ m ∈ Finset.Icc 3 (v3Cut v l - 1),
        (Real.exp 103 * ((colorClassFinset σ₀ i).card : ℝ) * ((colorClassFinset τ₀ j).card : ℝ) / (v' : ℝ)) ^ m
          * Real.exp ((-Real.log (1 - (M : ℝ) / U) + Δθ) * (m.choose 2 : ℝ)) / (m.factorial : ℝ))
    (s := ∑ h ∈ Finset.Icc (v3Cut v l) A₀,
        ((∑ i : Fin l, ((colorClassFinset σ₀ i).card.choose h : ℝ))
          * (∑ j : Fin l, ((colorClassFinset τ₀ j).card.choose h : ℝ)))
          / ((v'.choose h : ℝ) * Real.exp (-(-Real.log (1 - (M : ℝ) / U) + Δθ) * (h.choose 2 : ℝ))))
    (sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun m _ => by positivity)
    (by
      refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun m _ => ?_) (hmed.trans ?_)
      · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ m) (Real.exp_pos _).le) (Nat.cast_nonneg _)
        refine div_le_div_of_nonneg_right ?_ hv'0.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hbu i) (Real.exp_pos _).le) (hbw j) (Nat.cast_nonneg _) (by positivity)
      · rw [Real.rpow_neg hl0.le, ← Real.sqrt_eq_rpow, inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hl0)]
        have h1 : 10 ^ 8 * v3L n ^ 9 ≤ ζ * Real.sqrt l * v3L n := by
          have h2 : Real.sqrt n ≤ Real.sqrt l * (3 * v3L n) := by
            rw [← Real.sqrt_sq (show 0 ≤ 3 * v3L n by positivity), ← Real.sqrt_mul hl0.le]
            exact Real.sqrt_le_sqrt (by
              have h3 := g.l2
              have h4 : 0 ≤ (l : ℝ) * v3L n ^ 2 := by positivity
              linarith only [h3, h4])
          have h3 := mul_le_mul_of_nonneg_left h2 hζ0.le
          linarith only [h3, hpoly, hpow 9 20 (by norm_num), hpow1 20, show 0 ≤ ζ * Real.sqrt l * v3L n by positivity]
        have h2 : v3L n * 1 ≤ v3L n * (ζ * Real.sqrt l) := by linarith only [h1, hpow 1 9 (by norm_num), pow_one (v3L n), hL]
        exact le_of_mul_le_mul_left h2 hL)
    (sum_nonneg fun h _ => by positivity)
    (by
      refine le_trans (sum_le_sum fun h _ => ?_) hlg
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul (sum_le_sum fun i _ => by exact_mod_cast Nat.choose_le_choose h (hσ i))
        (sum_le_sum fun j _ => by rw [hτsz j]; exact_mod_cast Nat.choose_le_choose h (hcb j)) (by positivity) (by positivity))
    hx1 (Real.exp_pos _).le hgexp
  refine le_trans (le_of_eq ?_) hcomb
  rw [show (1 : ℝ) + 1 / (A₀ : ℝ) + 800 * (A₀ : ℝ) ^ 3 / Real.sqrt v' + 4 * Real.exp (-((A₀ : ℝ) ^ 2)) =
    1 + (1 / (A₀ : ℝ) + 800 * (A₀ : ℝ) ^ 3 / Real.sqrt v' + 4 * Real.exp (-((A₀ : ℝ) ^ 2))) by ring]

end ChiGnpE2E
