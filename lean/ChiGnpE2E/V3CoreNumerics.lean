module

public import ChiGnpE2E.V3BandProfile
public import ChiGnpE2E.V3PairSum
import Mathlib.Tactic

/-!
# Numerical hypotheses of the pair estimates

Everything needed to apply `v3_two_profile_avg_le` and `v3_near_pairs` on a
core of `v'` vertices, uniformly over the removed sets.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- Admissible sizes for a core inside a band point. -/
structure V3CorePt (n : ℕ) (p : ℝ) (v l v' U M : ℕ) : Prop where
  l1 : 1 ≤ l
  vn : v ≤ n
  vv : v' ≤ v
  gap : (n : ℝ) - v' ≤ Real.sqrt n * v3L n ^ 3
  band : |(v : ℝ) / l - v3S0 n p| ≤ 1 / 2
  U1 : (n : ℝ) ^ 2 / 5 ≤ U
  U2 : (U : ℝ) ≤ (n : ℝ) ^ 2 / 2
  Uv : v'.choose 2 ≤ U
  UM : 2 * M ≤ U
  dens : |(M : ℝ) / U - p| ≤ v3L n / n

/-- Derived geometry of a core. -/
structure V3CoreGeo (η : ℝ) (n : ℕ) (p : ℝ) (v l v' U M : ℕ) : Prop where
  L : 1 / η ≤ v3L n
  nv : (n : ℝ) ≤ 2 * v'
  s1 : (v : ℝ) / l - η ≤ (v' : ℝ) / l
  s2 : (v' : ℝ) / l ≤ (v : ℝ) / l
  sL : v3L n ^ 2 ≤ 4 * ((v' : ℝ) / l)
  sU : (v : ℝ) / l ≤ 3 * v3L n ^ 2
  l2 : (n : ℝ) ≤ 6 * v3L n ^ 2 * l
  ln : (l : ℝ) ≤ n
  ll : 9 / 10 * v3L n ≤ Real.log l
  lu : Real.log l ≤ v3L n
  pU0 : 0 < (M : ℝ) / U
  pU1 : (M : ℝ) / U ≤ 5 / v3L n
  qq : |-Real.log (1 - (M : ℝ) / U) - v3q p| ≤ 4 * v3L n / n
  qs : |-Real.log (1 - (M : ℝ) / U) * ((v' : ℝ) / l) - 2 * Real.log l| ≤ η

theorem v3_core_geo {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    ∀ v l v' U M : ℕ, V3CorePt n p v l v' U M → V3CoreGeo η n p v l v' U M := by
  obtain ⟨Λ₁, _, hΛ₁⟩ := v3_poly_exp 6 (10000 / η) (show (0 : ℝ) < 1 / 20 by norm_num)
  refine ⟨max (100 / η) (max 1 Λ₁), (le_max_left _ _).trans (le_max_right _ _), fun n p h v l v' U M hc => ?_⟩
  have hLη : 100 / η ≤ v3L n := (le_max_left _ _).trans h.big
  have hP := hΛ₁ _ (((le_max_right _ _).trans (le_max_right _ _)).trans h.big)
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  rw [div_le_iff₀ hη] at hLη
  rw [div_mul_eq_mul_div, div_le_iff₀ hη] at hP
  set E := Real.exp (1 / 20 * v3L n)
  have hE0 : 0 < E := Real.exp_pos _
  have hL6 : ∀ k ≤ 6, 1 ≤ v3L n ^ k ∧ v3L n ^ k ≤ v3L n ^ 6 := fun k hk =>
    ⟨one_le_pow₀ (by linarith only [hL4]), pow_le_pow_right₀ (by linarith only [hL4]) hk⟩
  have hPE : 1000 * v3L n ^ 6 ≤ E := by
    have := mul_le_mul_of_nonneg_left hη1 hE0.le; linarith only [hP, this, hE0, (hL6 6 le_rfl).1]
  have hE1 : 1000 ≤ E := by linarith only [hPE, (hL6 6 le_rfl).1]
  have hsq : Real.sqrt n = E ^ 10 := by
    have h1 : Real.sqrt n = Real.exp (1 / 2 * v3L n) := by
      conv_lhs => rw [h.nexp, ← Real.exp_half]
      congr 1; ring
    rw [h1, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hnE : (n : ℝ) = E ^ 10 * E ^ 10 := by rw [← hsq, Real.mul_self_sqrt hn.le]
  have hl0 : 0 < (l : ℝ) := by have := hc.l1; positivity
  obtain ⟨hb1, hb2⟩ := abs_le.mp hc.band
  have hL2 : 10000 * v3L n ≤ v3L n ^ 2 := by nlinarith only [hL4]
  have hsU : (v : ℝ) / l ≤ 3 * v3L n ^ 2 - 1 := by linarith only [h.s2, hb2, hL2, hL4]
  have hE9 : E ^ 10 * 1000 ≤ E ^ 10 * E ^ 10 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact hE1.trans (le_self_pow₀ (by linarith only [hE1]) (by norm_num))
  -- gap in terms of n
  have hgapE : (n : ℝ) - v' ≤ E ^ 11 / 1000 := by
    refine hc.gap.trans ?_
    rw [hsq]
    have h1 : v3L n ^ 3 ≤ E / 1000 := by linarith only [hPE, (hL6 3 (by norm_num)).2]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  have hE11 : E ^ 11 ≤ n := by
    rw [hnE, show E ^ 10 * E ^ 10 = E ^ 11 * E ^ 9 by ring]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith only [hE1]))
  have hnv : (n : ℝ) ≤ 2 * v' := by linarith only [hgapE, hE11, hn]
  have hvv : (v' : ℝ) ≤ v := by exact_mod_cast hc.vv
  have hvn : (v : ℝ) ≤ n := by exact_mod_cast hc.vn
  have hv0 : 0 < (v' : ℝ) := by linarith only [hnv, hn]
  have hvl : (v : ℝ) = l * ((v : ℝ) / l) := by field_simp
  have hnl : (n : ℝ) ≤ 6 * v3L n ^ 2 * l := by
    have h2 := mul_le_mul_of_nonneg_left hsU hl0.le
    linarith only [hnv, hvv, h2, hvl, hl0]
  have hdiff : (v : ℝ) / l - (v' : ℝ) / l ≤ η / 100 := by
    rw [← sub_div, div_le_iff₀ hl0]
    have h1 : (v : ℝ) - v' ≤ E ^ 11 / 1000 := by linarith only [hgapE, hvn]
    have h2 : 600 * v3L n ^ 2 * (E ^ 11 / 1000) ≤ η * n := by
      have h3 : 600 * v3L n ^ 2 ≤ E * η := by linarith only [hP, (hL6 2 (by norm_num)).2, (hL6 2 (by norm_num)).1]
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ E ^ 11 / 1000 by positivity)
      have h5 : E ^ 12 ≤ n := by
        rw [hnE, show E ^ 10 * E ^ 10 = E ^ 12 * E ^ 8 by ring]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith only [hE1]))
      have h6 := mul_le_mul_of_nonneg_left h5 hη.le
      have h7 : 0 ≤ η * E ^ 12 := by positivity
      linarith only [h4, h6, h7, show E * η * (E ^ 11 / 1000) = η * E ^ 12 / 1000 by ring]
    have h3 : 600 * v3L n ^ 2 * ((v : ℝ) - v') ≤ 600 * v3L n ^ 2 * (η / 100 * l) := by
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 600 * v3L n ^ 2 by positivity)
      have h5 := mul_le_mul_of_nonneg_left hnl hη.le
      linarith only [h2, h4, h5]
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hs2 : (v' : ℝ) / l ≤ (v : ℝ) / l := div_le_div_of_nonneg_right hvv hl0.le
  have hsL : v3L n ^ 2 ≤ 4 * ((v' : ℝ) / l) := by linarith only [h.s1, hb1, hL2, hL4, hdiff, hη1]
  have hln : (l : ℝ) ≤ n := by
    have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (v : ℝ) / l by linarith only [hsL, hL2, hL4, hs2]) hl0.le
    linarith only [h2, hvl, hvn]
  have hlu : Real.log l ≤ v3L n := Real.log_le_log hl0 hln
  have hll : 9 / 10 * v3L n ≤ Real.log l := by
    rw [Real.le_log_iff_exp_le hl0]
    have h1 : Real.exp (9 / 10 * v3L n) = E ^ 18 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [h1]
    have h2 : 6 * v3L n ^ 2 ≤ E ^ 2 := by
      have h3 : E ≤ E ^ 2 := le_self_pow₀ (by linarith only [hE1]) (by norm_num)
      linarith only [h3, hPE, (hL6 2 (by norm_num)).2, (hL6 2 (by norm_num)).1]
    have h3 := hnl.trans (mul_le_mul_of_nonneg_right h2 hl0.le)
    rw [hnE, show E ^ 10 * E ^ 10 = E ^ 2 * E ^ 18 by ring] at h3
    exact le_of_mul_le_mul_left h3 (by positivity)
  -- density
  obtain ⟨hd1, hd2⟩ := abs_le.mp hc.dens
  have hLn : v3L n / n ≤ 1 / v3L n ^ 2 / 1000 := by
    rw [div_div, div_le_div_iff₀ hn (by positivity), one_mul]
    have h1 : E ≤ n := by
      rw [hnE]
      have h2 : E ≤ E ^ 10 := le_self_pow₀ (by linarith only [hE1]) (by norm_num)
      exact h2.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith only [hE1])))
    linarith only [h1, hPE, (hL6 3 (by norm_num)).2, show v3L n * (v3L n ^ 2 * 1000) = 1000 * v3L n ^ 3 by ring]
  have hp1 : 1 / v3L n ≤ p := by rw [div_le_iff₀ hL]; exact h.p1
  have hp4 : p ≤ 4 / v3L n := by rw [le_div_iff₀ hL]; exact h.p4
  have hLL : 1 / v3L n ^ 2 ≤ 1 / v3L n := one_div_le_one_div_of_le hL (by linarith only [hL2, hL4])
  have hL1 : 0 < 1 / v3L n := by positivity
  have hpU0 : 0 < (M : ℝ) / U := by linarith only [hd1, hLn, hp1, hLL, hL1]
  have hpU1 : (M : ℝ) / U ≤ 5 / v3L n := by
    have h1 : 5 / v3L n = 4 / v3L n + 1 / v3L n := by ring
    linarith only [hd2, hLn, hp4, hLL, hL1, h1]
  have hph := h.ph
  have hpU2 : (M : ℝ) / U ≤ 1 / 2 := by
    refine hpU1.trans ?_
    rw [div_le_div_iff₀ hL (by norm_num)]; linarith only [hL4]
  have hqq : |-Real.log (1 - (M : ℝ) / U) - v3q p| ≤ 4 * v3L n / n := by
    have hx : 0 < 1 - (M : ℝ) / U := by linarith only [hpU2]
    have hy : 0 < 1 - p := by linarith only [hph]
    have h1 : ∀ x y δ : ℝ, 1 / 2 ≤ x → 1 / 2 ≤ y → |x - y| ≤ δ → Real.log x - Real.log y ≤ 2 * δ := by
      intro x y δ hx hy hxy
      rw [← Real.log_div (by linarith only [hx]) (by linarith only [hy])]
      refine (Real.log_le_sub_one_of_pos (div_pos (by linarith only [hx]) (by linarith only [hy]))).trans ?_
      have hy0 : 0 < y := by linarith only [hy]
      rw [div_sub_one hy0.ne', div_le_iff₀ hy0]
      have h2 := (le_abs_self _).trans hxy
      have h3 := (abs_nonneg _).trans hxy
      have h4 := mul_le_mul_of_nonneg_left hy h3
      linarith only [h2, h4]
    have h2 : |(1 - (M : ℝ) / U) - (1 - p)| ≤ v3L n / n := by
      rw [show (1 - (M : ℝ) / U) - (1 - p) = -((M : ℝ) / U - p) by ring, abs_neg]; exact hc.dens
    have h3 := h1 _ _ _ (by linarith only [hpU2]) (by linarith only [hph]) h2
    have h4 := h1 _ _ _ (by linarith only [hph]) (by linarith only [hpU2]) (abs_sub_comm (1 - (M : ℝ) / U) (1 - p) ▸ h2)
    have h5 : 0 < v3L n / n := by positivity
    unfold v3q
    rw [abs_le, mul_div_assoc]
    constructor <;> linarith only [h3, h4, h5]
  refine { L := ?_, nv := hnv, s1 := by linarith only [hdiff, hη], s2 := hs2, sL := hsL, sU := by linarith only [hsU],
           l2 := hnl, ln := hln, ll := hll, lu := hlu, pU0 := hpU0, pU1 := hpU1, qq := hqq, qs := ?_ }
  · rw [div_le_iff₀ hη]; linarith only [hLη]
  · -- `q s₀ = 2 log (n / s₀)`
    have hs0 := h.s0
    have hs' : 0 < (v' : ℝ) / l := by positivity
    have hqs0 : v3q p * v3S0 n p = 2 * (Real.log n - Real.log (v3S0 n p)) := by
      have h1 := congrArg Real.log h.exp_qs
      rwa [Real.log_exp, Real.log_pow, Real.log_div hn.ne' hs0.ne', Nat.cast_ofNat] at h1
    have hlogl : Real.log l = Real.log v' - Real.log ((v' : ℝ) / l) := by
      rw [Real.log_div hv0.ne' hl0.ne']; ring
    have hc3 : ∀ x y : ℝ, 0 < y → y ≤ x → Real.log x - Real.log y ≤ (x - y) / y := by
      intro x y hy hxy
      rw [← Real.log_div (by linarith only [hy, hxy]) hy.ne', sub_div, div_self hy.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (by linarith only [hy, hxy]) hy)
    have e1 : 0 ≤ Real.log n - Real.log v' ∧ Real.log n - Real.log v' ≤ η / 100 := by
      refine ⟨sub_nonneg.mpr (Real.log_le_log hv0 (hvv.trans hvn)), (hc3 _ _ hv0 (hvv.trans hvn)).trans ?_⟩
      rw [div_le_iff₀ hv0]
      have h2 : 200 * E ^ 11 ≤ η * n := by
        have h3 : 1000 ≤ E * η := by linarith only [hP, (hL6 6 le_rfl).1]
        have h5 : E ^ 12 ≤ n := by
          rw [hnE, show E ^ 10 * E ^ 10 = E ^ 12 * E ^ 8 by ring]
          exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith only [hE1]))
        have h6 := mul_le_mul_of_nonneg_left h5 hη.le
        have h7 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ E ^ 11 by positivity)
        linarith only [h6, h7, show E * η * E ^ 11 = η * E ^ 12 by ring, show 0 ≤ E ^ 11 by positivity]
      have h3 := mul_le_mul_of_nonneg_left hnv hη.le
      linarith only [hgapE, h2, h3, show 0 ≤ E ^ 11 by positivity]
    have hss : |(v' : ℝ) / l - v3S0 n p| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [hb1, hb2, hdiff, hs2, hη1, hη]
    obtain ⟨hss1, hss2⟩ := abs_le.mp hss
    have e2 : |Real.log ((v' : ℝ) / l) - Real.log (v3S0 n p)| ≤ η / 100 := by
      have hbd : ∀ y : ℝ, v3L n ^ 2 ≤ 4 * y → 1 / y ≤ η / 100 := by
        intro y hy
        have hy0 : 0 < y := by linarith only [hy, hL2, hL4]
        rw [div_le_iff₀ hy0]
        have h2 : 400 ≤ η * v3L n ^ 2 := by
          have h3 := mul_le_mul_of_nonneg_left hL2 hη.le
          linarith only [h3, hLη]
        have h3 := mul_le_mul_of_nonneg_left hy hη.le
        linarith only [h2, h3]
      have hsL0 : v3L n ^ 2 ≤ 4 * v3S0 n p := by linarith only [h.s1, sq_nonneg (v3L n)]
      rcases le_total ((v' : ℝ) / l) (v3S0 n p) with hle | hle
      · have h1 := hc3 _ _ hs' hle
        have h2 : (v3S0 n p - (v' : ℝ) / l) / ((v' : ℝ) / l) ≤ 1 / ((v' : ℝ) / l) :=
          div_le_div_of_nonneg_right (by linarith only [hss1]) hs'.le
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hs' hle))]
        exact h1.trans (h2.trans (hbd _ hsL))
      · have h1 := hc3 _ _ hs0 hle
        have h2 : ((v' : ℝ) / l - v3S0 n p) / v3S0 n p ≤ 1 / v3S0 n p :=
          div_le_div_of_nonneg_right (by linarith only [hss2]) hs0.le
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hs0 hle))]
        exact h1.trans (h2.trans (hbd _ hsL0))
    obtain ⟨g1, g2⟩ := abs_le.mp e2
    have e3 : |v3q p * ((v' : ℝ) / l - v3S0 n p)| ≤ η / 10 := by
      rw [abs_mul, abs_of_pos h.q0]
      have h1 := mul_le_mul_of_nonneg_left hss h.q0.le
      have h2 : v3q p ≤ η / 10 := by
        have h3 := mul_le_mul_of_nonneg_left hLη h.q0.le
        have h4 := mul_le_mul_of_nonneg_right h.q5 hη.le
        linarith only [h3, h4, hη]
      linarith only [h1, h2]
    obtain ⟨g3, g4⟩ := abs_le.mp e3
    have e4 : |(-Real.log (1 - (M : ℝ) / U) - v3q p) * ((v' : ℝ) / l)| ≤ η / 100 := by
      rw [abs_mul, abs_of_pos hs']
      refine (mul_le_mul hqq (hs2.trans hsU) hs'.le (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hn]
      have h1 : E ≤ n := (le_self_pow₀ (by linarith only [hE1]) (by norm_num)).trans hE11
      have h2 := mul_le_mul_of_nonneg_left h1 hη.le
      have h3 := (hL6 3 (by norm_num)).2
      have h5 : 4 * v3L n * (3 * v3L n ^ 2 - 1) ≤ 12 * v3L n ^ 3 := by linarith only [hL, show v3L n * v3L n ^ 2 = v3L n ^ 3 by ring]
      linarith only [h2, h3, h5, hP, (hL6 6 le_rfl).1]
    obtain ⟨g5, g6⟩ := abs_le.mp e4
    rw [abs_le]
    constructor <;> linarith only [g1, g2, g3, g4, g5, g6, hqs0, hlogl, e1.1, e1.2, hη]

end ChiGnpE2E
