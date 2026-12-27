module

public import ChiGnpE2E.V3SaddleWindow
import Mathlib.Tactic

/-!
# The discrete removal estimate and the zero of the tilted potential

The logarithm of the extrapolated top weight is Lipschitz in the mean class
size, with an absolute constant. This gives the removal estimate used by
`v3_disjoint_linearization` throughout the band.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- The tilt with a prescribed mean is unique. -/
theorem v3SaddleNu_unique {A₀ : ℕ} (hA : 1 ≤ A₀) {q ν s : ℝ} (hν : 0 < ν) (hs0 : 0 < s) (hsA : s < A₀)
    (h : finMean A₀ (tiltedPMF A₀ ν q) = s) : v3SaddleNu A₀ q s = ν := by
  obtain ⟨h1, h2⟩ := v3SaddleNu_spec hA q hs0 hsA
  exact (strictMonoOn_finMean_tiltedPMF hA q).injOn h1 hν (h2.trans h.symm)

/-- Lipschitz bound for `log π_j` between two means, from a variance bound on the interval. -/
theorem v3_log_pi_lipschitz {A₀ : ℕ} (hA : 1 ≤ A₀) {q x y V K : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < A₀)
    (hV : 0 < V) (hvar : ∀ z, x ≤ z → z ≤ y → V ≤ finVariance A₀ (tiltedPMF A₀ (v3SaddleNu A₀ q z) q)) {j : ℕ}
    (hK : ∀ z, x ≤ z → z ≤ y → |(j : ℝ) - z| ≤ K) :
    |Real.log (v3PiExtrap A₀ q y j) - Real.log (v3PiExtrap A₀ q x j)| ≤ K / V * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hy0 : 0 < y := hx.trans hlt
  obtain ⟨hνx, hmx⟩ := v3SaddleNu_spec hA q hx (hlt.trans hy)
  obtain ⟨hνy, hmy⟩ := v3SaddleNu_spec hA q hy0 hy
  set νx := v3SaddleNu A₀ q x
  set νy := v3SaddleNu A₀ q y
  have hmono := strictMonoOn_finMean_tiltedPMF hA q
  have hνlt : νx < νy := by
    by_contra hn
    have := hmono.monotoneOn hνy hνx (not_lt.mp hn)
    rw [hmx, hmy] at this
    exact absurd hlt (not_lt.mpr this)
  set t := Real.log νx
  set u := Real.log νy
  have htu : t < u := Real.log_lt_log hνx hνlt
  have het : Real.exp t = νx := Real.exp_log hνx
  have heu : Real.exp u = νy := Real.exp_log hνy
  let g : ℝ → ℝ := fun r => finMean A₀ (tiltedPMF A₀ (Real.exp r) q)
  have hg : ∀ r, HasDerivAt g (finVariance A₀ (tiltedPMF A₀ (Real.exp r) q)) r := hasDerivAt_finMean_tiltedPMF_exp A₀ q
  have hgt : g t = x := by change finMean A₀ (tiltedPMF A₀ (Real.exp t) q) = x; rw [het, hmx]
  have hgu : g u = y := by change finMean A₀ (tiltedPMF A₀ (Real.exp u) q) = y; rw [heu, hmy]
  have hbetween : ∀ r ∈ Set.Ioo t u, x ≤ g r ∧ g r ≤ y ∧ v3SaddleNu A₀ q (g r) = Real.exp r := by
    intro r hr
    have h1 : x ≤ g r := by
      rw [← hgt]; exact hmono.monotoneOn (Real.exp_pos _) (Real.exp_pos _) (Real.exp_le_exp.mpr hr.1.le)
    have h2 : g r ≤ y := by
      rw [← hgu]; exact hmono.monotoneOn (Real.exp_pos _) (Real.exp_pos _) (Real.exp_le_exp.mpr hr.2.le)
    exact ⟨h1, h2, v3SaddleNu_unique hA (Real.exp_pos _) (hx.trans_le h1) (h2.trans_lt hy) rfl⟩
  have hdt : V * (u - t) ≤ y - x := by
    obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope g _ htu
      (fun r _ => (hg r).continuousAt.continuousWithinAt) (fun r _ => hg r)
    obtain ⟨h1, h2, h3⟩ := hbetween r hr
    have h4 := hvar _ h1 h2
    rw [h3, hslope, hgt, hgu, le_div_iff₀ (sub_pos.mpr htu)] at h4
    exact h4
  let φ : ℝ → ℝ := fun r => (j : ℝ) * r - Real.log (tiltedZ A₀ (Real.exp r) q)
  have hφ : ∀ r, HasDerivAt φ ((j : ℝ) - g r) r := by
    intro r
    have h1 := ((hasDerivAt_id r).const_mul (j : ℝ)).fun_sub (hasDerivAt_log_tiltedZ_exp A₀ q r)
    rw [mul_one] at h1
    exact h1
  have hlogπ : ∀ ν : ℝ, 0 < ν → Real.log (tiltedWeight ν q j / tiltedZ A₀ ν q) =
      φ (Real.log ν) - Real.log (j.factorial : ℝ) - q * (j.choose 2 : ℝ) := by
    intro ν hν
    rw [Real.log_div (tiltedWeight_pos hν _ j).ne' (tiltedZ_pos A₀ hν q).ne', log_tiltedWeight hν]
    change _ = (j : ℝ) * Real.log ν - Real.log (tiltedZ A₀ (Real.exp (Real.log ν)) q) - _ - _
    rw [Real.exp_log hν]; ring
  have hdiff : Real.log (v3PiExtrap A₀ q y j) - Real.log (v3PiExtrap A₀ q x j) = φ u - φ t := by
    unfold v3PiExtrap
    rw [hlogπ _ hνy, hlogπ _ hνx]; ring
  rw [hdiff]
  obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope φ _ htu
    (fun r _ => (hφ r).continuousAt.continuousWithinAt) (fun r _ => hφ r)
  obtain ⟨h1, h2, _⟩ := hbetween r hr
  have h3 := hK _ h1 h2
  have h4 : φ u - φ t = ((j : ℝ) - g r) * (u - t) := by rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr htu).ne']
  rw [h4, abs_mul, abs_of_pos (sub_pos.mpr htu)]
  have hK0 : 0 ≤ K := (abs_nonneg _).trans h3
  refine (mul_le_mul_of_nonneg_right h3 (sub_pos.mpr htu).le).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hV]
  have h5 := mul_le_mul_of_nonneg_left hdt hK0
  linarith only [h5]

/-- Lipschitz bound with absolute constant for the top weight. -/
theorem v3_log_top_lipschitz : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    ∀ A₀ : ℕ, A₀ = v3ACut n p ∨ A₀ = v3ACut n p - 1 → ∀ x y : ℝ, |x - v3S0 n p| ≤ 2 → |y - v3S0 n p| ≤ 2 →
    |Real.log (v3PiExtrap A₀ (v3q p) y (v3ACut n p)) - Real.log (v3PiExtrap A₀ (v3q p) x (v3ACut n p))| ≤ 40 * |y - x| := by
  obtain ⟨Λ, h1, hwin⟩ := v3_window_pi (show (0 : ℝ) < 1 by norm_num) le_rfl
  refine ⟨Λ, h1, fun n p h A₀ hA => ?_⟩
  have key : ∀ x y : ℝ, |x - v3S0 n p| ≤ 2 → |y - v3S0 n p| ≤ 2 → x ≤ y →
      |Real.log (v3PiExtrap A₀ (v3q p) y (v3ACut n p)) - Real.log (v3PiExtrap A₀ (v3q p) x (v3ACut n p))| ≤ 40 * |y - x| := by
    intro x y hx hy hxy
    obtain ⟨hx1, hx2⟩ := abs_le.mp hx
    obtain ⟨hy1, hy2⟩ := abs_le.mp hy
    have hL4 := h.L4
    have hH1 := h.H1
    have hz : ∀ z, x ≤ z → z ≤ y → |z - v3S0 n p| ≤ 2 := fun z h1 h2 => by
      rw [abs_le]; constructor <;> linarith only [h1, h2, hx1, hy2]
    have g := hwin n p h A₀ hA
    have hyA := (g y hy)
    refine (v3_log_pi_lipschitz hyA.2.2.1 (V := v3H p / 2) (K := 2 * v3H p + 14) (g x hx).1 hxy (by linarith only [hyA.2.1, h.H0])
      (by have := h.H0; positivity) (fun z h1 h2 => (g z (hz z h1 h2)).2.2.2.1) (fun z h1 h2 => ?_)).trans ?_
    · obtain ⟨hz1, hz2⟩ := abs_le.mp (hz z h1 h2)
      rw [abs_le]; constructor <;> linarith only [hz1, hz2, h.a1, h.a2, h.H0]
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hxy)
      rw [div_le_iff₀ (by have := h.H0; positivity)]
      linarith only [hH1, hL4]
  intro x y hx hy
  rcases le_total x y with hxy | hxy
  · exact key x y hx hy hxy
  · rw [abs_sub_comm, abs_sub_comm y x]; exact key y x hy hx hxy

/-- The discrete removal estimate, uniformly over the band and over `r ≤ √n`. -/
theorem v3_removal : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p → ∀ k : ℕ, |(n : ℝ) / k - v3S0 n p| ≤ 3 / 2 →
    0 < v3TildeRhoInt n p k ∧
    (∀ r : ℕ, (r : ℝ) ≤ Real.sqrt n →
      |v3Residual n p k (r + 1) - v3Residual n p k r - Real.log (v3TildeRhoInt n p k)| ≤
        2 * (2000 * v3L n ^ 4 / n) * (r + 1 : ℝ)) ∧
    (|(n : ℝ) / (k + 1 : ℕ) - v3S0 n p| ≤ 2 →
      |Real.log (v3TildeRhoInt n p (k + 1)) - Real.log (v3TildeRhoInt n p k)| ≤ 1000 * v3L n ^ 4 / n) := by
  obtain ⟨Λ₀, h0, hlip⟩ := v3_log_top_lipschitz
  obtain ⟨Λ₂, _, hwin⟩ := v3_window_pi (show (0 : ℝ) < 1 by norm_num) le_rfl
  obtain ⟨Λ₁, _, hΛ₁⟩ := v3_poly_exp 6 (10 ^ 6) (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨max Λ₀ (max Λ₁ Λ₂), h0.trans (le_max_left _ _), fun n p h k hk => ?_⟩
  have hP := hΛ₁ _ (((le_max_left _ _).trans (le_max_right _ _)).trans h.big)
  have hlip := hlip n p (h.mono (le_max_left _ _)) (v3ACut n p - 1) (Or.inr rfl)
  have hwin := hwin n p (h.mono ((le_max_right _ _).trans (le_max_right _ _))) (v3ACut n p - 1) (Or.inr rfl)
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have ha100 := h.a100
  have hmu := h.mu0
  have hph := h.ph
  have ha5 := h.a3
  have ha0 := h.a0
  have ha1 := h.a1
  have ha2 := h.a2
  have hH2 := h.H2
  have hH0 := h.H0
  have hs2 := h.s2
  have hs1 := h.s1
  set a := v3ACut n p with ha
  set s := (n : ℝ) / k with hs
  obtain ⟨hk1, hk2⟩ := abs_le.mp hk
  have hsq : Real.sqrt n = Real.exp (1 / 2 * v3L n) := by
    conv_lhs => rw [h.nexp, ← Real.exp_half]
    congr 1; ring
  rw [← hsq] at hP
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hpow : ∀ i j : ℕ, i ≤ j → v3L n ^ i ≤ v3L n ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hL4]) hij
  have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL4])
  have hL2 : 10000 * v3L n ≤ v3L n ^ 2 := by nlinarith only [hL4]
  have hs0 : 0 < s := by linarith only [hs1, hk1, hL2, hL4]
  have hk0 : 0 < (k : ℝ) := by
    rcases Nat.eq_zero_or_pos k with h1 | h1
    · rw [hs, h1] at hs0; simp at hs0
    · exact_mod_cast h1
  have hkn : (k : ℝ) * s = n := by rw [hs]; field_simp
  have hsU : s ≤ 3 * v3L n ^ 2 := by linarith only [hs2, hk2, hL2, hL4]
  have hk3 : (n : ℝ) ≤ 3 * v3L n ^ 2 * k := by
    have := mul_le_mul_of_nonneg_left hsU hk0.le; linarith only [this, hkn]
  have hkinv : 1 / (k : ℝ) ≤ 3 * v3L n ^ 2 / n := by
    rw [div_le_div_iff₀ hk0 hn]; linarith only [hk3]
  have hnbig : 10 ^ 12 * v3L n ^ 6 ≤ n := by
    have h1 := mul_le_mul hP hP (by positivity) hsq0.le
    rw [hss] at h1
    have h2 := mul_le_mul_of_nonneg_left (hpow1 6) (show 0 ≤ 10 ^ 12 * v3L n ^ 6 by positivity)
    linarith only [h1, h2]
  have hkbig : 100 * Real.sqrt n ≤ k := by
    have h1 : 3 * v3L n ^ 2 * (100 * Real.sqrt n) ≤ 3 * v3L n ^ 2 * k := by
      have h2 := mul_le_mul_of_nonneg_right (show 300 * v3L n ^ 2 ≤ Real.sqrt n by linarith only [hP, hpow 2 6 (by norm_num), hpow1 6]) hsq0.le
      rw [hss] at h2
      linarith only [h2, hk3]
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hsqrt1 : 1 ≤ Real.sqrt n := by linarith only [hP, hpow1 6]
  obtain ⟨_, _, hA1, _, _, _⟩ := hwin s (hk.trans (by norm_num))
  have hπpos : ∀ x : ℝ, |x - v3S0 n p| ≤ 2 → 0 < v3PiExtrap (a - 1) (v3q p) x a := by
    intro x hx
    obtain ⟨h1, h2, h3, _⟩ := hwin x hx
    obtain ⟨hν, _⟩ := v3SaddleNu_spec h3 (v3q p) h1 (by linarith only [h2, hH0])
    exact div_pos (tiltedWeight_pos hν _ _) (tiltedZ_pos _ hν _)
  have hs2' : |s - v3S0 n p| ≤ 2 := hk.trans (by norm_num)
  have hπs := hπpos s hs2'
  have hρ : 0 < v3TildeRhoInt n p k := div_pos (mul_pos hk0 hπs) hmu
  have hlogρ : ∀ k' : ℕ, 0 < (k' : ℝ) → |(n : ℝ) / k' - v3S0 n p| ≤ 2 → Real.log (v3TildeRhoInt n p k') =
      Real.log k' + Real.log (v3PiExtrap (a - 1) (v3q p) ((n : ℝ) / k') a) - Real.log (v3Mu n p a) := by
    intro k' hk' hk2
    unfold v3TildeRhoInt
    rw [Real.log_div (mul_pos hk' (hπpos _ hk2)).ne' hmu.ne', Real.log_mul hk'.ne' (hπpos _ hk2).ne']
  refine ⟨hρ, fun r hr => ?_, fun hk1' => ?_⟩
  · -- removal
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hrk : r + 2 ≤ k := by
      have : (r : ℝ) + 2 ≤ k := by linarith only [hr, hkbig, hsqrt1]
      exact_mod_cast this
    have haL4 : (a : ℝ) ^ 2 ≤ 25 * v3L n ^ 4 := (pow_le_pow_left₀ ha0.le ha5 2).trans_eq (by ring)
    have har : (a : ℝ) * (r + 1) ≤ n / 100 := by
      have h1 := mul_le_mul ha5 (show (r : ℝ) + 1 ≤ 2 * Real.sqrt n by linarith only [hr, hsqrt1]) (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right (show 1000 * v3L n ^ 2 ≤ Real.sqrt n by linarith only [hP, hpow 2 6 (by norm_num), hpow1 6]) hsq0.le
      rw [hss] at h2
      linarith only [h1, h2]
    have har1 : a * (r + 1) ≤ n := by
      have h1 : ((a * (r + 1) : ℕ) : ℝ) ≤ n := by push_cast; linarith only [har, hn]
      exact_mod_cast h1
    have har1' : a * r + a ≤ n := by rw [← Nat.mul_succ]; exact har1
    set v := n - a * r with hv
    set l := k - r with hl
    have hvr : (v : ℝ) = n - a * r := by rw [hv, Nat.cast_sub (by omega)]; push_cast; ring
    have hlr : (l : ℝ) = k - r := by rw [hl, Nat.cast_sub (by omega)]
    have hl0 : (k : ℝ) / 2 ≤ l := by linarith only [hlr, hr, hkbig]
    have hlpos : 0 < (l : ℝ) := by linarith only [hl0, hk0]
    have hav : a < v := by
      have h1 : (a : ℝ) < v := by linarith only [hvr, har, hn, ha0]
      exact_mod_cast h1
    have hv' : n - a * (r + 1) = v - a := by rw [hv, Nat.mul_succ]; omega
    have hl' : k - (r + 1) = l - 1 := by omega
    -- mean class sizes after removal
    have hmean : ∀ t : ℕ, t ≤ r + 1 → |((n : ℝ) - a * t) / ((k : ℝ) - t) - s| ≤ 24 * v3L n ^ 3 * (r + 1) / n := by
      intro t ht
      have ht' : (t : ℝ) ≤ r + 1 := by exact_mod_cast ht
      have hkt : (k : ℝ) / 2 ≤ (k : ℝ) - t := by linarith only [ht', hr, hkbig, hsqrt1]
      have hkt0 : 0 < (k : ℝ) - t := by linarith only [hkt, hk0]
      have h1 : ((n : ℝ) - a * t) / ((k : ℝ) - t) - s = t * (s - a) / ((k : ℝ) - t) := by
        rw [div_sub' hkt0.ne']; congr 1; rw [← hkn]; ring
      rw [h1, abs_div, abs_of_pos hkt0, abs_mul, abs_of_nonneg (Nat.cast_nonneg t)]
      have h2 : |s - a| ≤ 4 * v3L n := by
        rw [abs_le]; constructor <;> linarith only [ha1, ha2, hk1, hk2, hH2, hL4, hH0]
      have h3 : (t : ℝ) * |s - a| ≤ (r + 1) * (4 * v3L n) := mul_le_mul ht' h2 (abs_nonneg _) (by positivity)
      rw [div_le_div_iff₀ hkt0 hn]
      have h4 := mul_le_mul_of_nonneg_right h3 hn.le
      have h5 := mul_le_mul_of_nonneg_left hk3 (show 0 ≤ ((r : ℝ) + 1) * (4 * v3L n) by positivity)
      have h6 := mul_le_mul_of_nonneg_left hkt (show 0 ≤ 24 * v3L n ^ 3 * ((r : ℝ) + 1) by positivity)
      linarith only [h4, h5, h6]
    have hEr : 24 * v3L n ^ 3 * ((r : ℝ) + 1) / n ≤ 1 / 4 := by
      rw [div_le_iff₀ hn]
      have h1 := mul_le_mul_of_nonneg_left (show (r : ℝ) + 1 ≤ 2 * Real.sqrt n by linarith only [hr, hsqrt1]) (show 0 ≤ 24 * v3L n ^ 3 by positivity)
      have h2 := mul_le_mul_of_nonneg_right (show 1000 * v3L n ^ 3 ≤ Real.sqrt n by linarith only [hP, hpow 3 6 (by norm_num), hpow1 6]) hsq0.le
      rw [hss] at h2
      linarith only [h1, h2, show 0 ≤ v3L n ^ 3 * Real.sqrt n by positivity]
    have hm1 := hmean r (by omega)
    have hm2 := hmean (r + 1) le_rfl
    have hsv : (v : ℝ) / l = ((n : ℝ) - a * r) / ((k : ℝ) - r) := by rw [hvr, hlr]
    have hsv' : ((v - a : ℕ) : ℝ) / ((l - 1 : ℕ) : ℝ) = ((n : ℝ) - a * (r + 1 : ℕ)) / ((k : ℝ) - (r + 1 : ℕ)) := by
      have e1 : ((v - a : ℕ) : ℝ) = (v : ℝ) - a := Nat.cast_sub hav.le
      have e2 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [e1, e2, hvr, hlr]; push_cast; congr 1 <;> ring
    rw [← hsv] at hm1
    rw [← hsv'] at hm2
    have hin : ∀ x : ℝ, |x - s| ≤ 24 * v3L n ^ 3 * ((r : ℝ) + 1) / n → |x - v3S0 n p| ≤ 2 := by
      intro x hx
      have h1 := abs_le.mp (hx.trans hEr)
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hk1, hk2]
    have hb1 := hwin _ (hin _ hm1)
    have hb2 := hwin _ (hin _ hm2)
    obtain ⟨hlow, hhigh⟩ := v3SInt_remove_a_bounds (A₀ := a - 1) (v := v) (l := l) (a := a) (p := p) h.pl1 hA1 hav (by omega)
      (by linarith only [hb1.2.1, hH0]) (by linarith only [hb2.2.1, hH0])
    have hmuv : |Real.log (v3Mu v p a) - Real.log (v3Mu n p a)| ≤ 100 * v3L n ^ 4 * (r + 1) / n := by
      have hc1 : (0 : ℝ) < v.choose a := Nat.cast_pos.mpr (Nat.choose_pos hav.le)
      have hc2 : (0 : ℝ) < n.choose a := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hw : (0 : ℝ) < (1 - p) ^ a.choose 2 := pow_pos (by linarith only [hph]) _
      unfold v3Mu
      rw [Real.log_mul hc1.ne' hw.ne', Real.log_mul hc2.ne' hw.ne', add_sub_add_right_eq_sub]
      have h1 : (v.choose a : ℝ) ≤ n.choose a := by exact_mod_cast Nat.choose_le_choose a (Nat.sub_le _ _)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hc1 h1)), ← Real.log_div hc2.ne' hc1.ne']
      have h2 : (n.choose a : ℝ) * (1 - a * (a * (r + 1)) / n) ≤ v.choose a := by
        have h3 := pow_sub_div_factorial_le_choose (n := v) (a := a) hav.le
        rw [Nat.cast_sub hav.le] at h3
        have h4 := choose_le_pow_div_factorial n a
        have hf : (0 : ℝ) < a.factorial := Nat.cast_pos.mpr (Nat.factorial_pos a)
        refine le_trans ?_ h3
        have h5 : (v : ℝ) - a = n * (1 + -(a * (r + 1) / n)) := by rw [hvr]; field_simp; ring
        have h6 : (a : ℝ) * (r + 1) / n ≤ 1 := by rw [div_le_one hn]; linarith only [har, hn]
        rw [h5, show ((n : ℝ) * (1 + -(a * (r + 1) / n))) ^ a / a.factorial =
          (n : ℝ) ^ a / a.factorial * (1 + -(a * (r + 1) / n)) ^ a by rw [mul_pow]; ring]
        refine mul_le_mul h4 (le_trans (le_of_eq (by ring)) (one_add_mul_le_pow (by linarith only [h6]) a)) ?_ (by positivity)
        rw [sub_nonneg, div_le_one hn]
        have h7 := mul_le_mul_of_nonneg_right haL4 (show 0 ≤ (r : ℝ) + 1 by positivity)
        have h8 := mul_le_mul_of_nonneg_left (show (r : ℝ) + 1 ≤ 2 * Real.sqrt n by linarith only [hr, hsqrt1]) (show 0 ≤ 25 * v3L n ^ 4 by positivity)
        have h9 := mul_le_mul_of_nonneg_right (show 1000 * v3L n ^ 4 ≤ Real.sqrt n by linarith only [hP, hpow 4 6 (by norm_num), hpow1 6]) hsq0.le
        rw [hss] at h9
        linarith only [h7, h8, h9, show 0 ≤ v3L n ^ 4 * Real.sqrt n by positivity]
      set y := (a : ℝ) * (a * (r + 1)) / n with hy
      have hy1 : y ≤ 25 * v3L n ^ 4 * (r + 1) / n := by
        rw [hy]; refine div_le_div_of_nonneg_right ?_ hn.le
        have h7 := mul_le_mul_of_nonneg_right haL4 (show 0 ≤ (r : ℝ) + 1 by positivity)
        linarith only [h7]
      have hy2 : y ≤ 1 / 2 := by
        refine hy1.trans ?_
        rw [div_le_iff₀ hn]
        have h8 := mul_le_mul_of_nonneg_left (show (r : ℝ) + 1 ≤ 2 * Real.sqrt n by linarith only [hr, hsqrt1]) (show 0 ≤ 25 * v3L n ^ 4 by positivity)
        have h9 := mul_le_mul_of_nonneg_right (show 1000 * v3L n ^ 4 ≤ Real.sqrt n by linarith only [hP, hpow 4 6 (by norm_num), hpow1 6]) hsq0.le
        rw [hss] at h9
        linarith only [h8, h9, show 0 ≤ v3L n ^ 4 * Real.sqrt n by positivity]
      refine (Real.log_le_sub_one_of_pos (div_pos hc2 hc1)).trans ?_
      have h10 : (n.choose a : ℝ) / v.choose a ≤ 1 + 2 * y := by
        rw [div_le_iff₀ hc1]
        have h11 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 + 2 * y by positivity)
        have h12 : 1 ≤ (1 - y) * (1 + 2 * y) := by nlinarith only [hy2, show 0 ≤ y by positivity]
        have h13 := mul_le_mul_of_nonneg_left h12 hc2.le
        linarith only [h11, h13]
      have h14 : 100 * v3L n ^ 4 * ((r : ℝ) + 1) / n = 4 * (25 * v3L n ^ 4 * (r + 1) / n) := by ring
      rw [h14]; linarith only [h10, hy1, show 0 ≤ y by positivity]
    have hlk : |Real.log l - Real.log k| ≤ 6 * v3L n ^ 2 * (r + 1) / n := by
      have h1 : (l : ℝ) ≤ k := by linarith only [hlr, hr0]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hlpos h1)), ← Real.log_div hk0.ne' hlpos.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hk0 hlpos)).trans ?_
      rw [div_sub_one hlpos.ne', div_le_div_iff₀ hlpos hn]
      have h2 := mul_le_mul_of_nonneg_left hk3 hr0
      have h3 := mul_le_mul_of_nonneg_left hl0 (show 0 ≤ 6 * v3L n ^ 2 * ((r : ℝ) + 1) by positivity)
      have h4 : 0 ≤ v3L n ^ 2 * (k : ℝ) := by positivity
      rw [hlr]; rw [hlr] at h3
      linarith only [h2, h3, h4]
    have hmuvpos : 0 < v3Mu v p a := mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hav.le)) (pow_pos (by linarith only [hph]) _)
    have hbd : ∀ x : ℝ, |x - s| ≤ 24 * v3L n ^ 3 * ((r : ℝ) + 1) / n →
        |Real.log ((l : ℝ) * v3PiExtrap (a - 1) (v3q p) x a / v3Mu v p a) - Real.log (v3TildeRhoInt n p k)| ≤ 2 * (2000 * v3L n ^ 4 / n) * (r + 1) := by
      intro x hx
      have hxp := hπpos x (hin x hx)
      rw [hlogρ k hk0 hs2', Real.log_div (mul_pos hlpos hxp).ne' hmuvpos.ne', Real.log_mul hlpos.ne' hxp.ne']
      have h1 := (hlip s x hs2' (hin x hx)).trans (mul_le_mul_of_nonneg_left hx (by norm_num))
      have h2 : 40 * (24 * v3L n ^ 3 * ((r : ℝ) + 1) / n) + 100 * v3L n ^ 4 * (r + 1) / n + 6 * v3L n ^ 2 * (r + 1) / n ≤
          2 * (2000 * v3L n ^ 4 / n) * (r + 1) := by
        rw [← mul_div_assoc, ← add_div, ← add_div, ← mul_div_assoc, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hn.le
        have h3 := mul_le_mul_of_nonneg_right (hpow 3 4 (by norm_num)) (show 0 ≤ (r : ℝ) + 1 by positivity)
        have h4 := mul_le_mul_of_nonneg_right (hpow 2 4 (by norm_num)) (show 0 ≤ (r : ℝ) + 1 by positivity)
        linarith only [h3, h4, show 0 ≤ v3L n ^ 4 * ((r : ℝ) + 1) by positivity]
      obtain ⟨a1, a2⟩ := abs_le.mp h1
      obtain ⟨b1, b2⟩ := abs_le.mp hmuv
      obtain ⟨c1, c2⟩ := abs_le.mp hlk
      rw [← hs]
      rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, c1, c2, h2]
    have h1 := abs_le.mp (hbd _ hm1)
    have h2 := abs_le.mp (hbd _ hm2)
    have hres : v3Residual n p k (r + 1) - v3Residual n p k r = v3SInt (a - 1) (v3q p) (v - a) (l - 1) - v3SInt (a - 1) (v3q p) v l := by
      change v3SInt (a - 1) (v3q p) (n - a * (r + 1)) (k - (r + 1)) - v3SInt (a - 1) (v3q p) (n - a * r) (k - r) = _
      rw [hv', hl']
    rw [hres, abs_le]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hlow, hhigh]
  · -- one more colour
    have hk1p : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [hlogρ (k + 1) hk1p hk1', hlogρ k hk0 hs2']
    have h1 := hlip s ((n : ℝ) / ((k + 1 : ℕ) : ℝ)) hs2' hk1'
    have h2 : |(n : ℝ) / ((k + 1 : ℕ) : ℝ) - s| ≤ 9 * v3L n ^ 4 / n := by
      have h3 : (n : ℝ) / ((k + 1 : ℕ) : ℝ) - s = -(s / ((k + 1 : ℕ) : ℝ)) := by
        rw [← hkn]; push_cast; field_simp; ring
      rw [h3, abs_neg, abs_of_pos (by positivity)]
      have h4 : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / k := one_div_le_one_div_of_le hk0 (by push_cast; linarith only)
      have h5 := mul_le_mul hsU (h4.trans hkinv) (by positivity) (by positivity)
      refine le_trans (le_of_eq (by ring)) (h5.trans_eq (by ring))
    have h3 : |Real.log ((k + 1 : ℕ) : ℝ) - Real.log k| ≤ 3 * v3L n ^ 2 / n := by
      have h4 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith only
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hk0 h4)), ← Real.log_div hk1p.ne' hk0.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hk1p hk0)).trans (le_trans (le_of_eq ?_) hkinv)
      push_cast; field_simp; ring
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    have h5 : 40 * (9 * v3L n ^ 4 / n) + 3 * v3L n ^ 2 / n ≤ 1000 * v3L n ^ 4 / n := by
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hpow 2 4 (by norm_num), hpow1 4]) hn.le
    obtain ⟨a1, a2⟩ := abs_le.mp h4
    obtain ⟨c1, c2⟩ := abs_le.mp h3
    rw [← hs, abs_le]; constructor <;> linarith only [a1, a2, c1, c2, h5]

end ChiGnpE2E
