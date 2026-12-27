module

public import ChiGnpE2E.V3WindowTestsDischarge
import Mathlib.Tactic

/-!
# The random root of the family potential

`v3Root p G` is the zero in the band of the piecewise linear potential of the
observed family. The chromatic number lies in `[Y - ε, Y + 1 + ε]` with high
probability for every fixed `ε > 0`, and `Y` agrees with the linear
prediction up to a vanishing multiple of `σ`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- Zero of the family potential in the band. -/
noncomputable def v3FamRoot (n : ℕ) (p : ℝ) (F : Finset (Finset (Fin n))) : ℝ :=
  if h : v3BandLo n p ≤ v3BandHi n p ∧ v3FamPot n p F (v3BandLo n p) ≤ 0 ∧ 0 ≤ v3FamPot n p F (v3BandHi n p) ∧
      ∀ k, v3BandLo n p ≤ k → k < v3BandHi n p → 0 < v3FamPot n p F (k + 1) - v3FamPot n p F k then
    (exists_unique_v3Pwl_zero (v3FamPot n p F) h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else (v3BandLo n p : ℝ)

/-- The random root `Y`, a function of the family of independent sets of the cutoff size. -/
noncomputable def v3Root {n : ℕ} (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  v3FamRoot n p (v3Family G (v3ACut n p))

theorem v3FamRoot_spec {n : ℕ} {p e : ℝ} (hD : 0 < v3D n p) (he1 : e ≤ 1 / 4) (hf : V3PotFacts e n p)
    {F : Finset (Finset (Fin n))} (hF : (F.card : ℝ) ≤ Real.sqrt n / v3L n ^ 3) :
    (v3BandLo n p : ℝ) ≤ v3FamRoot n p F ∧ v3FamRoot n p F ≤ v3BandHi n p ∧ v3Pwl (v3FamPot n p F) (v3FamRoot n p F) = 0 := by
  have hlt := hf.lt
  have hcond : v3BandLo n p ≤ v3BandHi n p ∧ v3FamPot n p F (v3BandLo n p) ≤ 0 ∧ 0 ≤ v3FamPot n p F (v3BandHi n p) ∧
      ∀ k, v3BandLo n p ≤ k → k < v3BandHi n p → 0 < v3FamPot n p F (k + 1) - v3FamPot n p F k :=
    ⟨by omega, (hf.famEnds F hF).1, (hf.famEnds F hF).2, fun k h1 h2 =>
      lt_of_lt_of_le (mul_pos (by linarith only [he1]) hD) (hf.famStep F hF k h1 h2.le).1⟩
  unfold v3FamRoot
  rw [dite_eq_left hcond]
  exact (exists_unique_v3Pwl_zero (v3FamPot n p F) hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose_spec.1

/-- Relative form of the linearization, uniform in the band. -/
theorem v3_lin_relative {e : ℝ} (he : 0 < e) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    v3Mu n p (v3ACut n p) ≤ Real.sqrt n / v3L n ^ 4 →
    ∀ F : Finset (Finset (Fin n)), (F.card : ℝ) ≤ Real.sqrt n / v3L n ^ 3 → (F.card : ℝ) ≤ v3L n * v3Mu n p (v3ACut n p) →
    ∀ k : ℕ, |(n : ℝ) / k - v3S0 n p| ≤ 5 / 4 →
    |v3FamPot n p F k - v3TiltedPot n p k - ((F.card : ℝ) - v3Mu n p (v3ACut n p)) * Real.log (1 + v3TildeRhoInt n p k)| ≤
      e * (Real.sqrt (v3Mu n p (v3ACut n p)) * Real.log (1 + v3TildeRhoInt n p k)) := by
  obtain ⟨Λ₀, h0, hrem⟩ := v3_removal
  obtain ⟨Λ₁, _, hΛ₁⟩ := v3_poly_exp 6 (10 ^ 5 * (1 / e + 1)) (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨max Λ₀ Λ₁, h0.trans (le_max_left _ _), fun n p h hμ F hF hFμ k hk => ?_⟩
  obtain ⟨hx, hstep, _⟩ := hrem n p (h.mono (le_max_left _ _)) k (hk.trans (by norm_num))
  have hP := hΛ₁ _ ((le_max_right _ _).trans h.big)
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have hmu := h.mu0
  set μ := v3Mu n p (v3ACut n p)
  set x := v3TildeRhoInt n p k
  set I := F.card
  set E := Real.exp (1 / 8 * v3L n)
  have hE0 : 0 < E := Real.exp_pos _
  have hEn : (n : ℝ) = E ^ 8 := by rw [h.nexp, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hsqE : Real.sqrt n = E ^ 4 := by rw [hEn, show E ^ 8 = (E ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hpow : ∀ i j : ℕ, i ≤ j → v3L n ^ i ≤ v3L n ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hL4]) hij
  have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL4])
  have h1e : 0 < 1 / e := by positivity
  have hEe : 10 ^ 5 * v3L n ^ 6 ≤ e * E := by
    have h1 := mul_le_mul_of_nonneg_left hP he.le
    have h2 : e * (10 ^ 5 * (1 / e + 1) * v3L n ^ 6) = 10 ^ 5 * v3L n ^ 6 + e * (10 ^ 5 * v3L n ^ 6) := by field_simp
    have h3 : 0 ≤ e * (10 ^ 5 * v3L n ^ 6) := by positivity
    linarith only [h1, h2, h3]
  have hE5 : 10 ^ 5 * v3L n ^ 6 ≤ E := by
    have h3 : 0 ≤ 1 / e * (10 ^ 5 * v3L n ^ 6) := by positivity
    linarith only [hP, h3]
  have hE1 : 1 ≤ E := by linarith only [hE5, hpow1 6]
  set s := Real.sqrt μ
  have hs0 : 0 < s := Real.sqrt_pos.mpr hmu
  have hss : s * s = μ := Real.mul_self_sqrt hmu.le
  have hsE : s ≤ E ^ 2 := by
    rw [Real.sqrt_le_left (by positivity), show (E ^ 2) ^ 2 = E ^ 4 by ring, ← hsqE]
    exact hμ.trans (div_le_self (Real.sqrt_nonneg _) (hpow1 4))
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  have hIsq : (I : ℝ) ≤ Real.sqrt n := hF.trans (div_le_self (Real.sqrt_nonneg _) (hpow1 3))
  set C := 2000 * v3L n ^ 4 / n with hC
  have hC0 : 0 ≤ C := by positivity
  -- both terms are small against `√μ`
  have hbig : 2 * C * (2 * I + (I : ℝ) ^ 2) ≤ e * s := by
    have h1 : 2 * (I : ℝ) + (I : ℝ) ^ 2 ≤ 3 * v3L n ^ 2 * (E ^ 6 * s) := by
      have h2 : (I : ℝ) ≤ v3L n * (E ^ 2 * s) := by
        refine hFμ.trans (mul_le_mul_of_nonneg_left ?_ hL.le)
        rw [← hss]; exact mul_le_mul_of_nonneg_right hsE hs0.le
      have h3 : (I : ℝ) ^ 2 ≤ v3L n ^ 2 * (E ^ 6 * s) := by
        have h4 := pow_le_pow_left₀ hI0 hFμ 2
        refine h4.trans ?_
        have h5 : (v3L n * μ) ^ 2 = v3L n ^ 2 * (s * s * s * s) := by rw [← hss]; ring
        rw [h5]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h6 := mul_le_mul (mul_le_mul hsE hsE hs0.le (by positivity)) hsE hs0.le (by positivity)
        have h7 := mul_le_mul_of_nonneg_right h6 hs0.le
        exact h7.trans_eq (by ring)
      have h4 : v3L n * (E ^ 2 * s) ≤ v3L n ^ 2 * (E ^ 6 * s) := by
        have h5 := hpow 1 2 (by norm_num)
        rw [pow_one] at h5
        exact mul_le_mul h5 (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1 (by norm_num)) hs0.le) (by positivity) (by positivity)
      linarith only [h2, h3, h4]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C by positivity)
    refine h2.trans ?_
    have h3 : 2 * C * (3 * v3L n ^ 2 * (E ^ 6 * s)) = 12000 * v3L n ^ 6 * s / E ^ 2 := by
      rw [hC, hEn]; field_simp; norm_num
    rw [h3, div_le_iff₀ (by positivity)]
    have h4 : 12000 * v3L n ^ 6 ≤ e * E ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_left (show E ≤ E ^ 2 from le_self_pow₀ hE1 (by norm_num)) he.le
      linarith only [h5, hEe, hpow1 6]
    have h5 := mul_le_mul_of_nonneg_right h4 hs0.le
    linarith only [h5]
  have hsmall : C * ((I : ℝ) + (I : ℝ) ^ 2) ≤ 1 := by
    have h1 : (I : ℝ) ^ 2 ≤ n / v3L n ^ 6 := by
      refine (pow_le_pow_left₀ hI0 hF 2).trans_eq ?_
      rw [div_pow, Real.sq_sqrt hn.le]; ring
    have h2 : (I : ℝ) ≤ n / v3L n ^ 6 := by
      refine hIsq.trans ?_
      rw [le_div_iff₀ (by positivity), hsqE, hEn]
      have h3 : v3L n ^ 6 ≤ E ^ 4 := by
        have h4 : E ≤ E ^ 4 := le_self_pow₀ hE1 (by norm_num)
        linarith only [h4, hE5, hpow1 6]
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ E ^ 4 by positivity)
      linarith only [this, show E ^ 4 * E ^ 4 = E ^ 8 by ring]
    refine (mul_le_mul_of_nonneg_left (add_le_add h2 h1) hC0).trans ?_
    have h5 : C * (n / v3L n ^ 6 + n / v3L n ^ 6) = 4000 / v3L n ^ 2 := by rw [hC]; field_simp; norm_num
    rw [h5, div_le_one (by positivity)]
    nlinarith only [hL4]
  have herr := v3_removal_sum (f := v3Residual n p k) (x := Real.log x) (C := C) (I := I)
    (fun r hr => hstep r ((show (r : ℝ) ≤ I by exact_mod_cast hr.le).trans hIsq))
  have hb := v3_binomial_remainder F (v3Residual n p k) hx hC0 hsmall herr
  dsimp only at hb
  set t := x / (1 + x)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only)
  have htl : t ≤ Real.log (1 + x) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith only [hx])
    have h2 : 1 - (1 + x)⁻¹ = t := by
      change _ = x / (1 + x)
      have : (1 + x) ≠ 0 := by linarith only [hx]
      field_simp; ring
    rwa [h2] at h1
  have hres0 : v3Residual n p k 0 = v3SInt (v3ACut n p - 1) (v3q p) n k := by unfold v3Residual; simp
  rw [hres0] at hb
  have e1 : v3FamPot n p F k - v3TiltedPot n p k - ((I : ℝ) - μ) * Real.log (1 + x) =
      Real.log (∑ S ∈ F.powerset, Real.exp (v3Residual n p k S.card)) - v3SInt (v3ACut n p - 1) (v3q p) n k - I * Real.log (1 + x) := by
    unfold v3FamPot v3TiltedPot; ring
  rw [e1]
  refine hb.trans ?_
  have h1 : 2 * (I : ℝ) * t + (I * t) ^ 2 ≤ (2 * I + (I : ℝ) ^ 2) * t := by
    have h2 : t ^ 2 ≤ t := by nlinarith only [ht0, ht1]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (I : ℝ))
    linarith only [h3, show ((I : ℝ) * t) ^ 2 = (I : ℝ) ^ 2 * t ^ 2 by ring]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C by positivity)
  have h3 := mul_le_mul hbig htl ht0 (by positivity)
  linarith only [h2, h3]

theorem v3_pwl_linear_bound {f g h : ℕ → ℝ} {c T x : ℝ} (hx : 0 ≤ x) (h1 : |f ⌊x⌋₊ - g ⌊x⌋₊ - c * h ⌊x⌋₊| ≤ T)
    (h2 : |f (⌊x⌋₊ + 1) - g (⌊x⌋₊ + 1) - c * h (⌊x⌋₊ + 1)| ≤ T) : |v3Pwl f x - v3Pwl g x - c * v3Pwl h x| ≤ T := by
  have h3 := v3_pwl_close (f := f) (g := fun k => g k + c * h k) (T := T) hx
    (by rw [← sub_sub]; exact h1) (by rw [← sub_sub]; exact h2)
  have h4 : v3Pwl (fun k => g k + c * h k) x = v3Pwl g x + c * v3Pwl h x := by unfold v3Pwl; dsimp only; ring
  rwa [h4, ← sub_sub] at h3

/-- The root against the linear prediction, with relative error. -/
theorem v3_root_prediction {p : ℕ → ℝ} (hp : V3Narrow p) {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) :
    ∀ᶠ n in atTop, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4 → ∀ G : SimpleGraph (Fin n),
      |v3SupplyNoise (p n) G| ≤ B → |v3Root (p n) G - v3Prediction (p n) G| ≤ ε * v3Sigma n (p n) := by
  set e := min (ε / (8 * (B + 2))) (1 / 4) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 4 := min_le_right _ _
  have heε : 8 * e * (B + 2) ≤ ε := by
    have h1 : e ≤ ε / (8 * (B + 2)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith only [h1]
  obtain ⟨Λ₁, _, htyp⟩ := v3_typical hB
  obtain ⟨Λ₂, _, hnear⟩ := v3_near_centre (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨Λ₃, _, hlin⟩ := v3_lin_relative he0
  filter_upwards [v3_scalars hp he0 he1, v3_loc hp Λ₁, v3_loc hp Λ₂, v3_loc hp Λ₃] with n hsc h l₂ l₃ hμ G hnoise
  obtain ⟨hf, hσ, hσD, hR0, hR, hlog⟩ := hsc hμ
  set F := v3Family G (v3ACut n (p n)) with hF
  have hT := htyp n (p n) h hμ F.card hnoise
  have hmu := h.mu0
  have hD := h.D0
  set μ := v3Mu n (p n) (v3ACut n (p n))
  set D := v3D n (p n)
  set σ := v3Sigma n (p n)
  set z := v3ZCenter n (p n)
  set R := Real.log (1 + v3RhoProxy n (p n))
  set y := (F.card : ℝ) - μ
  set s := Real.sqrt μ
  have hs0 : 0 < s := Real.sqrt_pos.mpr hmu
  obtain ⟨r1, r2, r3⟩ := v3FamRoot_spec hD he1 hf hT.small
  obtain ⟨z1, z2, z3, _⟩ := hf.z
  have hz := hnear n (p n) l₂ hμ e he1 hf hσ hσD hR z (by rw [sub_self, abs_zero]; positivity)
  -- integers next to the centre
  have hz0 := hz.2.2.1
  have hzfl : ⌊z⌋₊ ≤ z := Nat.floor_le hz0.le
  have hzfl2 := Nat.lt_floor_add_one z
  have hint : ∀ k : ℕ, k = ⌊z⌋₊ ∨ k = ⌊z⌋₊ + 1 → v3BandLo n (p n) ≤ k ∧ k ≤ v3BandHi n (p n) ∧
      |(n : ℝ) / k - v3S0 n (p n)| ≤ 4 * Real.log (v3L n) / v3L n := by
    intro k hk
    have hkz : |(k : ℝ) - z| ≤ 1 := by
      rcases hk with rfl | rfl
      · rw [abs_le]; constructor <;> linarith only [hzfl, hzfl2]
      · push_cast; rw [abs_le]; constructor <;> linarith only [hzfl, hzfl2]
    have hq := hnear n (p n) l₂ hμ e he1 hf hσ hσD hR k (by linarith only [hkz, hσ])
    exact ⟨by exact_mod_cast (by linarith only [hq.1] : (v3BandLo n (p n) : ℝ) ≤ k),
      by exact_mod_cast (by linarith only [hq.2.1] : (k : ℝ) ≤ v3BandHi n (p n)), hq.2.2.2.1⟩
  have hsmall := hz.2.2.2.2
  have hlogk : ∀ k : ℕ, k = ⌊z⌋₊ ∨ k = ⌊z⌋₊ + 1 → |Real.log (1 + v3TildeRhoInt n (p n) k) - R| ≤ e * R := fun k hk => by
    obtain ⟨a1, a2, a3⟩ := hint k hk; exact hlog k a1 a2 a3
  have hlink : ∀ k : ℕ, k = ⌊z⌋₊ ∨ k = ⌊z⌋₊ + 1 →
      |v3FamPot n (p n) F k - v3TiltedPot n (p n) k - y * Real.log (1 + v3TildeRhoInt n (p n) k)| ≤ e * (s * (2 * R)) := by
    intro k hk
    obtain ⟨_, _, a3⟩ := hint k hk
    refine (hlin n (p n) l₃ hμ F hT.small hT.rel k (a3.trans (hsmall.trans (by norm_num)))).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hs0.le) he0.le
    have h1 := (abs_le.mp (hlogk k hk)).2
    have h2 := mul_le_mul_of_nonneg_right he1 hR0
    linarith only [h1, h2, hR0]
  have hP := v3_pwl_linear_bound (f := v3FamPot n (p n) F) (g := v3TiltedPot n (p n)) (h := fun k => Real.log (1 + v3TildeRhoInt n (p n) k))
    (c := y) hz0.le (hlink _ (Or.inl rfl)) (hlink _ (Or.inr rfl))
  rw [z3, sub_zero] at hP
  have hRz : |v3Pwl (fun k => Real.log (1 + v3TildeRhoInt n (p n) k)) z - R| ≤ e * R := by
    have h1 := v3_pwl_close (f := fun k => Real.log (1 + v3TildeRhoInt n (p n) k)) (g := fun _ => R) hz0.le (hlogk _ (Or.inl rfl)) (hlogk _ (Or.inr rfl))
    have h2 : v3Pwl (fun _ => R) z = R := by unfold v3Pwl; dsimp only; ring
    rwa [h2] at h1
  set P := v3Pwl (v3FamPot n (p n) F) z
  have hyB : |y| ≤ B * s := hT.dev
  have hPy : |P - y * R| ≤ e * (B + 2) * (s * R) := by
    have h1 : |y * v3Pwl (fun k => Real.log (1 + v3TildeRhoInt n (p n) k)) z - y * R| ≤ B * s * (e * R) := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul hyB hRz (abs_nonneg _) (by positivity)
    have h2 := abs_sub_le P (y * v3Pwl (fun k => Real.log (1 + v3TildeRhoInt n (p n) k)) z) (y * R)
    linarith only [hP, h1, h2]
  have hsR : s * R = σ * D := hσD.symm
  rw [hsR] at hPy
  have hσD0 : 0 ≤ σ * D := by positivity
  have hyR : |y * R| ≤ B * (σ * D) := by
    rw [abs_mul, abs_of_nonneg hR0, ← hsR]
    have := mul_le_mul_of_nonneg_right hyB hR0; linarith only [this]
  have hPb : |P| ≤ 2 * (B + 1) * (σ * D) := by
    have h1 := abs_sub_abs_le_abs_sub P (y * R)
    have h2 := mul_le_mul_of_nonneg_right (show e * (B + 2) ≤ 1 / 4 * (B + 2) from mul_le_mul_of_nonneg_right he1 (by linarith only [hB])) hσD0
    have h3 : 0 ≤ B * (σ * D) := by positivity
    linarith only [h1, h2, h3, hPy, hyR, hσD0]
  -- slope of the family potential between the centre and the root
  set Y := v3FamRoot n (p n) F
  have hslope : |D * (Y - z) + P| ≤ 2 * e * |P| := by
    have key : ∀ d : ℝ, 0 ≤ d → (1 - e) * D * d ≤ |P| → D * d ≤ 2 * |P| := by
      intro d hd h1
      have h2 := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - e by linarith only [he1]) (mul_nonneg hD.le hd)
      linarith only [h1, h2]
    rcases le_total z Y with hle | hle
    · have h1 := v3Pwl_slope_bounds (v3FamPot n (p n) F) (a := v3BandLo n (p n)) (b := v3BandHi n (p n))
        (fun k hk hk' => hf.famStep F hT.small k hk hk'.le) z1 hle r2
      rw [r3] at h1
      have h2 : 0 ≤ Y - z := sub_nonneg.mpr hle
      have h3 : P ≤ 0 := by
        have := mul_nonneg (mul_nonneg (show 0 ≤ 1 - e by linarith only [he1]) hD.le) h2
        linarith only [h1.1, this]
      have h4 := key (Y - z) h2 (by rw [abs_of_nonpos h3]; linarith only [h1.1])
      have h5 := mul_le_mul_of_nonneg_left h4 he0.le
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h5]
    · have h1 := v3Pwl_slope_bounds (v3FamPot n (p n) F) (a := v3BandLo n (p n)) (b := v3BandHi n (p n))
        (fun k hk hk' => hf.famStep F hT.small k hk hk'.le) r1 hle z2
      rw [r3] at h1
      have h2 : 0 ≤ z - Y := sub_nonneg.mpr hle
      have h3 : 0 ≤ P := by
        have := mul_nonneg (mul_nonneg (show 0 ≤ 1 - e by linarith only [he1]) hD.le) h2
        linarith only [h1.1, this]
      have h4 := key (z - Y) h2 (by rw [abs_of_nonneg h3]; linarith only [h1.1])
      have h5 := mul_le_mul_of_nonneg_left h4 he0.le
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h5]
  have hxD : D * (v3Prediction (p n) G - z) = -(y * R) := by
    rw [v3_prediction_eq G hmu]
    change D * (z - R / D * y - z) = _
    field_simp; ring
  have hfin : |D * (Y - v3Prediction (p n) G)| ≤ ε * (σ * D) := by
    have h1 : D * (Y - v3Prediction (p n) G) = (D * (Y - z) + P) - (P - y * R) := by linarith only [hxD]
    rw [h1]
    have h2 := abs_sub (D * (Y - z) + P) (P - y * R)
    have h3 := mul_le_mul_of_nonneg_left hPb (show 0 ≤ 2 * e by positivity)
    have h4 := mul_le_mul_of_nonneg_right heε hσD0
    have h5 : 0 ≤ e * (σ * D) := by positivity
    have h6 : 0 ≤ e * B * (σ * D) := by positivity
    linarith only [h2, h3, h4, h5, h6, hslope, hPy]
  change |Y - _| ≤ _
  rw [abs_mul, abs_of_pos hD] at hfin
  refine le_of_mul_le_mul_left ?_ hD
  linarith only [hfin]

/-- Moment tests give the bound for any event of the form `χ` outside an interval. -/
theorem v3_moment_of_tests {n : ℕ} {S : Finset (SimpleGraph (Fin n))} {p δ lo hi : ℝ} {k j : ℕ} (hk : k ≤ n)
    (ha : 2 ≤ v3ACut n p) (hlo : lo ≤ (k : ℝ) + 1) (hhi : (j : ℝ) ≤ hi)
    (h1 : ∑ f ∈ boundedColorings n k (v3ACut n p), v3MaskCount S (monoEdges f) ≤ δ * S.card * k.factorial)
    {A : Finset (Fin n → Fin j)} (hp : 0 < ∑ f ∈ A, v3MaskCount S (monoEdges f))
    (h2 : S.card * (∑ f ∈ A, ∑ g ∈ A, v3MaskCount S (monoEdges f ∪ monoEdges g)) ≤ (1 + δ) * (∑ f ∈ A, v3MaskCount S (monoEdges f)) ^ 2) :
    V3MomentTests S (fun G => V3Disjoint G (v3ACut n p) ∧ ((v3Chi G : ℝ) < lo ∨ hi < (v3Chi G : ℝ))) δ := by
  have hf : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  refine ⟨fun G => (truncatedColoringCount G k (v3ACut n p) : ℝ) / k.factorial,
    fun G => (coloringSubsetCount A G : ℝ), fun _ _ => by positivity, ?_, ?_,
    by rwa [v3_mask_first], by rwa [v3_mask_second, v3_mask_first]⟩
  · rintro G hG ⟨hd, hl | hh⟩
    · left
      have hl' := hl.trans_le hlo
      have hc : v3Chi G < (k : ℤ) + 1 := by exact_mod_cast hl'
      have hcol := (v3_chi_le (k := k) (G := G)).mp (by omega)
      exact (one_le_div hf).mpr (Nat.cast_le.mpr (factorial_le_truncatedColoringCount_of_no_large_indep
        hk (by omega) hcol (v3_disjoint_cap ha hd)))
    · right
      have hh' := hhi.trans_lt hh
      by_contra hne
      have hpos : 0 < coloringSubsetCount A G := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hne)
      obtain ⟨f, hf⟩ := card_pos.mp hpos
      have hc : G.Colorable j := ⟨SimpleGraph.Coloring.mk f fun hadj => (mem_filter.mp hf).2 _ _ hadj⟩
      exact (not_le_of_gt hh') (by exact_mod_cast v3_chi_le.mpr hc)
  · rw [← sum_div, div_le_iff₀ hf]
    unfold truncatedColoringCount
    rwa [v3_mask_first]

/-- Upper bounds uniform over the edge window transfer to both models. -/
theorem v3_window_transfer {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop) (E : ∀ n, SimpleGraph (Fin n) → Prop) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (he : ∀ᶠ n in l, ∀ M : ℕ, |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) →
      gnmProb n M (E n) ≤ δ) (fixed : Bool) :
    ∀ᶠ n in l, v3GraphLaw fixed n (p n) (E n) ≤ δ + δ := by
  have hLtop : Tendsto v3L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun n => p n * (n.choose 2 : ℝ)) atTop atTop := by
    have hc := hr.1
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4)).const_mul_atTop hc)
    filter_upwards [hr.2.1, hLtop.eventually_gt_atTop 0, eventually_ge_atTop 2] with n h hl hn
    have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hL : v3L n ≤ n := by unfold v3L; linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ))]
    have hp := (div_le_div_of_nonneg_left hc.le hl hL).trans h.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
    rw [choose_two_cast]
    field_simp
    nlinarith
  cases fixed
  · let W := fun n => ∀ M : ℕ, |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) →
      gnmProb n M (E n) ≤ δ
    let P := fun n G => W n ∧ E n G
    have hw : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ M : ℕ,
        |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) →
        0 - η ≤ gnmProb n M (P n) ∧ gnmProb n M (P n) ≤ δ + η := by
      intro η hη
      filter_upwards with n
      intro M hM
      refine ⟨le_trans (by linarith : 0 - η ≤ 0) (gnmProb_nonneg _ _ _), ?_⟩
      by_cases h : W n
      · simpa [P, h] using (h M hM).trans (le_add_of_nonneg_right hη.le)
      · simp [P, h, gnmProb, add_nonneg hd.le hη.le]
    have h := v3_gnpProb_sandwich_of_gnmProb_window p P (v3_regime_prob hr) hm hd.le le_rfl hd' hw δ hd
    filter_upwards [he, h.filter_mono hl] with n hn hb
    change W n at hn
    simpa [P, hn, v3GraphLaw] using hb.2
  · filter_upwards [he, (hm.mono_left hl).eventually_ge_atTop 1, (hLtop.mono_left hl).eventually_ge_atTop 1] with n he' hm' hL
    refine le_trans (he' _ ?_) (le_add_of_nonneg_right hd.le)
    have hs : 1 ≤ Real.sqrt (p n * (n.choose 2 : ℝ)) := Real.one_le_sqrt.mpr hm'
    refine le_trans ?_ (one_le_mul_of_one_le_of_one_le hL hs)
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le (zero_le_one.trans hm'), Nat.lt_floor_add_one (p n * (n.choose 2 : ℝ))]

/-- Monotonicity and subadditivity of the graph laws. -/
theorem v3_law_union3 {n : ℕ} {p : ℝ} (fixed : Bool) (hp : 0 ≤ p ∧ p ≤ 1) {E A B C : SimpleGraph (Fin n) → Prop}
    (h : ∀ G, E G → A G ∨ (B G ∨ C G)) :
    0 ≤ v3GraphLaw fixed n p E ∧ v3GraphLaw fixed n p E ≤ v3GraphLaw fixed n p A + (v3GraphLaw fixed n p B + v3GraphLaw fixed n p C) := by
  cases fixed
  · exact ⟨gnpProb_nonneg hp.1 hp.2 _, (gnpProb_mono hp.1 hp.2 h).trans ((gnpProb_union_le hp.1 hp.2 A _).trans
      (add_le_add le_rfl (gnpProb_union_le hp.1 hp.2 B C)))⟩
  · exact ⟨gnmProb_nonneg _ _ _, (gnmProb_mono _ _ h).trans ((gnmProb_union_le _ _ A _).trans
      (add_le_add le_rfl (gnmProb_union_le _ _ B C)))⟩

/-- The chromatic number against the random root, with an absolute error. -/
theorem v3_root_law {p : ℕ → ℝ} (hp : V3Narrow p) {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4) (fixed : Bool) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => v3GraphLaw fixed n (p n) (fun G =>
      (v3Chi G : ℝ) < v3Root (p n) G - ε ∨ v3Root (p n) G + 1 + ε < (v3Chi G : ℝ))) l (𝓝 0) := by
  have hr := v3_regime_one_four hp
  refine Metric.tendsto_nhds.mpr fun ξ hξ => ?_
  set δ := min (ξ / 8) (1 / 4) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨B, hB, htight⟩ := v3_supply_tight hr hl hμ fixed δ hδ0
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / 4 := ⟨_, rfl⟩
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨Λ₁, _, htyp⟩ := v3_typical hB
  obtain ⟨Λ₂, _, hnear⟩ := v3_near_centre (show 0 < B + 1 + 2 by positivity)
  obtain ⟨Λ₃, _, hlow⟩ := v3_lower_test (show 0 < ε' / 2 by positivity) hδ0
  obtain ⟨Λ₄, _, hupp⟩ := v3_upper_test (show 0 < ε' / 2 by positivity) (by
    have : ε' ≤ 1 := min_le_right _ _
    linarith only [this]) hδ0 (by linarith only [hδ1])
  obtain ⟨Λ₅, _, hgeo⟩ := v3_band_geometry
  have hwin : ∀ᶠ n in l, ∀ M : ℕ, |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) →
      gnmProb n M (fun G => |v3SupplyNoise (p n) G| ≤ B ∧ V3Disjoint G (v3ACut n (p n)) ∧
        ((v3Chi G : ℝ) < v3Root (p n) G - ε ∨ v3Root (p n) G + 1 + ε < (v3Chi G : ℝ))) ≤ 2 * δ := by
    filter_upwards [hμ, (v3_scalars hp (show (0 : ℝ) < e by rw [he]; norm_num) he.le).filter_mono hl,
      (v3_root_prediction hp one_pos hB).filter_mono hl, (v3_loc hp Λ₁).filter_mono hl, (v3_loc hp Λ₂).filter_mono hl,
      (v3_loc hp Λ₃).filter_mono hl, (v3_loc hp Λ₄).filter_mono hl, (v3_loc hp Λ₅).filter_mono hl] with n hμn hsc hroot h l₂ l₃ l₄ l₅
    intro M hM
    obtain ⟨hf, hσ, hσD, hR0, hR, _⟩ := hsc hμn
    set a := v3ACut n (p n) with ha
    have ha2 : 2 ≤ a := by have := h.a100; omega
    refine (v3_condition_on_family (a := a) _ (fun _ => True) hδ0.le ?_).trans_eq (by simp [gnmProb])
    intro F hF _
    set S := (graphsWithEdges n M).filter (fun H => v3Family H a = F) with hS
    by_cases hE : ∃ G ∈ S, |v3SupplyNoise (p n) G| ≤ B ∧ V3Disjoint G a
    · obtain ⟨G, hG, hnoise, hdis⟩ := hE
      have hGF := (mem_filter.mp hG).2
      have hFsub : F ⊆ univ.powersetCard a := hGF ▸ filter_subset _ _
      have hFdis : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id := hGF ▸ hdis
      have hT := htyp n (p n) h hμn F.card (by
        have : F.card = indepSetCount G a := by rw [← hGF]; rfl
        rw [this]; exact hnoise)
      have hD := h.D0
      set D := v3D n (p n)
      set σ := v3Sigma n (p n)
      set z := v3ZCenter n (p n)
      obtain ⟨r1, r2, r3⟩ := v3FamRoot_spec hD he.le hf hT.small
      set Y := v3FamRoot n (p n) F
      have hYG : ∀ H ∈ S, v3Root (p n) H = Y := fun H hH => by unfold v3Root; rw [← ha, (mem_filter.mp hH).2]
      have hYz : |Y - z| ≤ (B + 1) * σ := by
        have h1 := hroot hμn G hnoise
        rw [hYG G hG, one_mul] at h1
        have h2 : |v3Prediction (p n) G - z| ≤ B * σ := by
          unfold v3Prediction
          change |z + σ * v3SupplyNoise (p n) G - z| ≤ _
          rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hσ, mul_comm]
          exact mul_le_mul_of_nonneg_right hnoise hσ
        linarith only [abs_sub_le Y (v3Prediction (p n) G) z, h1, h2]
      have hnY : ∀ w : ℝ, |w - Y| ≤ 2 → |w - z| ≤ (B + 1 + 2) * (1 + σ) := by
        intro w hw
        have h1 := abs_sub_le w Y z
        have h2 : 0 ≤ (B + 1) * 1 + 2 * σ := by positivity
        linarith only [h1, hw, hYz, h2]
      have hε'1 : ε' ≤ 1 := min_le_right _ _
      have hε'ε : ε' ≤ ε := min_le_left _ _
      have hx1 := hnear n (p n) l₂ hμn e he.le hf hσ hσD hR (Y - ε') (hnY _ (by
        rw [show Y - ε' - Y = -ε' by ring, abs_neg, abs_of_pos hε'0]; linarith only [hε'1]))
      set k := ⌊Y - ε'⌋₊
      set j := ⌈Y + ε'⌉₊
      have hk1 : (k : ℝ) ≤ Y - ε' := Nat.floor_le hx1.2.2.1.le
      have hk2 : Y - ε' < k + 1 := Nat.lt_floor_add_one _
      have hj1 : Y + ε' ≤ j := Nat.le_ceil _
      have hj2 : (j : ℝ) < Y + ε' + 1 := Nat.ceil_lt_add_one (by linarith only [hx1.2.2.1, hε'0])
      obtain ⟨kb1, kb2, _, kb4, kb5⟩ := hnear n (p n) l₂ hμn e he.le hf hσ hσD hR k (hnY _ (by
        rw [abs_le]; constructor <;> linarith only [hk1, hk2, hε'0, hε'1]))
      obtain ⟨jb1, jb2, _, jb4, _⟩ := hnear n (p n) l₂ hμn e he.le hf hσ hσD hR j (hnY _ (by
        rw [abs_le]; constructor <;> linarith only [hj1, hj2, hε'0, hε'1]))
      have hkL : v3BandLo n (p n) ≤ k := by exact_mod_cast (by linarith only [kb1] : (v3BandLo n (p n) : ℝ) ≤ k)
      have hkL' : (v3BandLo n (p n) : ℝ) ≤ k := by exact_mod_cast hkL
      have hkH : k ≤ v3BandHi n (p n) := by exact_mod_cast (by linarith only [kb2] : (k : ℝ) ≤ v3BandHi n (p n))
      have hjH : (j : ℝ) ≤ v3BandHi n (p n) := by linarith only [jb2]
      have hslope := fun {x y : ℝ} (u1 : (v3BandLo n (p n) : ℝ) ≤ x) (u2 : x ≤ y) (u3 : y ≤ (v3BandHi n (p n) : ℝ)) =>
        v3Pwl_slope_bounds (v3FamPot n (p n) F) (a := v3BandLo n (p n)) (b := v3BandHi n (p n))
          (fun i hi hi' => hf.famStep F hT.small i hi hi'.le) u1 u2 u3
      have hPk : v3FamPot n (p n) F k ≤ -(ε' / 2 * D) := by
        have h1 := (hslope hkL' (by linarith only [hk1, hε'0]) r2).1
        rw [r3, v3Pwl_nat] at h1
        have h2 := mul_le_mul_of_nonneg_left (show ε' ≤ Y - k by linarith only [hk1]) (show 0 ≤ (1 - e) * D by
          exact mul_nonneg (by rw [he]; norm_num) hD.le)
        have h3 : (1 - e) * D * ε' = 3 / 4 * (ε' * D) := by rw [he]; ring
        have h4 : 0 < ε' * D := by positivity
        linarith only [h1, h2, h3, h4]
      have hPj : ε' / 2 * D ≤ v3FamPot n (p n) F j := by
        have h1 := (hslope r1 (by linarith only [hj1, hε'0]) hjH).1
        rw [r3, v3Pwl_nat] at h1
        have h2 := mul_le_mul_of_nonneg_left (show ε' ≤ j - Y by linarith only [hj1]) (show 0 ≤ (1 - e) * D by
          exact mul_nonneg (by rw [he]; norm_num) hD.le)
        have h3 : (1 - e) * D * ε' = 3 / 4 * (ε' * D) := by rw [he]; ring
        have h4 : 0 < ε' * D := by positivity
        linarith only [h1, h2, h3, h4]
      have hkn := ((hgeo n (p n) l₅).1 k hkL (by omega)).2.1
      have hlowt := hlow n (p n) l₃ hμn F hFsub hFdis hT.small hT.rel M hM k (kb4.trans (kb5.trans (by norm_num))) hPk
      obtain ⟨A, hA1, hA2⟩ := hupp n (p n) l₄ hμn F hFsub hFdis hT.small M hM j (jb4.trans kb5) hPj
      obtain ⟨L, Z, hL, hbad, hw⟩ := v3_moment_of_tests (p := p n) (lo := Y - ε) (hi := Y + 1 + ε) (by exact_mod_cast hkn) ha2
        (by linarith only [hk2, hε'ε]) (by linarith only [hj2, hε'ε]) hlowt hA1 hA2
      refine ⟨L, Z, hL, fun X hX hXE => hbad X hX ⟨hXE.2.1, ?_⟩, hw⟩
      have := hXE.2.2
      rwa [hYG X hX] at this
    · obtain ⟨G, hG, heq⟩ := Finset.mem_image.mp hF
      have hs : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨G, mem_filter.mpr ⟨hG, heq⟩⟩)
      refine ⟨fun _ => 0, fun _ => 1, fun _ _ => le_rfl, fun X hx hX => (hE ⟨X, hx, hX.1, hX.2.1⟩).elim, ?_, ?_, ?_⟩
      · simp [mul_nonneg hδ0.le hs.le]
      · simpa using hs
      · simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, ← sq]
        exact le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hδ0])
  have hu := v3_window_transfer hr hl _ (show 0 < 2 * δ by positivity) (by linarith only [hδ1]) hwin fixed
  filter_upwards [hu, htight, (v3_disjoint_whp hr hl hμ fixed).eventually (Iio_mem_nhds hδ0),
    (v3_regime_prob hr).filter_mono hl] with n h1 h2 h3 hpn
  obtain ⟨b1, b2⟩ := v3_law_union3 fixed hpn (E := fun G => (v3Chi G : ℝ) < v3Root (p n) G - ε ∨ v3Root (p n) G + 1 + ε < (v3Chi G : ℝ))
    (A := fun G => ¬ V3Disjoint G (v3ACut n (p n))) (B := fun G => B < |v3SupplyNoise (p n) G|)
    (C := fun G => |v3SupplyNoise (p n) G| ≤ B ∧ V3Disjoint G (v3ACut n (p n)) ∧
        ((v3Chi G : ℝ) < v3Root (p n) G - ε ∨ v3Root (p n) G + 1 + ε < (v3Chi G : ℝ)))
    (fun G hG => by
      by_cases h : V3Disjoint G (v3ACut n (p n))
      · by_cases h' : B < |v3SupplyNoise (p n) G|
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr ⟨not_lt.mp h', h, hG⟩)
      · exact Or.inl h)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg b1]
  have h3' : v3GraphLaw fixed n (p n) (fun G => ¬ V3Disjoint G (v3ACut n (p n))) < δ := h3
  have h4 : δ ≤ ξ / 8 := min_le_left _ _
  linarith only [b2, h1, h2, h3', h4, hξ]

end ChiGnpE2E
