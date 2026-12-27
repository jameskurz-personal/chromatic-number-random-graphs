module

public import ChiGnpE2E.V3Removal
import Mathlib.Tactic

/-!
# The tilted potential, its zero, and the potential of a family

`v3FamPot n p F k` is the first-moment potential given the family `F`. For a
small disjoint family it differs from the tilted potential by a centred
linear term, uniformly in the band.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- The first-moment potential of a disjoint family. -/
noncomputable def v3FamPot (n : ℕ) (p : ℝ) (F : Finset (Finset (Fin n))) (k : ℕ) : ℝ :=
  Real.log (∑ S ∈ F.powerset, Real.exp (v3Residual n p k S.card)) - v3J0 n p

theorem v3_log_one_add_lipschitz {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log (1 + x) - Real.log (1 + y)| ≤ |Real.log x - Real.log y| := by
  have key : ∀ x y : ℝ, 0 < x → 0 < y → y ≤ x → |Real.log (1 + x) - Real.log (1 + y)| ≤ |Real.log x - Real.log y| := by
    intro x y hx hy hxy
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith only [hxy]))),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy hxy)), ← Real.log_div (by positivity) (by positivity),
      ← Real.log_div hx.ne' hy.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) hy]; linarith only [hxy]
  rcases le_total y x with h | h
  · exact key x y hx hy h
  · rw [abs_sub_comm, abs_sub_comm (Real.log x)]; exact key y x hy hx h

/-- Raising the cap by one changes the potential by at most the expected number of new classes. -/
theorem v3SInt_cap_step {b v l : ℕ} {q : ℝ} (hb : 1 ≤ b) (hv : 1 ≤ v) (hl : 1 ≤ l) (hs : (v : ℝ) / l < b) :
    v3SInt b q v l ≤ v3SInt (b + 1) q v l ∧
      v3SInt (b + 1) q v l ≤ v3SInt b q v l + l * v3PiExtrap b q ((v : ℝ) / l) (b + 1) := by
  have hv0 : 0 < (v : ℝ) := by positivity
  have hl0 : 0 < (l : ℝ) := by positivity
  have hs0 := div_pos hv0 hl0
  have hs' : (v : ℝ) / l < ((b + 1 : ℕ) : ℝ) := by push_cast; linarith only [hs]
  obtain ⟨h1, h2⟩ := v3SaddleNu_spec hb q hs0 hs
  obtain ⟨h3, h4⟩ := v3SaddleNu_spec (show 1 ≤ b + 1 by omega) q hs0 hs'
  have m1 := tilted_legendre_min hb q hl0 h1 h3 h2
  have m2 := tilted_legendre_min (show 1 ≤ b + 1 by omega) q hl0 h3 h1 h4
  have hZ : ∀ ν : ℝ, tiltedZ (b + 1) ν q = tiltedZ b ν q + tiltedWeight ν q (b + 1) := fun ν => sum_range_succ _ _
  unfold v3SInt v3Legendre
  dsimp only
  constructor
  · refine add_le_add le_rfl (m1.trans ?_)
    refine sub_le_sub_right (mul_le_mul_of_nonneg_left (Real.log_le_log (tiltedZ_pos _ h3 _) ?_) hl0.le) _
    rw [hZ]; exact le_add_of_nonneg_right (tiltedWeight_pos h3 _ _).le
  · have h5 : Real.log (tiltedZ (b + 1) (v3SaddleNu b q ((v : ℝ) / l)) q) ≤
        Real.log (tiltedZ b (v3SaddleNu b q ((v : ℝ) / l)) q) + v3PiExtrap b q ((v : ℝ) / l) (b + 1) := by
      have hz := tiltedZ_pos b h1 q
      rw [← sub_le_iff_le_add', ← Real.log_div (tiltedZ_pos _ h1 _).ne' hz.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos (tiltedZ_pos _ h1 _) hz)).trans_eq ?_
      rw [hZ, add_div, div_self hz.ne', add_sub_cancel_left]; rfl
    have h6 := mul_le_mul_of_nonneg_left h5 hl0.le
    linarith only [m2, h6]

/-- Facts about the potentials in the band. -/
structure V3PotFacts (ε : ℝ) (n : ℕ) (p : ℝ) : Prop where
  lt : v3BandLo n p + 2 ≤ v3BandHi n p
  band : ∀ k : ℕ, v3BandLo n p ≤ k → k ≤ v3BandHi n p + 1 → 0 < k ∧ |(n : ℝ) / k - v3S0 n p| ≤ 5 / 4
  stepU : ∀ k : ℕ, v3BandLo n p ≤ k → k ≤ v3BandHi n p →
    (1 - ε) * v3D n p ≤ v3UncondPot n p (k + 1) - v3UncondPot n p k ∧
      v3UncondPot n p (k + 1) - v3UncondPot n p k ≤ (1 + ε) * v3D n p
  z0 : (v3BandLo n p : ℝ) ≤ v3Z0 n p ∧ v3Z0 n p ≤ v3BandHi n p ∧ v3Pwl (v3UncondPot n p) (v3Z0 n p) = 0 ∧
    |(n : ℝ) / v3Z0 n p - v3S0 n p| ≤ 2 * Real.log (v3L n) / v3L n
  step : ∀ k : ℕ, v3BandLo n p ≤ k → k ≤ v3BandHi n p →
    (1 - ε) * v3D n p ≤ v3TiltedPot n p (k + 1) - v3TiltedPot n p k ∧
      v3TiltedPot n p (k + 1) - v3TiltedPot n p k ≤ (1 + ε) * v3D n p
  z : (v3BandLo n p : ℝ) ≤ v3ZCenter n p ∧ v3ZCenter n p ≤ v3BandHi n p ∧ v3Pwl (v3TiltedPot n p) (v3ZCenter n p) = 0 ∧
    |(n : ℝ) / v3ZCenter n p - v3S0 n p| ≤ 3 * Real.log (v3L n) / v3L n
  lin : ∀ F : Finset (Finset (Fin n)), (F.card : ℝ) ≤ Real.sqrt n / v3L n ^ 3 → ∀ k : ℕ, v3BandLo n p ≤ k → k ≤ v3BandHi n p + 1 →
    |v3FamPot n p F k - v3TiltedPot n p k -
      ((F.card : ℝ) - v3Mu n p (v3ACut n p)) * Real.log (1 + v3TildeRhoInt n p k)| ≤ ε
  famStep : ∀ F : Finset (Finset (Fin n)), (F.card : ℝ) ≤ Real.sqrt n / v3L n ^ 3 → ∀ k : ℕ, v3BandLo n p ≤ k → k ≤ v3BandHi n p →
    (1 - ε) * v3D n p ≤ v3FamPot n p F (k + 1) - v3FamPot n p F k ∧
      v3FamPot n p F (k + 1) - v3FamPot n p F k ≤ (1 + ε) * v3D n p
  famEnds : ∀ F : Finset (Finset (Fin n)), (F.card : ℝ) ≤ Real.sqrt n / v3L n ^ 3 →
    v3FamPot n p F (v3BandLo n p) ≤ 0 ∧ 0 ≤ v3FamPot n p F (v3BandHi n p)

theorem v3_log_rho_le : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p → ∀ k : ℕ, 0 < k → (k : ℝ) ≤ n →
    |(n : ℝ) / k - v3S0 n p| ≤ 2 →
    0 ≤ Real.log (1 + v3TildeRhoInt n p k) ∧ Real.log (1 + v3TildeRhoInt n p k) ≤ 3 * v3L n ∧
    k * v3PiExtrap (v3ACut n p - 1) (v3q p) ((n : ℝ) / k) (v3ACut n p) ≤ Real.exp (29 + 3 / 5 * v3L n) := by
  obtain ⟨Λ, h1, hwin⟩ := v3_window_pi (show (0 : ℝ) < 1 by norm_num) le_rfl
  refine ⟨Λ, h1, fun n p h k hk hkn hs => ?_⟩
  obtain ⟨hs0, hsH, hA1, _, _, hπ⟩ := hwin n p h (v3ACut n p - 1) (Or.inr rfl) _ hs
  have hL := h.L0
  have hL4 := h.L4
  have hH0 := h.H0
  have hq0 := h.q0
  have hk0 : 0 < (k : ℝ) := by positivity
  have hmu := h.mu0
  have hmuL := h.muL
  obtain ⟨hν, _⟩ := v3SaddleNu_spec hA1 (v3q p) hs0 (by linarith only [hsH, hH0])
  have hπ0 : 0 < v3PiExtrap (v3ACut n p - 1) (v3q p) ((n : ℝ) / k) (v3ACut n p) := div_pos (tiltedWeight_pos hν _ _) (tiltedZ_pos _ hν _)
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  set s := (n : ℝ) / k
  set a := v3ACut n p
  have hlogπ : Real.log (v3PiExtrap (a - 1) (v3q p) s a) ≤ 29 - 2 * v3H p := by
    have h2 := (abs_le.mp (hπ a (by rw [abs_le]; constructor <;> linarith only [h.a1, h.a2, hs1, hs2, h.H2, hL4, hH0]))).2
    have h3 : 0 ≤ Real.log (2 * Real.pi / v3q p) := by
      apply Real.log_nonneg; rw [le_div_iff₀ hq0]
      have := Real.pi_gt_three; linarith only [this, h.q_small]
    have h4 : (2 * v3H p - 14) ^ 2 ≤ ((a : ℝ) - s) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [h.H1, hL4]) (by linarith only [h.a1, hs2]) 2
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ v3q p / 2 by positivity)
    have h6 : v3q p / 2 * (2 * v3H p - 14) ^ 2 = 2 * v3H p - 28 + 98 * v3q p := by
      linear_combination (2 * v3H p - 28) * h.qH
    have h7 : 0 ≤ 1 / s / 2 * ((a : ℝ) - s) ^ 2 := by positivity
    linarith only [h2, h3, h5, h6, h7, hq0, show -((v3q p + 1 / s) / 2) * ((a : ℝ) - s) ^ 2 = -(v3q p / 2 * ((a : ℝ) - s) ^ 2) - 1 / s / 2 * ((a : ℝ) - s) ^ 2 by ring]
  have hlk : Real.log k ≤ v3L n := Real.log_le_log hk0 hkn
  have hlogkπ : Real.log (k * v3PiExtrap (a - 1) (v3q p) s a) ≤ 29 + 3 / 5 * v3L n := by
    rw [Real.log_mul hk0.ne' hπ0.ne']; linarith only [hlogπ, hlk, h.H1]
  have hkπ : k * v3PiExtrap (a - 1) (v3q p) s a ≤ Real.exp (29 + 3 / 5 * v3L n) := (Real.log_le_iff_le_exp (mul_pos hk0 hπ0)).mp hlogkπ
  have hρ0 : 0 < v3TildeRhoInt n p k := div_pos (mul_pos hk0 hπ0) hmu
  refine ⟨Real.log_nonneg (by linarith only [hρ0]), ?_, hkπ⟩
  have h2 : Real.log (v3TildeRhoInt n p k) ≤ 29 + 8 / 5 * v3L n := by
    change Real.log (k * v3PiExtrap (a - 1) (v3q p) s a / v3Mu n p a) ≤ _
    rw [Real.log_div (mul_pos hk0 hπ0).ne' hmu.ne']
    have h3 := Real.log_nonneg hmuL
    rw [Real.log_mul hL.ne' hmu.ne'] at h3
    have h4 := Real.log_le_sub_one_of_pos hL
    linarith only [hlogkπ, h3, h4]
  have h3 : 1 + v3TildeRhoInt n p k ≤ 2 * Real.exp (29 + 8 / 5 * v3L n) := by
    have h4 := (Real.log_le_iff_le_exp hρ0).mp h2
    have h5 : 1 ≤ Real.exp (29 + 8 / 5 * v3L n) := Real.one_le_exp (by linarith only [hL])
    linarith only [h4, h5]
  refine (Real.log_le_log (by linarith only [hρ0]) h3).trans ?_
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have h6 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  linarith only [h6, hL4]

/-- Membership of the band, with explicit constants. -/
theorem v3_band_geometry : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    (∀ k : ℕ, v3BandLo n p ≤ k → k ≤ v3BandHi n p + 1 → 0 < k ∧ (k : ℝ) ≤ n ∧ |(n : ℝ) / k - v3S0 n p| ≤ 5 / 4) ∧
    (v3BandLo n p : ℝ) ≤ n / (v3S0 n p + 1) ∧ (n : ℝ) / (v3S0 n p - 1) ≤ v3BandHi n p := by
  obtain ⟨Λ₁, h1, hΛ₁⟩ := v3_poly_exp 4 1000 (show (0 : ℝ) < 1 by norm_num)
  refine ⟨Λ₁, h1, fun n p h => ?_⟩
  have hP := hΛ₁ _ h.big
  rw [one_mul, ← h.nexp] at hP
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have hs1 := h.s1
  have hs2 := h.s2
  set s₀ := v3S0 n p
  have hL2 : 10000 * v3L n ≤ v3L n ^ 2 := by nlinarith only [hL4]
  have hs100 : 100 ≤ s₀ := by linarith only [hs1, hL2, hL4]
  have hsn : 20 * (s₀ + 1) ^ 2 ≤ n := by
    have h2 : (s₀ + 1) ^ 2 ≤ (3 * v3L n ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith only [hs100]) (by linarith only [hs2, hL2, hL4]) 2
    linarith only [h2, hP, show (3 * v3L n ^ 2) ^ 2 = 9 * v3L n ^ 4 by ring, sq_nonneg (v3L n ^ 2), show (v3L n ^ 2) ^ 2 = v3L n ^ 4 by ring]
  have hmax : max 1 (s₀ - 1) = s₀ - 1 := max_eq_right (by linarith only [hs100])
  have hp1 : 0 < s₀ + 1 := by linarith only [hs100]
  have hm1 : 0 < s₀ - 1 := by linarith only [hs100]
  have hlo1 : (v3BandLo n p : ℝ) ≤ n / (s₀ + 1) := Nat.floor_le (by positivity)
  have hlo2 : (n : ℝ) / (s₀ + 1) < v3BandLo n p + 1 := Nat.lt_floor_add_one _
  have hhi1 : (n : ℝ) / (s₀ - 1) ≤ v3BandHi n p := by
    have : (n : ℝ) / max 1 (s₀ - 1) ≤ v3BandHi n p := Nat.le_ceil _
    rwa [hmax] at this
  have hhi2 : (v3BandHi n p : ℝ) < n / (s₀ - 1) + 1 := by
    have : (v3BandHi n p : ℝ) < n / max 1 (s₀ - 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    rwa [hmax] at this
  refine ⟨fun k hk1 hk2 => ?_, hlo1, hhi1⟩
  have hk1' : (n : ℝ) / (s₀ + 1) - 1 ≤ k := by
    have : (v3BandLo n p : ℝ) ≤ k := by exact_mod_cast hk1
    linarith only [this, hlo2]
  have hk2' : (k : ℝ) ≤ n / (s₀ - 1) + 2 := by
    have : (k : ℝ) ≤ v3BandHi n p + 1 := by exact_mod_cast hk2
    linarith only [this, hhi2]
  have hdiv : 20 * (s₀ + 1) ≤ n / (s₀ + 1) := by rw [le_div_iff₀ hp1]; linarith only [hsn, show 20 * (s₀ + 1) * (s₀ + 1) = 20 * (s₀ + 1) ^ 2 by ring]
  have hk0 : 0 < (k : ℝ) := by linarith only [hk1', hdiv, hs100]
  have e1 : (n : ℝ) / (s₀ + 1) * (s₀ + 1) = n := div_mul_cancel₀ _ hp1.ne'
  have e2 : (n : ℝ) / (s₀ - 1) * (s₀ - 1) = n := div_mul_cancel₀ _ hm1.ne'
  refine ⟨by exact_mod_cast hk0, ?_, ?_⟩
  · have h2 : (n : ℝ) / (s₀ - 1) ≤ n / 99 := div_le_div_of_nonneg_left hn.le (by norm_num) (by linarith only [hs100])
    linarith only [hk2', h2, hsn, sq_nonneg (s₀ + 1), hs100, show (s₀ + 1) ^ 2 = s₀ ^ 2 + 2 * s₀ + 1 by ring, sq_nonneg s₀]
  · rw [abs_le]
    constructor
    · have h2 := mul_le_mul_of_nonneg_right hk2' (show 0 ≤ s₀ - 5 / 4 by linarith only [hs100])
      have h3 : 20 * (s₀ + 1) ≤ (n : ℝ) / (s₀ - 1) :=
        hdiv.trans (div_le_div_of_nonneg_left hn.le hm1 (by linarith only))
      have h4 : s₀ - 5 / 4 ≤ n / k := by
        rw [le_div_iff₀ hk0]; linarith only [h2, h3, e2, hs100]
      linarith only [h4]
    · rw [sub_le_iff_le_add, div_le_iff₀ hk0]
      have h2 := mul_le_mul_of_nonneg_right hk1' (show 0 ≤ 5 / 4 + s₀ by linarith only [hs100])
      linarith only [h2, e1, hdiv, hs100]

theorem v3_pwl_close {f g : ℕ → ℝ} {T x : ℝ} (hx : 0 ≤ x) (h1 : |f ⌊x⌋₊ - g ⌊x⌋₊| ≤ T) (h2 : |f (⌊x⌋₊ + 1) - g (⌊x⌋₊ + 1)| ≤ T) :
    |v3Pwl f x - v3Pwl g x| ≤ T := by
  unfold v3Pwl
  dsimp only
  have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have h4 := Nat.lt_floor_add_one x
  set t := x - (⌊x⌋₊ : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr h3
  have ht1 : t ≤ 1 := by change x - _ ≤ 1; linarith only [h4]
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  have e : f ⌊x⌋₊ + t * (f (⌊x⌋₊ + 1) - f ⌊x⌋₊) - (g ⌊x⌋₊ + t * (g (⌊x⌋₊ + 1) - g ⌊x⌋₊)) =
      (1 - t) * (f ⌊x⌋₊ - g ⌊x⌋₊) + t * (f (⌊x⌋₊ + 1) - g (⌊x⌋₊ + 1)) := by ring
  rw [e, abs_le]
  have h5 : 0 ≤ 1 - t := by linarith only [ht1]
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_left a1 h5, mul_le_mul_of_nonneg_left a2 h5,
    mul_le_mul_of_nonneg_left b1 ht0, mul_le_mul_of_nonneg_left b2 ht0]

/-- Every family potential in the small-supply range behaves like the tilted potential. -/
theorem v3_pot_facts {p : ℕ → ℝ} (hp : V3Narrow p) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∀ᶠ n in atTop, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4 → V3PotFacts ε n (p n) := by
  obtain ⟨Λ₁, _, hρ⟩ := v3_log_rho_le
  obtain ⟨Λ₂, _, hrem⟩ := v3_removal
  obtain ⟨Λ₃, _, hgeo⟩ := v3_band_geometry
  obtain ⟨Λ₄, _, hΛ₄⟩ := v3_poly_exp 8 (10 ^ 6 * Real.exp 30) (show (0 : ℝ) < 1 / 10 by norm_num)
  have hr := v3_regime_one_four hp
  filter_upwards [v3Regime_saddle_band_asymp hr (ε / 4) (by positivity) (by linarith), v3_loc hp Λ₁, v3_loc hp Λ₂,
    v3_loc hp Λ₃, v3_loc hp Λ₄, v3_loc hp (10 ^ 6 / ε)] with n hS l₁ l₂ l₃ l₄ l₅ hμ
  replace hρ := hρ n (p n) l₁
  replace hrem := hrem n (p n) l₂
  obtain ⟨hband, hlo, hhi⟩ := hgeo n (p n) l₃
  have hP := hΛ₄ _ l₄.big
  have hLε : 10 ^ 6 / ε ≤ v3L n := l₅.big
  clear hgeo hΛ₄ l₁ l₂ l₃ l₄
  have h := l₅
  obtain ⟨hlt, hstepS, _, _, ⟨hz1, hz2, hz3, hz4⟩, _⟩ := hS
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have hD0 := h.D0
  have hD1 := h.D1
  have hmu := h.mu0
  have ha100 := h.a100
  have hs1 := h.s1
  have hs2 := h.s2
  rw [div_le_iff₀ hε] at hLε
  set q := v3q (p n)
  set D := v3D n (p n)
  set a := v3ACut n (p n) with ha
  set μ := v3Mu n (p n) a
  set s₀ := v3S0 n (p n)
  set lo := v3BandLo n (p n)
  set hi := v3BandHi n (p n)
  set z₀ := v3Z0 n (p n)
  have hpow : ∀ i j : ℕ, i ≤ j → v3L n ^ i ≤ v3L n ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hL4]) hij
  have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL4])
  have hL6 : 10 ^ 6 ≤ v3L n := by
    have := mul_le_mul_of_nonneg_left hε1 hL.le; linarith only [this, hLε]
  -- exponential scale
  set E := Real.exp (1 / 10 * v3L n)
  have hE0 : 0 < E := Real.exp_pos _
  have hEn : (n : ℝ) = E ^ 10 := by rw [h.nexp, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hsq : Real.sqrt n = E ^ 5 := by rw [hEn, show E ^ 10 = (E ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have he30 : 1 ≤ Real.exp 30 := Real.one_le_exp (by norm_num)
  have hEL : 10 ^ 6 * v3L n ^ 8 ≤ E := by
    have := mul_le_mul_of_nonneg_right he30 (show 0 ≤ 10 ^ 6 * v3L n ^ 8 by positivity)
    linarith only [this, hP]
  have hE1 : 10 ^ 6 ≤ E := by linarith only [hEL, hpow1 8]
  have hEpow : ∀ i j : ℕ, i ≤ j → E ^ i ≤ E ^ j := fun i j hij => pow_le_pow_right₀ (by linarith only [hE1]) hij
  set T := Real.exp (29 + 3 / 5 * v3L n) + 3 * v3L n * Real.sqrt n with hT
  have hTE : T ≤ E ^ 7 / v3L n ^ 7 := by
    rw [le_div_iff₀ (by positivity), hT, hsq]
    have h1 : Real.exp (29 + 3 / 5 * v3L n) = Real.exp 29 * E ^ 6 := by
      rw [Real.exp_add, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    have h2 : Real.exp 29 ≤ Real.exp 30 := Real.exp_le_exp.mpr (by norm_num)
    rw [h1]
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ E ^ 6 * v3L n ^ 7 by positivity)
    have h4 := mul_le_mul_of_nonneg_right hP (show 0 ≤ E ^ 6 by positivity)
    have h5 := mul_le_mul_of_nonneg_left (hpow 7 8 (by norm_num)) (show 0 ≤ Real.exp 30 * E ^ 6 by positivity)
    have h6 := mul_le_mul_of_nonneg_right hEL (show 0 ≤ E ^ 5 by positivity)
    have h7 := hEpow 6 7 (by norm_num)
    have h8 : 0 ≤ Real.exp 30 * E ^ 6 * v3L n ^ 8 := by positivity
    have h9 : 0 ≤ E ^ 5 * v3L n ^ 8 := by positivity
    linarith only [h3, h4, h5, h6, h7, h8, h9]
  have hT0 : 0 < T := by positivity
  have hTn : 10 ^ 4 * v3L n ^ 4 * T ≤ n / v3L n := by
    have h1 := mul_le_mul_of_nonneg_left hTE (show 0 ≤ 10 ^ 4 * v3L n ^ 4 by positivity)
    refine h1.trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hL, hEn]
    have h2 := mul_le_mul_of_nonneg_left (hpow 5 7 (by norm_num)) (show 0 ≤ 10 ^ 4 * E ^ 7 by positivity)
    have h3 := mul_le_mul_of_nonneg_right (show 10 ^ 4 * E ^ 7 ≤ E ^ 10 by
      have h4 := mul_le_mul_of_nonneg_right (show 10 ^ 4 ≤ E by linarith only [hE1]) (show 0 ≤ E ^ 7 by positivity)
      linarith only [h4, hEpow 8 10 (by norm_num)]) (show 0 ≤ v3L n ^ 7 by positivity)
    linarith only [h2, h3]
  have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsqbig : 10 ^ 6 * v3L n ^ 8 ≤ Real.sqrt n := by
    rw [hsq]; exact hEL.trans (le_self_pow₀ (by linarith only [hE1]) (by norm_num))
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hμs : μ ≤ Real.sqrt n := hμ.trans (div_le_self hsqpos.le (hpow1 4))
  have hDε : 100 ≤ ε * D := by
    have h1 := mul_le_mul_of_nonneg_left hD1 hε.le
    have h2 := mul_le_mul_of_nonneg_left (hpow 1 3 (by norm_num)) hε.le
    rw [pow_one] at h2
    linarith only [h1, h2, hLε]
  -- difference between the two caps
  have hba : a - 1 + 1 = a := by omega
  have hdiff : ∀ k : ℕ, lo ≤ k → k ≤ hi + 1 → |v3TiltedPot n (p n) k - v3UncondPot n (p n) k| ≤ T := by
    intro k h1 h2
    obtain ⟨hk0, hkn, hks⟩ := hband k h1 h2
    obtain ⟨r1, r2, r3⟩ := hρ k hk0 hkn (hks.trans (by norm_num))
    have hc := v3SInt_cap_step (b := a - 1) (v := n) (l := k) (q := q) (by omega) (by have := h.n2; omega) hk0
      (by
        have h3 := (abs_le.mp hks).2
        have h4 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [h4]; linarith only [h3, h.a1, h.H1, hL4])
    rw [hba] at hc
    have e : v3TiltedPot n (p n) k - v3UncondPot n (p n) k = v3SInt (a - 1) q n k - v3SInt a q n k + μ * Real.log (1 + v3TildeRhoInt n (p n) k) := by
      unfold v3TiltedPot v3UncondPot; ring
    have h5 := mul_le_mul hμs r2 r1 hsqpos.le
    have h6 := mul_nonneg hmu.le r1
    rw [e, abs_le, hT]
    constructor <;> linarith only [hc.1, hc.2, r3, h5, h6, Real.exp_pos (29 + 3 / 5 * v3L n), mul_nonneg hL.le hsqpos.le]
  -- steps
  have hU : ∀ k : ℕ, lo ≤ k → k ≤ hi → (1 - ε / 4) * D ≤ v3UncondPot n (p n) (k + 1) - v3UncondPot n (p n) k ∧
      v3UncondPot n (p n) (k + 1) - v3UncondPot n (p n) k ≤ (1 + ε / 4) * D := by
    intro k h1 h2
    have h3 := hstepS a (Or.inl rfl) k h1 h2
    unfold v3UncondPot
    constructor <;> linarith only [h3.1, h3.2]
  have hrat : ∀ k : ℕ, lo ≤ k → k ≤ hi → |Real.log (1 + v3TildeRhoInt n (p n) (k + 1)) - Real.log (1 + v3TildeRhoInt n (p n) k)| ≤
      1000 * v3L n ^ 4 / n := by
    intro k h1 h2
    obtain ⟨hk0, _, hks⟩ := hband k h1 (by omega)
    obtain ⟨_, _, hks'⟩ := hband (k + 1) (by omega) (by omega)
    obtain ⟨g1, _, g3⟩ := hrem k (hks.trans (by norm_num))
    obtain ⟨g1', _, _⟩ := hrem (k + 1) (hks'.trans (by norm_num))
    exact (v3_log_one_add_lipschitz g1' g1).trans (g3 (hks'.trans (by norm_num)))
  have hsmallterm : ∀ y : ℝ, |y| ≤ Real.sqrt n → ∀ d : ℝ, |d| ≤ 1000 * v3L n ^ 4 / n → |y * d| ≤ 1 := by
    intro y hy d hd
    rw [abs_mul]
    refine (mul_le_mul hy hd (abs_nonneg _) hsqpos.le).trans ?_
    rw [← mul_div_assoc, div_le_one hn]
    have h1 := mul_le_mul_of_nonneg_left (show 1000 * v3L n ^ 4 ≤ Real.sqrt n by linarith only [hsqbig, hpow 4 8 (by norm_num), hpow1 8]) hsqpos.le
    rwa [hss] at h1
  have hTstep : ∀ k : ℕ, lo ≤ k → k ≤ hi → (1 - ε / 2) * D ≤ v3TiltedPot n (p n) (k + 1) - v3TiltedPot n (p n) k ∧
      v3TiltedPot n (p n) (k + 1) - v3TiltedPot n (p n) k ≤ (1 + ε / 2) * D := by
    intro k h1 h2
    have h3 := hstepS (a - 1) (Or.inr rfl) k h1 h2
    have h4 := abs_le.mp (hsmallterm μ (by rw [abs_of_pos hmu]; exact hμs) _ (hrat k h1 h2))
    have e : v3TiltedPot n (p n) (k + 1) - v3TiltedPot n (p n) k = v3SInt (a - 1) q n (k + 1) - v3SInt (a - 1) q n k +
        μ * (Real.log (1 + v3TildeRhoInt n (p n) (k + 1)) - Real.log (1 + v3TildeRhoInt n (p n) k)) := by
      unfold v3TiltedPot; ring
    rw [e]
    constructor <;> linarith only [h3.1, h3.2, h4.1, h4.2, hDε]
  -- margins at the ends
  have hs100 : 100 ≤ s₀ := by nlinarith only [hs1, hL4]
  have hLsmall : 2 * Real.log (v3L n) / v3L n ≤ 1 / 10 := by
    rw [div_le_iff₀ hL]
    have h1 : Real.log (v3L n) ≤ v3L n / 100 := by
      have h2 : Real.log (v3L n) = 2 * Real.log (Real.sqrt (v3L n)) := by rw [Real.log_sqrt hL.le]; ring
      have hr0 : 0 < Real.sqrt (v3L n) := Real.sqrt_pos.mpr hL
      have h3 := Real.log_le_sub_one_of_pos hr0
      have h4 : Real.sqrt (v3L n) * Real.sqrt (v3L n) = v3L n := Real.mul_self_sqrt hL.le
      have h5 : 200 ≤ Real.sqrt (v3L n) := Real.le_sqrt_of_sq_le (by linarith only [hL6])
      have h6 := mul_le_mul_of_nonneg_right h5 hr0.le
      linarith only [h2, h3, h4, h6]
    linarith only [h1, hL]
  have hz4' := abs_le.mp (hz4.trans hLsmall)
  have hlo0 : 0 < lo := (hband lo le_rfl (by omega)).1
  have hlo0' : (0 : ℝ) < lo := by exact_mod_cast hlo0
  have hz0 : 0 < z₀ := lt_of_lt_of_le hlo0' hz1
  have hzn : n / z₀ * z₀ = n := div_mul_cancel₀ _ hz0.ne'
  set gap := (n : ℝ) / (8 * v3L n ^ 4) with hgap
  have hs4 : 0 < (s₀ + 1) * (s₀ + 1) := by positivity
  have hsLL : 2 * ((s₀ + 1) * (s₀ + 1)) ≤ 16 * v3L n ^ 4 * (9 / 10) := by
    have h1 : s₀ + 1 ≤ 21 / 10 * v3L n ^ 2 := by linarith only [hs2, hpow 1 2 (by norm_num), pow_one (v3L n), hL6]
    have h2 := mul_le_mul h1 h1 (by linarith only [hs100]) (by positivity)
    linarith only [h2, show 21 / 10 * v3L n ^ 2 * (21 / 10 * v3L n ^ 2) = 441 / 100 * v3L n ^ 4 by ring, hpow1 4]
  have hgapmain : (n : ℝ) * (9 / 10) / ((s₀ + 1) * (s₀ + 1)) ≥ gap := by
    rw [ge_iff_le, hgap, div_le_div_iff₀ (by positivity) hs4]
    have h1 := mul_le_mul_of_nonneg_left hsLL hn.le
    linarith only [h1]
  have hg1 : gap ≤ z₀ - lo := by
    refine le_trans hgapmain ?_
    have h1 : (n : ℝ) / (s₀ + 1 / 10) ≤ z₀ := by
      rw [div_le_iff₀ (by linarith only [hs100])]
      have := mul_le_mul_of_nonneg_right hz4'.2 hz0.le
      linarith only [this, hzn]
    have h2 : (n : ℝ) / (s₀ + 1 / 10) - n / (s₀ + 1) = n * (9 / 10) / ((s₀ + 1 / 10) * (s₀ + 1)) := by
      have h3 : s₀ + 1 / 10 ≠ 0 := by linarith only [hs100]
      have h4 : s₀ + 1 ≠ 0 := by linarith only [hs100]
      field_simp; ring
    have h3 : (n : ℝ) * (9 / 10) / ((s₀ + 1) * (s₀ + 1)) ≤ n * (9 / 10) / ((s₀ + 1 / 10) * (s₀ + 1)) := by
      refine div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith only [hs100]) (by linarith only [hs100])) ?_
      exact mul_le_mul_of_nonneg_right (by linarith only) (by linarith only [hs100])
    linarith only [h1, h2, h3, hlo]
  have hg2 : gap ≤ hi - z₀ := by
    refine le_trans hgapmain ?_
    have h1 : z₀ ≤ (n : ℝ) / (s₀ - 1 / 10) := by
      rw [le_div_iff₀ (by linarith only [hs100])]
      have := mul_le_mul_of_nonneg_right hz4'.1 hz0.le
      linarith only [this, hzn]
    have h2 : (n : ℝ) / (s₀ - 1) - n / (s₀ - 1 / 10) = n * (9 / 10) / ((s₀ - 1) * (s₀ - 1 / 10)) := by
      have h3 : s₀ - 1 / 10 ≠ 0 := by linarith only [hs100]
      have h4 : s₀ - 1 ≠ 0 := by linarith only [hs100]
      rw [div_sub_div _ _ h4 h3]; congr 1; ring
    have h3 : (n : ℝ) * (9 / 10) / ((s₀ + 1) * (s₀ + 1)) ≤ n * (9 / 10) / ((s₀ - 1) * (s₀ - 1 / 10)) := by
      refine div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith only [hs100]) (by linarith only [hs100])) ?_
      exact mul_le_mul (by linarith only) (by linarith only) (by linarith only [hs100]) (by linarith only [hs100])
    linarith only [h1, h2, h3, hhi]
  have hDgap : 4 * T + 10 ≤ (1 - ε / 4) * D * gap := by
    have h1 : v3L n ^ 3 / 8 ≤ (1 - ε / 4) * D := by
      have h2 := mul_le_mul_of_nonneg_right (show ε / 4 ≤ 1 / 2 by linarith only [hε1]) hD0.le
      linarith only [h2, hD1]
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ gap by positivity)
    have h3 : v3L n ^ 3 / 8 * gap = n / v3L n / 64 := by rw [hgap]; field_simp; norm_num
    rw [h3] at h2
    refine le_trans ?_ h2
    have h4 := mul_le_mul_of_nonneg_right (hpow1 4) hT0.le
    have h5 : 1 ≤ T := by
      have : 0 < Real.exp (29 + 3 / 5 * v3L n) := Real.exp_pos _
      have h6 := mul_le_mul_of_nonneg_left (show 1 ≤ Real.sqrt n by linarith only [hsqbig, hpow1 8]) hL.le
      rw [hT]; linarith only [this, h6, hL6]
    linarith only [hTn, h4, h5]
  have hslU := fun {x y : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ y) (h3 : y ≤ (hi : ℝ)) =>
    v3Pwl_slope_bounds (v3UncondPot n (p n)) (a := lo) (b := hi) (fun k hk hk' => hU k hk hk'.le) h1 h2 h3
  have hUlo : v3UncondPot n (p n) lo ≤ -(4 * T + 10) := by
    have h1 := (hslU le_rfl hz1 hz2).1
    rw [hz3, v3Pwl_nat] at h1
    have h2 := mul_le_mul_of_nonneg_left hg1 (show 0 ≤ (1 - ε / 4) * D by
      exact mul_nonneg (by linarith only [hε1]) hD0.le)
    linarith only [h1, h2, hDgap]
  have hUhi : 4 * T + 10 ≤ v3UncondPot n (p n) hi := by
    have h1 := (hslU hz1 hz2 le_rfl).1
    rw [hz3, v3Pwl_nat] at h1
    have h2 := mul_le_mul_of_nonneg_left hg2 (show 0 ≤ (1 - ε / 4) * D by
      exact mul_nonneg (by linarith only [hε1]) hD0.le)
    linarith only [h1, h2, hDgap]
  have hTlo : v3TiltedPot n (p n) lo ≤ -(3 * T + 10) := by
    have h1 := abs_le.mp (hdiff lo le_rfl (by omega)); linarith only [h1.2, hUlo]
  have hThi : 3 * T + 10 ≤ v3TiltedPot n (p n) hi := by
    have h1 := abs_le.mp (hdiff hi (by omega) (by omega)); linarith only [h1.1, hUhi]
  have hposstep : ∀ k, lo ≤ k → k < hi → 0 < v3TiltedPot n (p n) (k + 1) - v3TiltedPot n (p n) k := by
    intro k h1 h2
    refine lt_of_lt_of_le (mul_pos ?_ hD0) (hTstep k h1 h2.le).1
    linarith only [hε1]
  have hcond : lo ≤ hi ∧ v3TiltedPot n (p n) lo ≤ 0 ∧ 0 ≤ v3TiltedPot n (p n) hi ∧
      ∀ k, lo ≤ k → k < hi → 0 < v3TiltedPot n (p n) (k + 1) - v3TiltedPot n (p n) k :=
    ⟨by omega, by linarith only [hTlo, hT0], by linarith only [hThi, hT0], hposstep⟩
  have hzspec : (lo : ℝ) ≤ v3ZCenter n (p n) ∧ v3ZCenter n (p n) ≤ hi ∧ v3Pwl (v3TiltedPot n (p n)) (v3ZCenter n (p n)) = 0 := by
    have h1 : v3ZCenter n (p n) = (exists_unique_v3Pwl_zero (v3TiltedPot n (p n)) hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose := by
      unfold v3ZCenter v3ZCenterIn
      exact dite_eq_left hcond
    rw [h1]
    exact (exists_unique_v3Pwl_zero (v3TiltedPot n (p n)) hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose_spec.1
  obtain ⟨hc1, hc2, hc3⟩ := hzspec
  set z := v3ZCenter n (p n)
  have hzp : 0 < z := lt_of_lt_of_le hlo0' hc1
  have hflo : lo ≤ ⌊z⌋₊ := Nat.le_floor hc1
  have hfhi : ⌊z⌋₊ ≤ hi := by
    have h1 := Nat.floor_le hzp.le
    exact_mod_cast h1.trans hc2
  have hUz : |v3Pwl (v3UncondPot n (p n)) z| ≤ T := by
    have h1 := v3_pwl_close hzp.le (hdiff _ hflo (by omega)) (hdiff _ (by omega) (by omega))
    rwa [hc3, zero_sub, abs_neg] at h1
  have hzz : |z - z₀| ≤ T := by
    have hD2 : 1 ≤ (1 - ε / 4) * D := by
      have h2 := mul_le_mul_of_nonneg_right (show ε / 4 ≤ 1 / 2 by linarith only [hε1]) hD0.le
      linarith only [h2, hD1, hpow1 3, hpow 1 3 (by norm_num), pow_one (v3L n), hL6]
    obtain ⟨u1, u2⟩ := abs_le.mp hUz
    rcases le_total z z₀ with hle | hle
    · have h1 := (hslU hc1 hle hz2).1
      rw [hz3] at h1
      have h2 := mul_le_mul_of_nonneg_right hD2 (sub_nonneg.mpr hle)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith only [h1, h2, u1]
    · have h1 := (hslU hz1 hle hc2).1
      rw [hz3] at h1
      have h2 := mul_le_mul_of_nonneg_right hD2 (sub_nonneg.mpr hle)
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith only [h1, h2, u2]
  have hlogL1 : 1 ≤ Real.log (v3L n) := by
    rw [Real.le_log_iff_exp_le hL]
    linarith only [Real.exp_one_lt_d9, hL4]
  have hloge : (n : ℝ) ≤ 3 * v3L n ^ 2 * lo := by
    obtain ⟨_, _, h1⟩ := hband lo le_rfl (by omega)
    have h2 := (abs_le.mp h1).2
    have h3 : (n : ℝ) / lo ≤ 3 * v3L n ^ 2 := by linarith only [h2, hs2, hpow 1 2 (by norm_num), pow_one (v3L n), hL6]
    rwa [div_le_iff₀ hlo0'] at h3
  have hzloc : |(n : ℝ) / z - s₀| ≤ 3 * Real.log (v3L n) / v3L n := by
    have h1 : |(n : ℝ) / z - n / z₀| ≤ Real.log (v3L n) / v3L n := by
      have h2 : (n : ℝ) / z - n / z₀ = n * (z₀ - z) / (z * z₀) := by field_simp
      rw [h2, abs_div, abs_mul, abs_of_pos hn, abs_of_pos (mul_pos hzp hz0), abs_sub_comm]
      rw [div_le_div_iff₀ (mul_pos hzp hz0) hL]
      have h3 : (lo : ℝ) * lo ≤ z * z₀ := mul_le_mul hc1 hz1 hlo0'.le hzp.le
      have h4 : (n : ℝ) * n ≤ 9 * v3L n ^ 4 * (z * z₀) := by
        have h5 := mul_le_mul hloge hloge hn.le (by positivity)
        have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 9 * v3L n ^ 4 by positivity)
        linarith only [h5, h6]
      have h5 : (n : ℝ) * |z - z₀| * v3L n ≤ n * T * v3L n := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzz hn.le) hL.le
      have h6 : 10 ^ 4 * v3L n ^ 4 * (T * v3L n) ≤ n := by
        have := mul_le_mul_of_nonneg_right hTn hL.le
        rw [div_mul_cancel₀ _ hL.ne'] at this
        linarith only [this]
      have h7 := mul_le_mul_of_nonneg_left h6 hn.le
      have h8 : v3L n ^ 4 * (n * T * v3L n) ≤ v3L n ^ 4 * (z * z₀) := by
        have h9 : 0 ≤ v3L n ^ 4 * (z * z₀) := by positivity
        linarith only [h7, h4, h9]
      have h9 := le_of_mul_le_mul_left h8 (by positivity)
      have h10 := mul_le_mul_of_nonneg_right hlogL1 (mul_pos hzp hz0).le
      linarith only [h5, h9, h10]
    have h2 := abs_sub_le ((n : ℝ) / z) (n / z₀) s₀
    have h3 : 3 * Real.log (v3L n) / v3L n = Real.log (v3L n) / v3L n + 2 * Real.log (v3L n) / v3L n := by ring
    rw [h3]; linarith only [h1, h2, hz4]
  -- the family potential
  have hlin : ∀ F : Finset (Finset (Fin n)), (F.card : ℝ) ≤ Real.sqrt n / v3L n ^ 3 → ∀ k : ℕ, lo ≤ k → k ≤ hi + 1 →
      |v3FamPot n (p n) F k - v3TiltedPot n (p n) k - ((F.card : ℝ) - μ) * Real.log (1 + v3TildeRhoInt n (p n) k)| ≤ ε := by
    intro F hF k h1 h2
    obtain ⟨hk0, hkn, hks⟩ := hband k h1 h2
    obtain ⟨g1, g2, _⟩ := hrem k (hks.trans (by norm_num))
    set I := F.card
    set C := 2000 * v3L n ^ 4 / n with hC
    have hC0 : 0 ≤ C := by positivity
    have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
    have hIs : (I : ℝ) ≤ Real.sqrt n := hF.trans (div_le_self hsqpos.le (hpow1 3))
    have hCI : C * ((I : ℝ) + (I : ℝ) ^ 2) ≤ ε / 8 := by
      have h3 : (I : ℝ) ^ 2 ≤ n / v3L n ^ 6 := by
        refine (pow_le_pow_left₀ hI0 hF 2).trans_eq ?_
        rw [div_pow, Real.sq_sqrt hn.le]; ring
      have h4 : (I : ℝ) ≤ n / v3L n ^ 6 := by
        refine hIs.trans ?_
        rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left (show v3L n ^ 6 ≤ Real.sqrt n by linarith only [hsqbig, hpow 6 8 (by norm_num), hpow1 8]) hsqpos.le
        rwa [hss] at this
      refine (mul_le_mul_of_nonneg_left (add_le_add h4 h3) hC0).trans ?_
      have h5 : C * (n / v3L n ^ 6 + n / v3L n ^ 6) = 4000 / v3L n ^ 2 := by rw [hC]; field_simp; norm_num
      rw [h5, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h6 := mul_le_mul_of_nonneg_left (hpow 1 2 (by norm_num)) hε.le
      rw [pow_one] at h6
      linarith only [h6, hLε]
    have herr := v3_removal_sum (f := v3Residual n (p n) k) (x := Real.log (v3TildeRhoInt n (p n) k)) (C := C) (I := I)
      (fun r hr => g2 r ((show (r : ℝ) ≤ I by exact_mod_cast hr.le).trans hIs))
    have hb := v3_binomial_remainder F (v3Residual n (p n) k) g1 hC0 (hCI.trans (by linarith only [hε1])) herr
    dsimp only at hb
    set t := v3TildeRhoInt n (p n) k / (1 + v3TildeRhoInt n (p n) k)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only)
    have hfin : 2 * C * (2 * I * t + (I * t) ^ 2) ≤ ε := by
      have h3 : (I : ℝ) * t ≤ I := mul_le_of_le_one_right hI0 ht1
      have h4 := pow_le_pow_left₀ (by positivity) h3 2
      have h5 := mul_le_mul_of_nonneg_left (show 2 * (I : ℝ) * t + (I * t) ^ 2 ≤ 2 * (I + (I : ℝ) ^ 2) by linarith only [h3, h4, sq_nonneg (I : ℝ)]) (show 0 ≤ 2 * C by positivity)
      linarith only [h5, hCI, hε]
    have hres0 : v3Residual n (p n) k 0 = v3SInt (a - 1) q n k := by unfold v3Residual; simp [ha, q]
    rw [hres0] at hb
    have e : v3FamPot n (p n) F k - v3TiltedPot n (p n) k - ((I : ℝ) - μ) * Real.log (1 + v3TildeRhoInt n (p n) k) =
        Real.log (∑ S ∈ F.powerset, Real.exp (v3Residual n (p n) k S.card)) - v3SInt (a - 1) q n k - I * Real.log (1 + v3TildeRhoInt n (p n) k) := by
      unfold v3FamPot v3TiltedPot; ring
    rw [e]; exact hb.trans hfin
  have hIμ : ∀ F : Finset (Finset (Fin n)), (F.card : ℝ) ≤ Real.sqrt n / v3L n ^ 3 → |(F.card : ℝ) - μ| ≤ Real.sqrt n := by
    intro F hF
    have h1 : (F.card : ℝ) ≤ Real.sqrt n := hF.trans (div_le_self hsqpos.le (hpow1 3))
    rw [abs_le]; constructor <;> linarith only [h1, hμs, hmu, Nat.cast_nonneg (α := ℝ) F.card, hsqpos]
  refine { lt := hlt, band := fun k h1 h2 => ⟨(hband k h1 h2).1, (hband k h1 h2).2.2⟩,
           stepU := fun k h1 h2 => ?_, z0 := ⟨hz1, hz2, hz3, hz4⟩, step := fun k h1 h2 => ?_,
           z := ⟨hc1, hc2, hc3, hzloc⟩, lin := hlin, famStep := fun F hF k h1 h2 => ?_, famEnds := fun F hF => ?_ }
  · have h3 := hU k h1 h2
    have h4 := mul_pos hε hD0
    constructor <;> linarith only [h3.1, h3.2, h4]
  · have h3 := hTstep k h1 h2
    have h4 := mul_pos hε hD0
    constructor <;> linarith only [h3.1, h3.2, h4]
  · have h3 := hTstep k h1 h2
    have h4 := abs_le.mp (hsmallterm _ (hIμ F hF) _ (hrat k h1 h2))
    have h5 := abs_le.mp (hlin F hF k h1 (by omega))
    have h6 := abs_le.mp (hlin F hF (k + 1) (by omega) (by omega))
    constructor <;> linarith only [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, hDε, hε1]
  · have hb : ∀ k : ℕ, lo ≤ k → k ≤ hi + 1 → |((F.card : ℝ) - μ) * Real.log (1 + v3TildeRhoInt n (p n) k)| ≤ T := by
      intro k h1 h2
      obtain ⟨hk0, hkn, hks⟩ := hband k h1 h2
      obtain ⟨r1, r2, _⟩ := hρ k hk0 hkn (hks.trans (by norm_num))
      rw [abs_mul, abs_of_nonneg r1]
      have h3 := mul_le_mul (hIμ F hF) r2 r1 hsqpos.le
      rw [hT]; linarith only [h3, Real.exp_pos (29 + 3 / 5 * v3L n)]
    have h1 := abs_le.mp (hlin F hF lo le_rfl (by omega))
    have h2 := abs_le.mp (hb lo le_rfl (by omega))
    have h3 := abs_le.mp (hlin F hF hi (by omega) (by omega))
    have h4 := abs_le.mp (hb hi (by omega) (by omega))
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, hTlo, hThi, hT0, hε1]

end ChiGnpE2E
