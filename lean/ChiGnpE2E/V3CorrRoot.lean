module

public import ChiGnpE2E.V3CorrLoc
public import ChiGnpE2E.V3CorrPlus
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic

/-!
# The Centre `z_n` at Real Parameters (`V3CorrRoot`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The paper defines `z_n` as the zero of `z ↦ E_p[𝔉_z]` for **real** `z`, where the saddle weights contain
Gamma functions and only nonempty classes are allowed. `V3CorrCentre` uses instead the piecewise linear
interpolation of the integer mean. This module treats the paper's function:
* `SPlusR`, `FpR`: the potential and the matching sum at a real number of classes;
* `FpR_nat`: at integers `FpR` is the sum `Fp`;
* `FpR_slope`: `𝔉_y - 𝔉_x = (y - x)(1 + O(1/L)) D` for every graph and all real `x < y` in the band. Each
  log weight is concave in `z`, so its secants are controlled by the unit steps at integers;
* `RG.zStar_spec`: `E_p[𝔉_z]` has exactly one zero `zStar` in the band, and it is within `2` of `center`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: The potential at a real number of classes -/

/-- `S₊(v, j) = log v! - log Γ(j + 1) + inf_{ν > 0} (j log Z₊(ν) - v log ν)` for real `j`. -/
noncomputable def SPlusR (A : ℕ) (q : ℝ) (v : ℕ) (j : ℝ) : ℝ :=
  Real.log (v.factorial : ℝ) - Real.log (Real.Gamma (j + 1))
    + ⨅ ν : Set.Ioi (0 : ℝ), (j * Real.log (tiltedZp A ν q) - v * Real.log ν)

theorem plus_bdd {A : ℕ} (q : ℝ) {v : ℕ} {j : ℝ} (hj : 0 < j) (h1 : 1 < (v : ℝ) / j) (h2 : (v : ℝ) / j < A) :
    BddBelow (Set.range fun ν : Set.Ioi (0 : ℝ) => j * Real.log (tiltedZp A ν q) - v * Real.log ν) ∧
      ⨅ ν : Set.Ioi (0 : ℝ), (j * Real.log (tiltedZp A ν q) - v * Real.log ν)
        = j * Real.log (tiltedZp A (plusNu A q ((v : ℝ) / j)) q) - v * Real.log (plusNu A q ((v : ℝ) / j)) := by
  have hA : 1 ≤ A := by
    have : (1 : ℝ) < A := h1.trans h2
    exact_mod_cast this.le
  obtain ⟨p1, p2⟩ := plusNu_spec q h1 h2
  have hmin : ∀ ν : Set.Ioi (0 : ℝ), j * Real.log (tiltedZp A (plusNu A q ((v : ℝ) / j)) q)
      - v * Real.log (plusNu A q ((v : ℝ) / j)) ≤ j * Real.log (tiltedZp A ν q) - v * Real.log ν :=
    fun ν => plus_min hA q hj p1 ν.2 p2
  have hb : BddBelow (Set.range fun ν : Set.Ioi (0 : ℝ) => j * Real.log (tiltedZp A ν q) - v * Real.log ν) :=
    ⟨_, by rintro _ ⟨ν, rfl⟩; exact hmin ν⟩
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  exact ⟨hb, le_antisymm (ciInf_le hb ⟨_, p1⟩) (le_ciInf hmin)⟩

/-- At integers the real potential is the potential of the paper. -/
theorem SPlusR_nat {A v l : ℕ} (q : ℝ) (hl : 0 < l) (h1 : 1 < (v : ℝ) / l) (h2 : (v : ℝ) / l < A) :
    SPlusR A q v (l : ℝ) = SPlus A q v l := by
  unfold SPlusR SPlus
  rw [(plus_bdd q (by exact_mod_cast hl) h1 h2).2, Real.Gamma_nat_eq_factorial]

/-- The admissible numbers of classes for `v` vertices. -/
def AdmJ (A v : ℕ) (j : ℝ) : Prop := 0 < j ∧ 1 < (v : ℝ) / j ∧ (v : ℝ) / j < A

theorem AdmJ.between {A v : ℕ} {a b j : ℝ} (ha : AdmJ A v a) (hb : AdmJ A v b) (h1 : a ≤ j) (h2 : j ≤ b) :
    AdmJ A v j := by
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  have hj : 0 < j := by linarith
  refine ⟨hj, b2.trans_le ?_, lt_of_le_of_lt ?_ a3⟩
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hj h2
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) a1 h1

/-- The potential is concave in the number of classes. -/
theorem SPlusR_concave {A v : ℕ} (q : ℝ) {a b : ℝ} (ha : AdmJ A v a) (hb : AdmJ A v b) :
    ConcaveOn ℝ (Set.Icc a b) (SPlusR A q v) := by
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  refine ⟨convex_Icc a b, fun x hx y hy s t hs ht hst => ?_⟩
  obtain ⟨x0, x1, x2⟩ := ha.between hb hx.1 hx.2
  obtain ⟨y0, y1, y2⟩ := ha.between hb hy.1 hy.2
  simp only [smul_eq_mul]
  have hG := Real.convexOn_log_Gamma.2 (show x + 1 ∈ Set.Ioi (0 : ℝ) from by simp only [Set.mem_Ioi]; linarith)
    (show y + 1 ∈ Set.Ioi (0 : ℝ) from by simp only [Set.mem_Ioi]; linarith) hs ht hst
  simp only [smul_eq_mul, Function.comp] at hG
  have e1 : s * (x + 1) + t * (y + 1) = s * x + t * y + 1 := by linear_combination hst
  rw [e1] at hG
  have hbx := (plus_bdd q x0 x1 x2).1
  have hby := (plus_bdd q y0 y1 y2).1
  have hI : s * (⨅ ν : Set.Ioi (0 : ℝ), (x * Real.log (tiltedZp A ν q) - v * Real.log ν))
      + t * (⨅ ν : Set.Ioi (0 : ℝ), (y * Real.log (tiltedZp A ν q) - v * Real.log ν))
      ≤ ⨅ ν : Set.Ioi (0 : ℝ), ((s * x + t * y) * Real.log (tiltedZp A ν q) - v * Real.log ν) := by
    refine le_ciInf fun ν => ?_
    have i1 := mul_le_mul_of_nonneg_left (ciInf_le hbx ν) hs
    have i2 := mul_le_mul_of_nonneg_left (ciInf_le hby ν) ht
    refine (add_le_add i1 i2).trans (le_of_eq ?_)
    linear_combination (-((v : ℝ) * Real.log ν)) * hst
  unfold SPlusR
  have e2 : Real.log (v.factorial : ℝ) = s * Real.log (v.factorial : ℝ) + t * Real.log (v.factorial : ℝ) := by
    linear_combination (-(Real.log (v.factorial : ℝ))) * hst
  linarith

/-- Secants of a concave function decrease. -/
theorem secant_le {f : ℝ → ℝ} {I : Set ℝ} (hf : ConcaveOn ℝ I f) {a b x y : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hx : x ∈ I) (hy : y ∈ I) (hab : a < b) (hbx : b ≤ x) (hxy : x < y) :
    (f y - f x) / (y - x) ≤ (f b - f a) / (b - a) := by
  rcases eq_or_lt_of_le hbx with rfl | hlt
  · exact hf.slope_anti_adjacent ha hy hab hxy
  · exact (hf.slope_anti_adjacent hb hy hlt hxy).trans (hf.slope_anti_adjacent ha hx hab hlt)

/-! ### Part 2: The matching sum at real `z` -/

/-- **`𝔉_z(G)` for real `z`** (nonempty classes, cutoff `m_*`). -/
noncomputable def FpR (n : ℕ) (p z : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  Real.log (flZ (mStar n p) (fun M => Real.exp (SPlusR (cap n p) (v3q p) (n - (matchingVerts M).card) (z - M.card)))
    (avail n p G))

namespace SZ

variable {n k : ℕ} {p : ℝ}

theorem adm (S : SZ n k p) {M : Finset (Finset (Fin n))}
    (hM : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p))) :
    AdmJ (cap n p) (n - (matchingVerts M).card) ((k : ℝ) - M.card) ∧ M.card < k ∧
      ((k - M.card : ℕ) : ℝ) = (k : ℝ) - M.card := by
  have hM' : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) := by
    rw [mem_matchingsIn_iff] at hM ⊢; exact ⟨hM.1, hM.2.1, by omega⟩
  have Fa := S.mfacts hM'
  have hsb := S.s0_big
  have hs := S.s_bounds
  have hlt : M.card < k := by have := Fa.tle; omega
  have e : ((k - M.card : ℕ) : ℝ) = (k : ℝ) - M.card := Nat.cast_sub hlt.le
  refine ⟨?_, hlt, e⟩
  rw [← e]
  refine ⟨by exact_mod_cast (show 0 < k - M.card by omega), by linarith [Fa.lo], S.mean_lt_cap Fa.hi⟩

theorem pot_nat (S : SZ n k p) {M : Finset (Finset (Fin n))}
    (hM : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p))) :
    Real.exp (SPlusR (cap n p) (v3q p) (n - (matchingVerts M).card) ((k : ℝ) - M.card)) = wtp n k p M := by
  obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := S.adm hM
  unfold wtp
  rw [← a5] at a1 a2 a3 ⊢
  rw [SPlusR_nat _ (by omega) a2 a3]

theorem avail_sub {G : SimpleGraph (Fin n)} {M : Finset (Finset (Fin n))}
    (hM : M ∈ matchingsIn (mStar n p) (avail n p G)) : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)) :=
  matchingsIn_mono_fl (Finset.filter_subset _ _) hM

/-- At integers `FpR` is the matching sum `Fp` of `V3CorrPlus`. -/
theorem FpR_nat (S : SZ n k p) (G : SimpleGraph (Fin n)) : FpR n p (k : ℝ) G = Fp n k p G := by
  unfold FpR Fp flZ
  congr 1
  exact Finset.sum_congr rfl fun M hM => S.pot_nat (avail_sub hM)

/-- The unit step of the potential of a matching. -/
theorem pot_step (S : SZ n k p) (S' : SZ n (k + 1) p) {M : Finset (Finset (Fin n))}
    (hM : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p))) :
    |SPlusR (cap n p) (v3q p) (n - (matchingVerts M).card) (((k + 1 : ℕ) : ℝ) - M.card)
      - SPlusR (cap n p) (v3q p) (n - (matchingVerts M).card) ((k : ℝ) - M.card) - v3D n p|
      ≤ 10 * v3S0 n p + 1 := by
  obtain ⟨h1, h2⟩ := S.wt_step S' hM
  obtain ⟨b1, b2⟩ := S.wt_bridge hM
  obtain ⟨c1, c2⟩ := S'.wt_bridge hM
  have hw := wt_pos n k p M
  have hw' := wt_pos n (k + 1) p M
  have hp : 0 < wtp n k p M := Real.exp_pos _
  have hp' : 0 < wtp n (k + 1) p M := Real.exp_pos _
  have e1 := congrArg Real.log (S.pot_nat hM)
  have e2 := congrArg Real.log (S'.pot_nat hM)
  rw [Real.log_exp] at e1 e2
  rw [e1, e2]
  have hE : Real.exp (-v3L n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [S.L_pos])
  have l1 := Real.log_le_log (by positivity) h1
  have l2 := Real.log_le_log hw' h2
  have l3 := Real.log_le_log hp b1
  have l4 := Real.log_le_log hw b2
  have l5 := Real.log_le_log hp' c1
  have l6 := Real.log_le_log hw' c2
  rw [Real.log_mul (Real.exp_pos _).ne' hw.ne', Real.log_exp] at l1 l2
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at l4
  rw [Real.log_mul (Real.exp_pos _).ne' hp'.ne', Real.log_exp] at l6
  rw [abs_le]; constructor <;> linarith

/-- `10 s₀ + 1 ≤ (12 / L) D`. -/
theorem step_err (S : SZ n k p) : 10 * v3S0 n p + 1 ≤ 12 / v3L n * v3D n p := by
  have h1 := S.slope_err
  have hL := S.L_pos
  have h2 : (1 : ℝ) ≤ 1 / v3L n * v3D n p := by
    have h3 := S.s0_big
    have h4 : 1 ≤ 10 * v3S0 n p / 11 := by linarith
    have h5 : 11 / v3L n * v3D n p = 11 * (1 / v3L n * v3D n p) := by ring
    linarith
  have h6 : 12 / v3L n * v3D n p = 11 / v3L n * v3D n p + 1 / v3L n * v3D n p := by ring
  linarith

end SZ

/-- **Slope at real parameters**, for every graph. The integers `i < i + 1 ≤ x` and `y ≤ l < l + 1` lie in the
range of the saddle estimates. -/
theorem FpR_slope {n i l : ℕ} {p x y : ℝ} (S1 : SZ n i p) (S2 : SZ n (i + 1) p) (S3 : SZ n l p)
    (S4 : SZ n (l + 1) p) (h1 : ((i + 1 : ℕ) : ℝ) ≤ x) (hxy : x < y) (h2 : y ≤ l) (G : SimpleGraph (Fin n)) :
    |FpR n p y G - FpR n p x G - (y - x) * v3D n p| ≤ (y - x) * (12 / v3L n * v3D n p) := by
  have hD0 : 0 < y - x := by linarith
  have herr := S1.step_err
  set e := 12 / v3L n * v3D n p with he
  have hil : ((i : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by push_cast at h1 ⊢; linarith
  have key : ∀ M ∈ matchingsIn (mStar n p) (avail n p G),
      |SPlusR (cap n p) (v3q p) (n - (matchingVerts M).card) (y - M.card)
        - SPlusR (cap n p) (v3q p) (n - (matchingVerts M).card) (x - M.card) - (y - x) * v3D n p|
        ≤ (y - x) * e := by
    intro M hM
    have hM' := SZ.avail_sub hM
    have a1 := (S1.adm hM').1
    have a4 := (S4.adm hM').1
    have hc := SPlusR_concave (v3q p) a1 a4
    have s1 := S1.pot_step S2 hM'
    have s2 := S3.pot_step S4 hM'
    set f := SPlusR (cap n p) (v3q p) (n - (matchingVerts M).card)
    push_cast at h1 a4 hc s1 s2
    have m1 : (i : ℝ) - M.card ∈ Set.Icc ((i : ℝ) - M.card) ((l : ℝ) + 1 - M.card) := ⟨le_rfl, by linarith⟩
    have m2 : (i : ℝ) + 1 - M.card ∈ Set.Icc ((i : ℝ) - M.card) ((l : ℝ) + 1 - M.card) := ⟨by linarith, by linarith⟩
    have m3 : x - M.card ∈ Set.Icc ((i : ℝ) - M.card) ((l : ℝ) + 1 - M.card) := ⟨by linarith, by linarith⟩
    have m4 : y - M.card ∈ Set.Icc ((i : ℝ) - M.card) ((l : ℝ) + 1 - M.card) := ⟨by linarith, by linarith⟩
    have m5 : (l : ℝ) - M.card ∈ Set.Icc ((i : ℝ) - M.card) ((l : ℝ) + 1 - M.card) := ⟨by linarith, by linarith⟩
    have m6 : (l : ℝ) + 1 - M.card ∈ Set.Icc ((i : ℝ) - M.card) ((l : ℝ) + 1 - M.card) := ⟨by linarith, le_rfl⟩
    have u1 := secant_le hc m1 m2 m3 m4 (by linarith) (by linarith) (by linarith)
    have u2 := secant_le hc m3 m4 m5 m6 (by linarith) (by linarith) (by linarith)
    have d1 : (i : ℝ) + 1 - M.card - ((i : ℝ) - M.card) = 1 := by ring
    have d2 : (l : ℝ) + 1 - M.card - ((l : ℝ) - M.card) = 1 := by ring
    have d3 : y - M.card - (x - M.card) = y - x := by ring
    rw [d1, d3, div_one, div_le_iff₀ hD0] at u1
    rw [d2, d3, div_one, le_div_iff₀ hD0] at u2
    obtain ⟨t1, t2⟩ := abs_le.mp s1
    obtain ⟨t3, t4⟩ := abs_le.mp s2
    have v1 := mul_le_mul_of_nonneg_right (show f ((i : ℝ) + 1 - M.card) - f ((i : ℝ) - M.card) ≤ v3D n p + e by
      linarith) hD0.le
    have v2 := mul_le_mul_of_nonneg_right (show v3D n p - e ≤ f ((l : ℝ) + 1 - M.card) - f ((l : ℝ) - M.card) by
      linarith) hD0.le
    rw [abs_le]; constructor <;> linarith
  have px : ∀ z : ℝ, 0 < flZ (mStar n p) (fun M => Real.exp (SPlusR (cap n p) (v3q p) (n - (matchingVerts M).card)
      (z - M.card))) (avail n p G) := fun z => flZ_pos (fun M => Real.exp_pos _) _
  have lo : Real.exp ((y - x) * v3D n p - (y - x) * e)
      * flZ (mStar n p) (fun M => Real.exp (SPlusR (cap n p) (v3q p) (n - (matchingVerts M).card) (x - M.card)))
        (avail n p G)
      ≤ flZ (mStar n p) (fun M => Real.exp (SPlusR (cap n p) (v3q p) (n - (matchingVerts M).card) (y - M.card)))
        (avail n p G) := by
    unfold flZ; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun M hM => ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (key M hM)).1])
  have hi : flZ (mStar n p) (fun M => Real.exp (SPlusR (cap n p) (v3q p) (n - (matchingVerts M).card) (y - M.card)))
        (avail n p G)
      ≤ Real.exp ((y - x) * v3D n p + (y - x) * e)
        * flZ (mStar n p) (fun M => Real.exp (SPlusR (cap n p) (v3q p) (n - (matchingVerts M).card) (x - M.card)))
          (avail n p G) := by
    unfold flZ; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun M hM => ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (key M hM)).2])
  have l1 := Real.log_le_log (mul_pos (Real.exp_pos _) (px x)) lo
  have l2 := Real.log_le_log (px y) hi
  rw [Real.log_mul (Real.exp_pos _).ne' (px x).ne', Real.log_exp] at l1 l2
  unfold FpR
  rw [abs_le]; constructor <;> linarith

/-! ### Part 3: The root -/

/-- **The centre `z_n` of the paper**: the zero in the band of `z ↦ E_p[𝔉_z]` at real `z`. -/
noncomputable def zStar (n : ℕ) (p : ℝ) : ℝ :=
  if h : ∃ z : ℝ, 0 < z ∧ |(n : ℝ) / z - v3S0 n p| ≤ 3000 * Real.log (v3L n) / v3L n ∧
      gnpExp n p (FpR n p z) = 0
  then h.choose else 0

namespace RG

variable {n : ℕ} {p : ℝ}

/-- The mean between two real points near a point of the band. -/
theorem mean_real (R : RG 3000 n p) {c x y : ℝ} (hc : 0 < c)
    (hb : |(n : ℝ) / c - v3S0 n p| ≤ 3000 * Real.log (v3L n) / v3L n) (hx : c - 2 ≤ x) (hxy : x < y)
    (hyc : ∀ i : ℕ, x - 2 ≤ i → (i : ℝ) ≤ y + 2 → SZ n i p) :
    |gnpExp n p (FpR n p y) - gnpExp n p (FpR n p x) - (y - x) * v3D n p|
      ≤ (y - x) * (12 / v3L n * v3D n p) := by
  have hroom := R.two_le_room
  have hcr : (n : ℝ) / v3L n ^ 10 ≤ c := by
    have hL := R.hL
    have hL0 : 0 < v3L n := by linarith
    obtain ⟨s1, s2⟩ := R.s0
    have hbl := R.band_le
    have h1 := (abs_le.mp hb).2
    have h2 : (n : ℝ) / c ≤ v3L n ^ 10 := by
      calc (n : ℝ) / c ≤ 3 * v3L n ^ 2 := by nlinarith
        _ ≤ v3L n ^ 8 * v3L n ^ 2 := by
            gcongr
            calc (3 : ℝ) ≤ v3L n := by linarith
              _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)
        _ = _ := by ring
    rw [div_le_iff₀ hc] at h2
    rw [div_le_iff₀ (by positivity)]; linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have f1 := Nat.floor_le hx0
  have f2 := Nat.lt_floor_add_one x
  have hfx : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
  obtain ⟨i, hi⟩ : ∃ i, ⌊x⌋₊ = i + 1 := ⟨⌊x⌋₊ - 1, by omega⟩
  rw [hi] at f1 f2
  have g1 := Nat.le_ceil y
  have g2 := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
  push_cast at f1 f2
  have S1 := hyc i (by linarith) (by linarith)
  have S2 := hyc (i + 1) (by push_cast; linarith) (by push_cast; linarith)
  have S3 := hyc ⌈y⌉₊ (by linarith) (by linarith)
  have S4 := hyc (⌈y⌉₊ + 1) (by push_cast; linarith) (by push_cast; linarith)
  exact S1.gnpExp_slope fun G => FpR_slope S1 S2 S3 S4 (by push_cast; exact f1) hxy g1 G

/-- **Existence, uniqueness and position of the centre.** -/
theorem zStar_spec (R : RG 3000 n p) :
    0 < zStar n p ∧ |(n : ℝ) / zStar n p - v3S0 n p| ≤ 3000 * Real.log (v3L n) / v3L n ∧
      gnpExp n p (FpR n p (zStar n p)) = 0 ∧
      (∀ z : ℝ, 0 < z → |(n : ℝ) / z - v3S0 n p| ≤ 3000 * Real.log (v3L n) / v3L n →
        gnpExp n p (FpR n p z) = 0 → z = zStar n p) ∧
      |zStar n p - center 3000 n p| ≤ 2 ∧ (k0 n p : ℝ) ≤ zStar n p ∧ zStar n p ≤ k0 n p + 2 := by
  obtain ⟨c1, c2, c3, -⟩ := R.center_spec le_rfl
  have hroom := R.two_le_room
  have hL := R.hL
  have hL0 : 0 < v3L n := by linarith
  have hD := R.sz_k0.D_bounds.1
  set c := center 3000 n p with hc
  set i := k0 n p with hi
  have i1 : (i : ℝ) ≤ c := Nat.floor_le c1.le
  have i2 : c < i + 1 := Nat.lt_floor_add_one c
  have near : ∀ l : ℕ, c - 8 ≤ l → (l : ℝ) ≤ c + 8 → SZ n l p ∧ |(n : ℝ) / l - (n : ℝ) / c| ≤ 1 / v3L n ^ 2 := by
    intro l h1 h2
    have := R.sz_near c1 c2 (k := l) (by rw [abs_le]; constructor <;> linarith)
    exact ⟨this.1, this.2.1⟩
  have S0 := near i (by linarith) (by linarith)
  have S1 := near (i + 1) (by push_cast; linarith) (by push_cast; linarith)
  have S2 := near (i + 2) (by push_cast; linarith) (by push_cast; linarith)
  -- signs at the integers
  have hs1 := (S0.1.mean_slope S1.1).1
  have hs2 := (S1.1.mean_slope S2.1).1
  have hsm : 12 / v3L n * v3D n p ≤ 1 / 10 * v3D n p := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hsm' : 11 / v3L n * v3D n p ≤ 1 / 10 * v3D n p := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hsm
    exact div_le_div_of_nonneg_right (by norm_num) hL0.le
  set f : ℕ → ℝ := fun l => gnpExp n p (F n l p) with hf
  have hzero : f i + (c - i) * (f (i + 1) - f i) = 0 := c3
  have hfd : 9 / 10 * v3D n p ≤ f (i + 1) - f i := by have := (abs_le.mp hs1).1; linarith
  have hfi : f i ≤ 0 := by nlinarith
  have hfi1 : 0 < f (i + 1) := by nlinarith
  have hfi2 : 9 / 10 * v3D n p < f (i + 2) := by have := (abs_le.mp hs2).1; linarith
  -- the real mean at `i` and `i + 2`
  have hE1 : Real.exp (-v3L n) ≤ 1 / 10 := by
    have := Real.add_one_le_exp (v3L n)
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hg0 : gnpExp n p (FpR n p (i : ℝ)) ≤ 0 := by
    refine le_trans (gnpExp_mono R.hp0.le R.hp1.le fun G => ?_) hfi
    rw [S0.1.FpR_nat]; exact (S0.1.F_bridge G).1
  have hg2 : 0 < gnpExp n p (FpR n p ((i + 2 : ℕ) : ℝ)) := by
    have h1 : f (i + 2) - 1 / 10 ≤ gnpExp n p (FpR n p ((i + 2 : ℕ) : ℝ)) := by
      have h2 := gnpExp_mono R.hp0.le R.hp1.le (n := n) (p := p) (f := fun G => F n (i + 2) p G + (-(1 / 10)))
        (g := FpR n p ((i + 2 : ℕ) : ℝ)) fun G => by
          rw [S2.1.FpR_nat]; have := (S2.1.F_bridge G).2; linarith
      rw [gnpExp_add, gnpExp_const] at h2
      have : f (i + 2) = gnpExp n p (fun G => F n (i + 2) p G) := rfl
      linarith
    linarith
  -- slope near `c`
  have hslope : ∀ x y : ℝ, (i : ℝ) ≤ x → x < y → y ≤ i + 2 →
      |gnpExp n p (FpR n p y) - gnpExp n p (FpR n p x) - (y - x) * v3D n p| ≤ (y - x) * (12 / v3L n * v3D n p) :=
    fun x y h1 h2 h3 => R.mean_real c1 c2 (by linarith) h2 fun l h4 h5 => (near l (by linarith) (by linarith)).1
  have hcont : ContinuousOn (fun z => gnpExp n p (FpR n p z)) (Set.Icc (i : ℝ) ((i + 2 : ℕ) : ℝ)) := by
    have hLip : LipschitzOnWith (Real.toNNReal (2 * v3D n p)) (fun z => gnpExp n p (FpR n p z))
        (Set.Icc (i : ℝ) ((i + 2 : ℕ) : ℝ)) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, Real.dist_eq]
      push_cast at hx hy
      have key : ∀ x y : ℝ, (i : ℝ) ≤ x → x < y → y ≤ i + 2 →
          |gnpExp n p (FpR n p y) - gnpExp n p (FpR n p x)| ≤ 2 * v3D n p * (y - x) := by
        intro x y h1 h2 h3
        have h4 := abs_le.mp (hslope x y h1 h2 h3)
        have h5 : (y - x) * (12 / v3L n * v3D n p) ≤ (y - x) * (1 / 10 * v3D n p) :=
          mul_le_mul_of_nonneg_left hsm (by linarith)
        have h6 : 0 < (y - x) * v3D n p := mul_pos (by linarith) (by linarith)
        rw [abs_le]; constructor <;> linarith [h4.1, h4.2]
      rcases lt_trichotomy x y with h | h | h
      · rw [abs_sub_comm, abs_sub_comm x y, abs_of_pos (by linarith : 0 < y - x)]
        exact key x y hx.1 h hy.2
      · rw [h]; simp
      · rw [abs_of_pos (by linarith : 0 < x - y)]
        exact key y x hy.1 h hx.2
    exact hLip.continuousOn
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc (by push_cast; linarith) hcont
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hg0, hg2.le⟩)
  push_cast at hz
  have hz0' : gnpExp n p (FpR n p z) = 0 := hz0
  -- the band
  have hipos : 0 < (i : ℝ) := S0.1.k_pos
  have hzpos : 0 < z := by linarith [hz.1]
  have hL2 : 1 / v3L n ^ 2 ≤ 1 / v3L n := by
    refine one_div_le_one_div_of_le hL0 ?_
    calc v3L n = v3L n * 1 := by ring
      _ ≤ v3L n * v3L n := by gcongr; linarith
      _ = _ := by ring
  have hll : 100 ≤ Real.log (v3L n) := S0.1.logL_ge
  have hW : 1000 / v3L n ≤ 1000 * Real.log (v3L n) / v3L n := by
    refine div_le_div_of_nonneg_right ?_ hL0.le; linarith
  have hband : |(n : ℝ) / z - v3S0 n p| ≤ 3000 * Real.log (v3L n) / v3L n := by
    have b0 : v3S0 n p - 2000 * Real.log (v3L n) / v3L n < (n : ℝ) / i := by
      by_contra h
      have := S0.1.mean_pos (not_lt.mp h)
      linarith
    have b1 : (n : ℝ) / ((i + 1 : ℕ) : ℝ) < v3S0 n p + 2000 * Real.log (v3L n) / v3L n := by
      by_contra h
      have := S1.1.mean_neg (not_lt.mp h)
      linarith
    have n1 : (n : ℝ) / z ≤ (n : ℝ) / i := div_le_div_of_nonneg_left R.n_pos.le hipos hz.1
    have n2 : (n : ℝ) / ((i + 2 : ℕ) : ℝ) ≤ (n : ℝ) / z :=
      div_le_div_of_nonneg_left R.n_pos.le hzpos (by push_cast; exact hz.2)
    have a0 := abs_le.mp S0.2
    have a1 := abs_le.mp S1.2
    have a2 := abs_le.mp S2.2
    have e : 1000 / v3L n = 1000 * (1 / v3L n) := by ring
    have e2 : 3000 * Real.log (v3L n) / v3L n = 2000 * Real.log (v3L n) / v3L n
        + 1000 * Real.log (v3L n) / v3L n := by ring
    have h1L : 0 < 1 / v3L n := by positivity
    rw [e2, abs_le]; constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2]
  have hex : ∃ z : ℝ, 0 < z ∧ |(n : ℝ) / z - v3S0 n p| ≤ 3000 * Real.log (v3L n) / v3L n ∧
      gnpExp n p (FpR n p z) = 0 := ⟨z, hzpos, hband, hz0'⟩
  -- uniqueness in the band
  have huniq : ∀ x y : ℝ, 0 < x → |(n : ℝ) / x - v3S0 n p| ≤ 3000 * Real.log (v3L n) / v3L n →
      gnpExp n p (FpR n p x) = 0 → |(n : ℝ) / y - v3S0 n p| ≤ 3000 * Real.log (v3L n) / v3L n →
      gnpExp n p (FpR n p y) = 0 → ¬ x < y := by
    intro x y hx hbx h0x hby h0y hxy
    have hy : 0 < y := hx.trans hxy
    have hsz : ∀ l : ℕ, x - 2 ≤ l → (l : ℝ) ≤ y + 2 → SZ n l p := by
      intro l h1 h2
      rcases le_total (l : ℝ) x with h3 | h3
      · exact (R.sz_near hx hbx (by rw [abs_le]; constructor <;> linarith)).1
      · rcases le_total y (l : ℝ) with h4 | h4
        · exact (R.sz_near hy hby (by rw [abs_le]; constructor <;> linarith)).1
        · have hl0 : 0 < (l : ℝ) := by linarith
          have h5 : (n : ℝ) / l ≤ (n : ℝ) / x := div_le_div_of_nonneg_left R.n_pos.le hx h3
          have h6 : (n : ℝ) / y ≤ (n : ℝ) / l := div_le_div_of_nonneg_left R.n_pos.le hl0 h4
          exact (R.sz_near hl0 (by
            obtain ⟨p1, p2⟩ := abs_le.mp hbx
            obtain ⟨p3, p4⟩ := abs_le.mp hby
            rw [abs_le]; constructor <;> linarith) (k := l) (by
              rw [sub_self, abs_zero]; linarith)).1
    have h7 := abs_le.mp (R.mean_real hx hbx (by linarith) hxy hsz)
    rw [h0x, h0y] at h7
    have h8 : (y - x) * (12 / v3L n * v3D n p) ≤ (y - x) * (1 / 10 * v3D n p) :=
      mul_le_mul_of_nonneg_left hsm (by linarith)
    have h9 : 0 < (y - x) * v3D n p := mul_pos (by linarith) (by linarith)
    linarith [h7.1]
  have hdef : zStar n p = hex.choose := by unfold zStar; rw [dite_eq_left hex]
  obtain ⟨d1, d2, d3⟩ := hex.choose_spec
  rw [← hdef] at d1 d2 d3
  have hall : ∀ z : ℝ, 0 < z → |(n : ℝ) / z - v3S0 n p| ≤ 3000 * Real.log (v3L n) / v3L n →
      gnpExp n p (FpR n p z) = 0 → z = zStar n p := by
    intro w hw hbw h0w
    rcases lt_trichotomy w (zStar n p) with h | h | h
    · exact absurd h (huniq w _ hw hbw h0w d2 d3)
    · exact h
    · exact absurd h (huniq _ w d1 d2 d3 hbw h0w)
  have hzz := hall z hzpos hband hz0'
  rw [← hzz]
  refine ⟨hzpos, hband, hz0', fun w hw hbw h0w => (hall w hw hbw h0w).trans hzz.symm, ?_, hz.1, hz.2⟩
  rw [abs_le]; constructor <;> linarith [hz.1, hz.2]

/-- The matching sum at the real centre and at the integer below the interpolated centre. -/
theorem FpR_centre (R : RG 3000 n p) (G : SimpleGraph (Fin n)) :
    |FpR n p (zStar n p) G - F n (k0 n p) p G| ≤ 4 * v3D n p := by
  obtain ⟨-, -, -, -, -, h1, h2⟩ := R.zStar_spec
  obtain ⟨c1, c2, -⟩ := R.center_spec le_rfl
  have hroom := R.two_le_room
  have hL := R.hL
  have hL0 : 0 < v3L n := by linarith
  have S0 := R.sz_k0
  have hD := S0.D_bounds.1
  set c := center 3000 n p
  set i := k0 n p with hi
  have i1 : (i : ℝ) ≤ c := Nat.floor_le c1.le
  have i2 : c < i + 1 := Nat.lt_floor_add_one c
  have near : ∀ l : ℕ, c - 8 ≤ l → (l : ℝ) ≤ c + 8 → SZ n l p := fun l h1 h2 =>
    (R.sz_near c1 c2 (k := l) (by rw [abs_le]; constructor <;> linarith)).1
  have hbr := S0.F_bridge G
  have hE1 : Real.exp (-v3L n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hnat := S0.FpR_nat G
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h, hnat, abs_le]; constructor <;> linarith [hbr.1, hbr.2]
  · have hi1 : 1 ≤ i := S0.hk
    obtain ⟨l, hl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    have hlr : (i : ℝ) = l + 1 := by rw [hl]; push_cast; ring
    have T1 := near l (by linarith) (by linarith)
    have T2 := near (l + 1) (by push_cast; linarith) (by push_cast; linarith)
    have T3 := near (i + 2) (by push_cast; linarith) (by push_cast; linarith)
    have T4 := near (i + 2 + 1) (by push_cast; linarith) (by push_cast; linarith)
    have h3 := abs_le.mp (FpR_slope T1 T2 T3 T4 (x := (i : ℝ)) (y := zStar n p) (by push_cast; linarith) h
      (by push_cast; linarith) G)
    have hsm : 12 / v3L n * v3D n p ≤ 1 / 10 * v3D n p := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
    have hd0 : 0 < zStar n p - i := by linarith
    have h4 : (zStar n p - i) * (12 / v3L n * v3D n p) ≤ (zStar n p - i) * (1 / 10 * v3D n p) :=
      mul_le_mul_of_nonneg_left hsm hd0.le
    have h5 : (zStar n p - i) * v3D n p ≤ 2 * v3D n p := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h6 : 0 < (zStar n p - i) * v3D n p := mul_pos hd0 (by linarith)
    rw [hnat] at h3
    rw [abs_le]; constructor <;> linarith [h3.1, h3.2, hbr.1, hbr.2]

end RG

end ChiGnpE2E.Corr
