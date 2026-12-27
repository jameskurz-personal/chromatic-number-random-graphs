module

public import ChiGnpE2E.V3LargeSupplyProfile
public import ChiGnpE2E.V3LargeSupplyLaplace
public import ChiGnpE2E.RegionIIIAndMainEngine2

/-!
# Large-Supply Regime: Shared Definitions and Elementary Asymptotic Helpers

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Common vocabulary for the Section 11.4 (`1 ≤ p log n ≤ 4`, `μ_a > n / L^{50}`) modules:
the hypothesis bundle `V3LSHyp`, typical edge counts `V3LSTyp`, the normalised count `v3LSV`,
the demand root `v3LSRoot = √μ · ρ̃(k)`, and the profile package `V3LSProfile`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped BigOperators Classical

/-- Hypotheses of the large-supply regime with `log n ≥ L₀`. -/
structure V3LSHyp (n : ℕ) (p L₀ : ℝ) : Prop where
  L_ge : L₀ ≤ v3L n
  p_lo : 1 ≤ p * v3L n
  p_hi : p * v3L n ≤ 4
  mu_lo : (n : ℝ) / (v3L n) ^ 50 < v3Mu n p (v3ACut n p)

theorem V3LSHyp.mono {n : ℕ} {p L₀ L₁ : ℝ} (h : V3LSHyp n p L₁) (hle : L₀ ≤ L₁) : V3LSHyp n p L₀ :=
  ⟨hle.trans h.L_ge, h.p_lo, h.p_hi, h.mu_lo⟩

theorem V3LSHyp.bounds {n : ℕ} {p L₀ : ℝ} (h : V3LSHyp n p L₀) (hL₀ : (10 ^ 6 : ℝ) ≤ L₀) :
    V3LargeSupplyBounds n p :=
  v3LargeSupplyBounds_of_hyp (hL₀.trans h.L_ge) h.p_lo h.p_hi h.mu_lo

/-- Typical edge counts: `|M - p N| ≤ √(L p N)`. -/
def V3LSTyp (n M : ℕ) (p : ℝ) : Prop :=
  |(M : ℝ) - p * (n.choose 2 : ℝ)| ≤ Real.sqrt (v3L n * p * (n.choose 2 : ℝ))

/-- Supply `μ = μ_a`. -/
noncomputable def v3LSMu (n : ℕ) (p : ℝ) : ℝ := v3Mu n p (v3ACut n p)

/-- Normalised count of independent `a`-sets. -/
noncomputable def v3LSV (n : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  ((indepSetCount G (v3ACut n p) : ℝ) - v3LSMu n p) / Real.sqrt (v3LSMu n p)

/-- Demand root `√R₀(k) = √μ · ρ̃(k)`. -/
noncomputable def v3LSRoot (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (v3LSMu n p) * v3TildeRhoInt n p k

/-- Number of top (size-`a`) classes of a profile. -/
noncomputable def v3LSTop (n : ℕ) (p : ℝ) {k : ℕ} (b : Fin k → ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => b i = v3ACut n p)).card

/-- Number of monochromatic pairs of a profile. -/
def v3LSEdges {k : ℕ} (b : Fin k → ℕ) : ℕ := ∑ i : Fin k, (b i).choose 2

/-- Colour permutations preserving a profile. -/
noncomputable def v3LSStab {k : ℕ} (b : Fin k → ℕ) : ℕ :=
  (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => ∀ i, b (π i) = b i)).card

/-- The rounded large-supply profile: everything the second-moment argument needs. -/
structure V3LSProfile (ε : ℝ) (n : ℕ) (p : ℝ) (k : ℕ) (b : Fin k → ℕ) : Prop where
  sum_eq : ∑ i : Fin k, b i = n
  le_cap : ∀ i, b i ≤ v3ACut n p
  ge_lo : ∀ i, v3S0 n p - 12 * v3L n ≤ (b i : ℝ)
  top_close : |(v3LSTop n p b : ℝ) - v3LSMu n p * v3TildeRhoInt n p k| ≤ 2
  top_le : (v3LSTop n p b : ℝ) ≤ 10 ^ 10 * Real.sqrt (n : ℝ) / ((v3L n) ^ 2 * Real.sqrt (v3L n))
  second_le : ((Finset.univ.filter (fun i : Fin k => b i = v3ACut n p - 1)).card : ℝ)
      ≤ Real.sqrt (n : ℝ) * v3L n
  tail_le : ((Finset.univ.filter (fun i : Fin k =>
      v3S0 n p + (Real.exp (-100) / 64) * v3H p ≤ (b i : ℝ))).card : ℝ) ≤ (n : ℝ) / (v3L n) ^ 10
  mom_le : (∑ i : Fin k, Real.exp (20 * v3q p * |(b i : ℝ) - (n : ℝ) / (k : ℝ)|)) / (k : ℝ) ≤ 7 / 4
  edges_close : |(v3LSEdges b : ℝ) - (n : ℝ) * v3S0 n p / 2| ≤ n
  log_count : ∀ M : ℕ, V3LSTyp n M p →
    v3TiltedPot n p k - ε * v3D n p
      ≤ Real.log ((mapsWithProfile b : Finset (Fin n → Fin k)).card : ℝ) - Real.log (v3LSStab b : ℝ)
        + Real.log (((n.choose 2 - v3LSEdges b).choose M : ℝ) / ((n.choose 2).choose M : ℝ))
        - (v3LSTop n p b : ℝ) ^ 2 / (2 * v3LSMu n p)

/-- Large-cell threshold `m₂ = ⌈0.86 s₀⌉`. -/
noncomputable def v3LSM2 (n : ℕ) (p : ℝ) : ℕ := Nat.ceil ((86 / 100 : ℝ) * v3S0 n p)

/-- Two `a`-capped partial partitions whose distinct classes meet in at most two vertices. -/
structure V3LSPair {n : ℕ} (a : ℕ) (PF₁ PF₂ : Finset (Finset (Fin n))) : Prop where
  disj₁ : (PF₁ : Set (Finset (Fin n))).PairwiseDisjoint id
  disj₂ : (PF₂ : Set (Finset (Fin n))).PairwiseDisjoint id
  cap₁ : ∀ C ∈ PF₁, C.card ≤ a
  cap₂ : ∀ D ∈ PF₂, D.card ≤ a
  inter : ∀ C ∈ PF₁, ∀ D ∈ PF₂, C ≠ D → (C ∩ D).card ≤ 2

/-- The planted-law normalisation `P_M(F₀ absent) · exp(-u h₀ - μ (1 - e^{-u}))`. -/
noncomputable def v3LSPlant (n M : ℕ) (p : ℝ) (F₀ : Finset (Sym2 (Fin n))) (h₀ u : ℝ) : ℝ :=
  gnmProb n M (fun G => Disjoint G.edgeFinset F₀)
    * Real.exp (-u * h₀ - v3LSMu n p * (1 - Real.exp (-u)))

/-! ### Elementary asymptotic helpers -/

/-- `n = exp (log n)`. -/
theorem v3ls_exp_L {n : ℕ} (hL : 0 < v3L n) : Real.exp (v3L n) = (n : ℝ) := by
  have hn : (0 : ℝ) < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [v3L] at hL
    · exact_mod_cast h
  exact Real.exp_log hn

theorem v3ls_sqrt_n {n : ℕ} (hL : 0 < v3L n) : Real.sqrt (n : ℝ) = Real.exp (v3L n / 2) := by
  rw [← v3ls_exp_L hL, Real.exp_half]

/-- Any polynomial in `L` is eventually below `ε · exp (c L)`. -/
theorem v3ls_poly_le_exp (C : ℝ) (d : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → C * L ^ d ≤ ε * Real.exp (c * L) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ d * Real.exp (-x)) Filter.atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
  have h2 : Filter.Tendsto (fun L : ℝ => c * L) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hc
  have h3 := (h1.comp h2).const_mul (C / c ^ d)
  rw [mul_zero] at h3
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (h3.eventually (gt_mem_nhds hε))
  refine ⟨L₀, fun L hL => ?_⟩
  have h4 := hL₀ L hL
  simp only [Function.comp] at h4
  have hcd : c ^ d ≠ 0 := (pow_pos hc d).ne'
  have h5 : C / c ^ d * ((c * L) ^ d * Real.exp (-(c * L))) = C * L ^ d * Real.exp (-(c * L)) := by
    rw [mul_pow]; field_simp
  rw [h5] at h4
  have h6 := mul_le_mul_of_nonneg_right h4.le (Real.exp_pos (c * L)).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h6

/-- `C · (log L)^d ≤ ε · L^c` eventually (real exponent `c > 0`). -/
theorem v3ls_log_pow_le_rpow (C : ℝ) (d : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * (Real.log L) ^ d ≤ ε * L ^ c := by
  obtain ⟨X, hX⟩ := v3ls_poly_le_exp C d hc hε
  refine ⟨max 1 (Real.exp X), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 0 < L := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hL)
  have h1 : X ≤ Real.log L := (Real.le_log_iff_exp_le hL1).mpr ((le_max_right _ _).trans hL)
  have h2 := hX _ h1
  rwa [show Real.exp (c * Real.log L) = L ^ c by rw [Real.rpow_def_of_pos hL1, mul_comm]] at h2

/-- `C · (log L)^d ≤ ε · √L` eventually. -/
theorem v3ls_log_pow_le_sqrt (C : ℝ) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * (Real.log L) ^ d ≤ ε * Real.sqrt L := by
  obtain ⟨X, h1, hX⟩ := v3ls_log_pow_le_rpow C d (c := 1 / 2) (by norm_num) hε
  exact ⟨X, h1, fun L hL => by rw [Real.sqrt_eq_rpow]; exact hX L hL⟩

/-- `μ > 0`, `1 ≤ n`, and `p ∈ (0, 1/2]` in the regime. -/
theorem V3LSHyp.basic {n : ℕ} {p L₀ : ℝ} (h : V3LSHyp n p L₀) (hL₀ : (10 ^ 6 : ℝ) ≤ L₀) :
    1 ≤ n ∧ (10 ^ 6 : ℝ) ≤ v3L n ∧ 0 < p ∧ p ≤ 1 / 10 ^ 5 ∧ 1 / v3L n ≤ p ∧ p ≤ 4 / v3L n
      ∧ 0 < v3LSMu n p ∧ v3LSMu n p ≤ n := by
  have hL : (10 ^ 6 : ℝ) ≤ v3L n := hL₀.trans h.L_ge
  have hLpos : 0 < v3L n := by linarith
  have hn : (0 : ℝ) < n := by rw [← v3ls_exp_L hLpos]; exact Real.exp_pos _
  have hp1 : 1 / v3L n ≤ p := (div_le_iff₀ hLpos).mpr h.p_lo
  have hp2 : p ≤ 4 / v3L n := (le_div_iff₀ hLpos).mpr h.p_hi
  have hb := h.bounds hL₀
  have hlog : 10 ≤ Real.log (v3L n) := by
    rw [Real.le_log_iff_exp_le hLpos]
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h10]; have := pow_le_pow_left₀ (Real.exp_pos 1).le he3 10
    norm_num at this ⊢; linarith
  refine ⟨by exact_mod_cast hn, hL, lt_of_lt_of_le (by positivity) hp1, hp2.trans ?_, hp1, hp2,
    lt_trans (by positivity) h.mu_lo, ?_⟩
  · rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
  · refine hb.mu_hi.trans ?_
    have ha : (1000 : ℝ) ≤ (v3ACut n p : ℝ) := by exact_mod_cast hb.a_nat_lo
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul ha hlog (by norm_num) (by linarith)]

end ChiGnpE2E
