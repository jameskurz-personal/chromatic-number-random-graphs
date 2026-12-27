module

public import ChiGnpE2E.V3Saddle
import Mathlib.Tactic

/-!
# Two-Layer Normalizer `R_k`, Exact Normalized First Moment, and Scale Bounds

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Implements Section 12.1 and Section 12.4 of Paper 13 v3
(*Sharp Concentration and Gaussian Fluctuations of the Chromatic Number of Random Graphs*):
1. Core two-layer parameters (`v3TwoLayerT`, `v3TwoLayerA`, `v3TwoLayerSigma`, `v3TwoLayerMCap`),
   the top-two-layer matching family (`twoLayerLabels`, `allTwoLayerMatchings`), and the random
   partition-function normalizer `v3Rk` (`\mathfrak{R}_k(G)`), with exact antitonicity under edge
   inclusion, deterministic positivity, and single-label multiplicative increment bound.
2. **Lemma 12.2 (Exact Normalized First Moment, zero error terms):**
   `gnpExp n p (fun G => v3ZkTrunc n k a m_cap G / v3Rk n k a m_cap (v3q p) G) ≤ 1`,
   together with the tilted-EGF overflow tail bound for `> m_cap` large classes and the lower-tail
   bound `gnpProb (χ(G) ≤ k) ≤ gnpProb (η ≤ R_k) + η + tail`.
3. **Section 12.4 & Remark 12.2 (Two-Layer Width Bounds & Strip Check):**
   - Sharp location of `s₀`, `D`, `a = α₊`, `μ_a`, `μ_b`, `μ_{a-2}`, `T_u`, and `T_b / μ_b`.
   - Exact lower and upper width bounds:
     `c₀ n^{1/4} e^{-H} / (H^{3/2} L^{9/4}) ≤ σ_tot ≤ C₀ n^{1/2} e^{-H} / (H^{7/4} L^{5/2})`.
   - Forced `H ≤ L / 2 - (5 / 2) log L` whenever `σ_tot → ∞`.
   - Exact strip check: `p * L ≥ 4 + 100 * log L / L` implies `σ_tot / L^2 → ∞`.

Lemma 12.1 (insertion identity and tail ratio) is proved in `V3TwoLayerInsert`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Two-Layer Parameters, Matchings, and Random Normalizer `v3Rk` -/

/-- Two-layer demand scale `T = n * exp(-2 H) / (L * H^{3/2})`. -/
noncomputable def v3TwoLayerT (n : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ) * Real.exp (-2 * v3H p) / (v3L n * (v3H p) ^ (3 / 2 : ℝ))

/-- Two-layer log-normalizer fluctuation scale
`A_n = (μ_a * log(1 + T_a / μ_a)^2 + μ_b * log(1 + T_b / μ_b)^2)^{1/2}`. -/
noncomputable def v3TwoLayerA (n : ℕ) (p : ℝ) : ℝ :=
  let a := v3ACut n p
  let b := a - 1
  Real.sqrt
    (v3Mu n p a * (Real.log (1 + v3TProxy n p a / v3Mu n p a)) ^ 2
      + v3Mu n p b * (Real.log (1 + v3TProxy n p b / v3Mu n p b)) ^ 2)

/-- Two-layer chromatic width `σ_tot = A_n / D` (Theorem 1.7(a), eq. (1.13)). -/
noncomputable def v3TwoLayerSigma (n : ℕ) (p : ℝ) : ℝ :=
  v3TwoLayerA n p / v3D n p

/-- Matching size cap `𝔪 = ⌊n * exp(-H)⌋₊`. -/
noncomputable def v3TwoLayerMCap (n : ℕ) (p : ℝ) : ℕ :=
  Nat.floor ((n : ℝ) * Real.exp (-v3H p))

/-- All vertex subsets of `Fin n` of size `a` or `a - 1` (candidate top-two-layer labels). -/
noncomputable def twoLayerLabels (n a : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard a
    ∪ (Finset.univ : Finset (Fin n)).powersetCard (a - 1)

/-- The family `ℱ(G)` of all labels (independent sets of size `a` or `a - 1`) in `G`. -/
noncomputable def twoLayerLabelsOf {n : ℕ} (a : ℕ) (G : SimpleGraph (Fin n)) :
    Finset (Finset (Fin n)) :=
  (twoLayerLabels n a).filter (isIndepSet G)

/-- All matchings `𝒮` of at most `m_cap` pairwise disjoint labels from a given label family `ℱ`. -/
noncomputable def matchingsIn {n : ℕ} (m_cap : ℕ) (ℱ : Finset (Finset (Fin n))) :
    Finset (Finset (Finset (Fin n))) :=
  ℱ.powerset.filter (fun 𝒮 => (𝒮 : Set (Finset (Fin n))).PairwiseDisjoint id ∧ 𝒮.card ≤ m_cap)

/-- All candidate top-two-layer matchings on `Fin n` with at most `m_cap` labels. -/
noncomputable def allTwoLayerMatchings (n a m_cap : ℕ) :
    Finset (Finset (Finset (Fin n))) :=
  matchingsIn m_cap (twoLayerLabels n a)

/-- Predicate that every label in a matching `𝒮` is an independent set of `G`. -/
def matchingIndep {n : ℕ} (G : SimpleGraph (Fin n)) (𝒮 : Finset (Finset (Fin n))) : Prop :=
  ∀ W ∈ 𝒮, isIndepSet G W

/-- Union of all vertices covered by a matching `𝒮`. -/
noncomputable def matchingVerts {n : ℕ} (𝒮 : Finset (Finset (Fin n))) : Finset (Fin n) :=
  𝒮.biUnion id

/-- Union of all internal pairs inside labels of a matching `𝒮`. -/
noncomputable def matchingEdges {n : ℕ} (𝒮 : Finset (Finset (Fin n))) : Finset (Sym2 (Fin n)) :=
  𝒮.biUnion indepEdges

/-- Deterministic saddle weight `w_𝒮 = exp(S_{a-2}(n - |⋃ 𝒮|, k - |𝒮|))`. -/
noncomputable def matchingWeight (n k a : ℕ) (q : ℝ) (𝒮 : Finset (Finset (Fin n))) : ℝ :=
  Real.exp (v3SInt (a - 2) q (n - (matchingVerts 𝒮).card) (k - 𝒮.card))

/-- Partition function over matchings drawn from an arbitrary label family `ℱ`. -/
noncomputable def v3RkFamily (n k a m_cap : ℕ) (q : ℝ) (ℱ : Finset (Finset (Fin n))) : ℝ :=
  ∑ 𝒮 ∈ matchingsIn m_cap ℱ, matchingWeight n k a q 𝒮

/-- Random two-layer matching normalizer `ℜ_k(G) = ∑_{𝒮 ⊆ ℱ(G), |𝒮| ≤ m_cap} w_𝒮`. -/
noncomputable def v3Rk (n k a m_cap : ℕ) (q : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  v3RkFamily n k a m_cap q (twoLayerLabelsOf a G)

theorem matchingWeight_pos (n k a : ℕ) (q : ℝ) (𝒮 : Finset (Finset (Fin n))) :
    0 < matchingWeight n k a q 𝒮 :=
  Real.exp_pos _

theorem matchingEdges_subset_edgePairs {n : ℕ} (𝒮 : Finset (Finset (Fin n))) :
    matchingEdges 𝒮 ⊆ edgePairs n := by
  intro e he
  rcases Finset.mem_biUnion.mp he with ⟨W, _, hW⟩
  exact indepEdges_subset_edgePairs W hW

theorem matchingIndep_iff_disjoint_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    (𝒮 : Finset (Finset (Fin n))) :
    matchingIndep G 𝒮 ↔ Disjoint (matchingEdges 𝒮) G.edgeFinset := by
  unfold matchingIndep matchingEdges
  rw [Finset.disjoint_biUnion_left]
  refine forall₂_congr fun W _ => ?_
  exact isIndepSet_iff_disjoint_edgeFinset G W

theorem matchingsIn_twoLayerLabelsOf_eq_filter {n a m_cap : ℕ} (G : SimpleGraph (Fin n)) :
    matchingsIn m_cap (twoLayerLabelsOf a G)
      = (allTwoLayerMatchings n a m_cap).filter (matchingIndep G) := by
  ext 𝒮
  simp only [matchingsIn, allTwoLayerMatchings, twoLayerLabelsOf, matchingIndep,
    Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, hpd, hcard⟩
    refine ⟨⟨fun W hW => (Finset.mem_filter.mp (hsub hW)).1, hpd, hcard⟩,
      fun W hW => (Finset.mem_filter.mp (hsub hW)).2⟩
  · rintro ⟨⟨hsub, hpd, hcard⟩, hind⟩
    exact ⟨fun W hW => Finset.mem_filter.mpr ⟨hsub hW, hind W hW⟩, hpd, hcard⟩

theorem v3Rk_eq_sum_filter (n k a m_cap : ℕ) (q : ℝ) (G : SimpleGraph (Fin n)) :
    v3Rk n k a m_cap q G
      = ∑ 𝒮 ∈ (allTwoLayerMatchings n a m_cap).filter (matchingIndep G),
          matchingWeight n k a q 𝒮 := by
  unfold v3Rk v3RkFamily
  rw [matchingsIn_twoLayerLabelsOf_eq_filter]

theorem empty_mem_matchingsIn {n : ℕ} (m_cap : ℕ) (ℱ : Finset (Finset (Fin n))) :
    (∅ : Finset (Finset (Fin n))) ∈ matchingsIn m_cap ℱ := by
  simp [matchingsIn]

/-- The empty matching contributes `exp(S_{a-2}(n, k)) > 0`, so `ℜ_k(G) ≥ exp(S(n, k)) > 0`. -/
theorem exp_v3SInt_le_v3RkFamily (n k a m_cap : ℕ) (q : ℝ) (ℱ : Finset (Finset (Fin n))) :
    Real.exp (v3SInt (a - 2) q n k) ≤ v3RkFamily n k a m_cap q ℱ := by
  unfold v3RkFamily
  have hmem := empty_mem_matchingsIn m_cap ℱ
  have hle := Finset.single_le_sum (f := matchingWeight n k a q)
    (fun 𝒮 _ => (matchingWeight_pos n k a q 𝒮).le) hmem
  simpa [matchingWeight, matchingVerts] using hle

theorem exp_v3SInt_le_v3Rk (n k a m_cap : ℕ) (q : ℝ) (G : SimpleGraph (Fin n)) :
    Real.exp (v3SInt (a - 2) q n k) ≤ v3Rk n k a m_cap q G :=
  exp_v3SInt_le_v3RkFamily n k a m_cap q (twoLayerLabelsOf a G)

theorem v3Rk_pos (n k a m_cap : ℕ) (q : ℝ) (G : SimpleGraph (Fin n)) :
    0 < v3Rk n k a m_cap q G :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_v3SInt_le_v3Rk n k a m_cap q G)

/-- `v3RkFamily` is monotone in the label family `ℱ`. -/
theorem v3RkFamily_mono (n k a m_cap : ℕ) (q : ℝ) {ℱ₁ ℱ₂ : Finset (Finset (Fin n))}
    (hsub : ℱ₁ ⊆ ℱ₂) :
    v3RkFamily n k a m_cap q ℱ₁ ≤ v3RkFamily n k a m_cap q ℱ₂ := by
  unfold v3RkFamily
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun 𝒮 _ _ => (matchingWeight_pos n k a q 𝒮).le
  intro 𝒮 h𝒮
  simp only [matchingsIn, Finset.mem_filter, Finset.mem_powerset] at h𝒮 ⊢
  exact ⟨h𝒮.1.trans hsub, h𝒮.2⟩

/-- **Monotonicity of `ℜ_k(G)` under edge deletion:**
if `G₁ ≤ G₂` (fewer edges in `G₁`), then `ℜ_k(G₂) ≤ ℜ_k(G₁)`. -/
theorem v3Rk_antitone (n k a m_cap : ℕ) (q : ℝ) :
    Antitone (v3Rk n k a m_cap q) := by
  intro G₁ G₂ hle
  unfold v3Rk
  refine v3RkFamily_mono n k a m_cap q fun W hW => ?_
  rw [twoLayerLabelsOf, Finset.mem_filter] at hW ⊢
  exact ⟨hW.1, isIndepSet_antitone hle hW.2⟩

/-- **Single-label insertion bound:**
Adding one label `W` to a family `ℱ` multiplies `v3RkFamily` by at most `1 + ρ̂`, where `ρ̂`
bounds `w_{𝒮 ∪ {W}} / w_𝒮` over all matchings `𝒮 ∈ matchingsIn m_cap ℱ` disjoint from `W`
with `|𝒮| + 1 ≤ m_cap`. -/
theorem v3RkFamily_insert_le (n k a m_cap : ℕ) (q : ℝ) (ℱ : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) {ρhat : ℝ} (hρ : 0 ≤ ρhat)
    (hratio : ∀ 𝒮 ∈ matchingsIn m_cap ℱ, (∀ U ∈ 𝒮, Disjoint U W) → 𝒮.card + 1 ≤ m_cap →
      matchingWeight n k a q (insert W 𝒮) ≤ ρhat * matchingWeight n k a q 𝒮) :
    v3RkFamily n k a m_cap q (insert W ℱ) ≤ (1 + ρhat) * v3RkFamily n k a m_cap q ℱ := by
  by_cases hW : W ∈ ℱ
  · rw [Finset.insert_eq_of_mem hW]
    have hnn : 0 ≤ v3RkFamily n k a m_cap q ℱ :=
      le_trans (Real.exp_pos _).le (exp_v3SInt_le_v3RkFamily n k a m_cap q ℱ)
    nlinarith
  · unfold v3RkFamily
    let M_all := matchingsIn m_cap (insert W ℱ)
    let M_no := M_all.filter (fun 𝒮 => W ∉ 𝒮)
    let M_yes := M_all.filter (fun 𝒮 => W ∈ 𝒮)
    have hsplit : ∑ 𝒮 ∈ M_all, matchingWeight n k a q 𝒮
        = (∑ 𝒮 ∈ M_no, matchingWeight n k a q 𝒮) + (∑ 𝒮 ∈ M_yes, matchingWeight n k a q 𝒮) := by
      simpa [M_no, M_yes] using
        (Finset.sum_filter_add_sum_filter_not M_all (fun 𝒮 => W ∉ 𝒮) (matchingWeight n k a q)).symm
    have hno_eq : M_no = matchingsIn m_cap ℱ := by
      ext 𝒮
      simp only [M_no, M_all, matchingsIn, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hsub, hpd, hcard⟩, hnot⟩
        refine ⟨fun U hU => ?_, hpd, hcard⟩
        rcases Finset.mem_insert.mp (hsub hU) with rfl | hmem
        · exact (hnot hU).elim
        · exact hmem
      · rintro ⟨hsub, hpd, hcard⟩
        refine ⟨⟨hsub.trans (Finset.subset_insert W ℱ), hpd, hcard⟩, fun hmem => hW (hsub hmem)⟩
    have hyes_le : ∑ 𝒮 ∈ M_yes, matchingWeight n k a q 𝒮
        ≤ ρhat * ∑ 𝒮 ∈ matchingsIn m_cap ℱ, matchingWeight n k a q 𝒮 := by
      let M_compat := (matchingsIn m_cap ℱ).filter
        (fun 𝒮 => (∀ U ∈ 𝒮, Disjoint U W) ∧ 𝒮.card + 1 ≤ m_cap)
      have hbij : ∑ 𝒮 ∈ M_yes, matchingWeight n k a q 𝒮
          = ∑ 𝒮 ∈ M_compat, matchingWeight n k a q (insert W 𝒮) := by
        refine (Finset.sum_nbij (fun 𝒮 => insert W 𝒮) ?_ ?_ ?_ ?_).symm
        · intro 𝒮 h𝒮
          simp only [M_compat, matchingsIn, Finset.mem_filter, Finset.mem_powerset] at h𝒮
          simp only [M_yes, M_all, matchingsIn, Finset.mem_filter, Finset.mem_powerset]
          have hW_not : W ∉ 𝒮 := fun hm => hW (h𝒮.1.1 hm)
          refine ⟨⟨Finset.insert_subset_insert W h𝒮.1.1, ?_, ?_⟩, Finset.mem_insert_self W 𝒮⟩
          · rw [Finset.coe_insert]
            exact h𝒮.1.2.1.insert fun U hU _ => (h𝒮.2.1 U hU).symm
          · rw [Finset.card_insert_of_notMem hW_not]
            exact h𝒮.2.2
        · intro 𝒮₁ h₁ 𝒮₂ h₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, M_compat, matchingsIn, Finset.mem_filter, Finset.mem_powerset] at h₁ h₂
          have hW₁ : W ∉ 𝒮₁ := fun hm => hW (h₁.1.1 hm)
          have hW₂ : W ∉ 𝒮₂ := fun hm => hW (h₂.1.1 hm)
          have := congrArg (fun T => T.erase W) heq
          simpa [Finset.erase_insert hW₁, Finset.erase_insert hW₂] using this
        · intro 𝒮 h𝒮
          simp only [Finset.mem_coe, M_yes, M_all, matchingsIn, Finset.mem_filter, Finset.mem_powerset] at h𝒮
          refine ⟨𝒮.erase W, ?_, Finset.insert_erase h𝒮.2⟩
          simp only [Finset.mem_coe, M_compat, matchingsIn, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨⟨fun U hU => ?_, ?_, ?_⟩, ?_, ?_⟩
          · have hUe := Finset.mem_erase.mp hU
            rcases Finset.mem_insert.mp (h𝒮.1.1 hUe.2) with rfl | hmem
            · exact (hUe.1 rfl).elim
            · exact hmem
          · exact h𝒮.1.2.1.subset (Finset.erase_subset W 𝒮)
          · exact (Finset.card_erase_le).trans h𝒮.1.2.2
          · intro U hU
            have hUe := Finset.mem_erase.mp hU
            exact h𝒮.1.2.1 hUe.2 h𝒮.2 hUe.1
          · rw [Finset.card_erase_of_mem h𝒮.2]
            have hpos : 1 ≤ 𝒮.card := Finset.card_pos.mpr ⟨W, h𝒮.2⟩
            omega
        · intro _ _; rfl
      rw [hbij]
      calc
        ∑ 𝒮 ∈ M_compat, matchingWeight n k a q (insert W 𝒮)
            ≤ ∑ 𝒮 ∈ M_compat, ρhat * matchingWeight n k a q 𝒮 := by
              refine Finset.sum_le_sum fun 𝒮 h𝒮 => ?_
              have hm := Finset.mem_filter.mp h𝒮
              exact hratio 𝒮 hm.1 hm.2.1 hm.2.2
        _ = ρhat * ∑ 𝒮 ∈ M_compat, matchingWeight n k a q 𝒮 := (Finset.mul_sum _ _ _).symm
        _ ≤ ρhat * ∑ 𝒮 ∈ matchingsIn m_cap ℱ, matchingWeight n k a q 𝒮 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun 𝒮 _ _ => (matchingWeight_pos n k a q 𝒮).le) hρ
    rw [hsplit, hno_eq]
    linarith

/-! ### Part 2: Lemma 12.2 — Exact Normalized First Moment `E[Z_k / ℜ_k] ≤ 1` (Zero Error Terms!) -/

/-- Ordered proper `k`-colorings with all classes nonempty, size `≤ a`, and at most `m_cap`
classes of size `≥ a - 1`. -/
noncomputable def truncatedLargeColorings (n k a m_cap : ℕ) : Finset (Fin n → Fin k) :=
  Finset.univ.filter fun σ =>
    (∀ c : Fin k, 1 ≤ (colorClassFinset σ c).card ∧ (colorClassFinset σ c).card ≤ a) ∧
    (Finset.univ.filter fun c : Fin k => a - 1 ≤ (colorClassFinset σ c).card).card ≤ m_cap

/-- Unordered count `Z_k` of proper partitions of `Fin n` into `k` nonempty classes of size `≤ a`,
at most `m_cap` of which have size `≥ a - 1`. -/
noncomputable def v3ZkTrunc (n k a m_cap : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  (coloringSubsetCount (truncatedLargeColorings n k a m_cap) G : ℝ) / (k.factorial : ℝ)

theorem v3ZkTrunc_nonneg (n k a m_cap : ℕ) (G : SimpleGraph (Fin n)) :
    0 ≤ v3ZkTrunc n k a m_cap G := by
  unfold v3ZkTrunc; positivity

/-- **Pointwise Edge-Deletion Factorization in `G(n, p)`:**
For any edge set `E_P ⊆ edgePairs n`, forcing `E_P` absent in `G(n, p)` replaces `G` by
`G \ E_P = graphOfFinset (G.edgeFinset \ E_P)` with exact factor `(1 - p)^{|E_P|}`. -/
theorem gnpExp_indicator_disjoint_eq (n : ℕ) (p : ℝ) (E_P : Finset (Sym2 (Fin n)))
    (hE : E_P ⊆ edgePairs n) (f : SimpleGraph (Fin n) → ℝ) :
    gnpExp n p (fun G => if Disjoint E_P G.edgeFinset then f G else 0)
      = (1 - p) ^ E_P.card
          * gnpExp n p (fun G => f (graphOfFinset (G.edgeFinset \ E_P))) := by
  rw [gnpExp_eq_powersetExp, gnpExp_eq_powersetExp]
  rw [powersetExp_split (edgePairs n) E_P hE p, powersetExp_split (edgePairs n) E_P hE p]
  have hlhs :
      ∑ U ∈ E_P.powerset, bernoulliWeight E_P p U *
          powersetExp (edgePairs n \ E_P) p
            (fun V => if Disjoint E_P (graphOfFinset (U ∪ V)).edgeFinset
                      then f (graphOfFinset (U ∪ V)) else 0)
        = bernoulliWeight E_P p ∅ *
            powersetExp (edgePairs n \ E_P) p (fun V => f (graphOfFinset V)) := by
    rw [Finset.sum_eq_single (∅ : Finset (Sym2 (Fin n)))]
    · congr 1
      unfold powersetExp
      refine Finset.sum_congr rfl fun V hV => ?_
      have hVsub : V ⊆ edgePairs n \ E_P := Finset.mem_powerset.mp hV
      dsimp only
      rw [Finset.empty_union, edgeFinset_graphOfFinset (hVsub.trans Finset.sdiff_subset)]
      have hdisj : Disjoint E_P V := Finset.disjoint_sdiff.mono_right hVsub
      simp [hdisj]
    · intro U hU hUne
      have hUsub : U ⊆ E_P := Finset.mem_powerset.mp hU
      have hzero : powersetExp (edgePairs n \ E_P) p
          (fun V => if Disjoint E_P (graphOfFinset (U ∪ V)).edgeFinset
                    then f (graphOfFinset (U ∪ V)) else 0) = 0 := by
        unfold powersetExp
        refine Finset.sum_eq_zero fun V hV => ?_
        have hVsub : V ⊆ edgePairs n \ E_P := Finset.mem_powerset.mp hV
        dsimp only
        rw [edgeFinset_graphOfFinset (Finset.union_subset (hUsub.trans hE) (hVsub.trans Finset.sdiff_subset))]
        have hnd : ¬ Disjoint E_P (U ∪ V) := by
          rcases Finset.ne_empty_iff_nonempty.mp hUne with ⟨e, he⟩
          rw [Finset.not_disjoint_iff]
          exact ⟨e, hUsub he, Finset.mem_union_left V he⟩
        simp [hnd]
      rw [hzero, mul_zero]
    · intro hnot; exact (hnot (Finset.empty_mem_powerset E_P)).elim
  have hrhs :
      ∑ U ∈ E_P.powerset, bernoulliWeight E_P p U *
          powersetExp (edgePairs n \ E_P) p
            (fun V => f (graphOfFinset ((graphOfFinset (U ∪ V)).edgeFinset \ E_P)))
        = powersetExp (edgePairs n \ E_P) p (fun V => f (graphOfFinset V)) := by
    have hinner : ∀ U ∈ E_P.powerset,
        powersetExp (edgePairs n \ E_P) p
          (fun V => f (graphOfFinset ((graphOfFinset (U ∪ V)).edgeFinset \ E_P)))
        = powersetExp (edgePairs n \ E_P) p (fun V => f (graphOfFinset V)) := by
      intro U hU
      have hUsub : U ⊆ E_P := Finset.mem_powerset.mp hU
      unfold powersetExp
      refine Finset.sum_congr rfl fun V hV => ?_
      have hVsub : V ⊆ edgePairs n \ E_P := Finset.mem_powerset.mp hV
      dsimp only
      rw [edgeFinset_graphOfFinset (Finset.union_subset (hUsub.trans hE) (hVsub.trans Finset.sdiff_subset))]
      have hUV : (U ∪ V) \ E_P = V := by
        ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨heU | heV, hneE⟩
          · exact (hneE (hUsub heU)).elim
          · exact heV
        · intro heV
          exact ⟨Or.inr heV, (Finset.mem_sdiff.mp (hVsub heV)).2⟩
      rw [hUV]
    rw [Finset.sum_congr rfl fun U hU => by rw [hinner U hU], ← Finset.sum_mul,
      sum_bernoulliWeight E_P p, one_mul]
  rw [hlhs, hrhs]
  simp [bernoulliWeight]

/-- **Lemma 12.2 (Exact Normalized First Moment, ZERO error terms):**
For `a ≥ 3`, `k ≥ 1`, `m_cap < k`, `a * m_cap < n`, and `(n - y) / (k - r) < a - 2` on all
matchings of size `r ≤ m_cap`, we have identically in `G(n, p)`:
`E[Z_k / ℜ_k] ≤ 1`. -/
theorem gnpExp_v3ZkTrunc_div_v3Rk_le_one {n k a m_cap : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1)
    (ha3 : 3 ≤ a) (_hk1 : 1 ≤ k)
    (hm_lt_k : m_cap < k) (ham_lt_n : a * m_cap < n)
    (hmean_lt : ∀ r ≤ m_cap, ∀ y ≤ a * r,
      ((n - y : ℕ) : ℝ) / ((k - r : ℕ) : ℝ) < ((a - 2 : ℕ) : ℝ)) :
    gnpExp n p (fun G => v3ZkTrunc n k a m_cap G / v3Rk n k a m_cap (v3q p) G) ≤ 1 := by
  set q := v3q p
  set R : SimpleGraph (Fin n) → ℝ := v3Rk n k a m_cap q
  set T := truncatedLargeColorings n k a m_cap
  have hfac_k_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  -- For each `σ ∈ T`, extract its matching `S_of σ` of large classes and its residual edges `restEdges σ`.
  let largeColors : (Fin n → Fin k) → Finset (Fin k) := fun σ =>
    Finset.univ.filter fun c : Fin k => a - 1 ≤ (colorClassFinset σ c).card
  let S_of : (Fin n → Fin k) → Finset (Finset (Fin n)) := fun σ =>
    (largeColors σ).image (colorClassFinset σ)
  let restEdges : (Fin n → Fin k) → Finset (Sym2 (Fin n)) := fun σ =>
    (Finset.univ \ largeColors σ).biUnion fun c => indepEdges (colorClassFinset σ c)
  have hS_mem : ∀ σ ∈ T, S_of σ ∈ allTwoLayerMatchings n a m_cap := by
    intro σ hσ
    obtain ⟨hsz, hm⟩ := (Finset.mem_filter.mp hσ).2
    simp only [allTwoLayerMatchings, matchingsIn, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro W hW
      rcases Finset.mem_image.mp hW with ⟨c, hc, rfl⟩
      have hge : a - 1 ≤ (colorClassFinset σ c).card := (Finset.mem_filter.mp hc).2
      have hle : (colorClassFinset σ c).card ≤ a := (hsz c).2
      rw [twoLayerLabels, Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard]
      by_cases heq : (colorClassFinset σ c).card = a
      · exact Or.inl ⟨Finset.subset_univ _, heq⟩
      · exact Or.inr ⟨Finset.subset_univ _, by omega⟩
    · intro W₁ hW₁ W₂ hW₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hW₁) with ⟨c₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hW₂) with ⟨c₂, _, rfl⟩
      have hcne : c₁ ≠ c₂ := fun h => hne (by rw [h])
      change Disjoint (colorClassFinset σ c₁) (colorClassFinset σ c₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hcne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
    · exact Finset.card_image_le.trans hm
  have hdisj_SR : ∀ σ : Fin n → Fin k, Disjoint (matchingEdges (S_of σ)) (restEdges σ) := by
    intro σ
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_biUnion.mp he1 with ⟨W, hW, heW⟩
    rcases Finset.mem_image.mp hW with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_biUnion.mp he2 with ⟨c₂, hc₂, heC₂⟩
    have hcne : c₁ ≠ c₂ := fun h => (Finset.mem_sdiff.mp hc₂).2 (h ▸ hc₁)
    rw [mem_indepEdges_iff] at heW heC₂
    induction e using Sym2.ind with
    | _ u v =>
      have hu1 : σ u = c₁ := (Finset.mem_filter.mp (heW.2 u (Sym2.mem_mk_left u v))).2
      have hu2 : σ u = c₂ := (Finset.mem_filter.mp (heC₂.2 u (Sym2.mem_mk_left u v))).2
      exact hcne (hu1.symm.trans hu2)
  have hrest_sub : ∀ σ : Fin n → Fin k, restEdges σ ⊆ edgePairs n := by
    intro σ e he
    rcases Finset.mem_biUnion.mp he with ⟨c, _, hc⟩
    exact indepEdges_subset_edgePairs _ hc
  have hproper_iff : ∀ (G : SimpleGraph (Fin n)) (σ : Fin n → Fin k),
      isProperMap G σ ↔ matchingIndep G (S_of σ) ∧ Disjoint (restEdges σ) G.edgeFinset := by
    intro G σ
    rw [isProperMap_iff_disjoint_monoEdges, matchingIndep_iff_disjoint_edgeFinset]
    have hunion : monoEdges σ = matchingEdges (S_of σ) ∪ restEdges σ := by
      ext e
      simp only [monoEdges, matchingEdges, restEdges, S_of, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨c, hec⟩
        by_cases hc : c ∈ largeColors σ
        · exact Or.inl ⟨colorClassFinset σ c, ⟨c, hc, rfl⟩, hec⟩
        · exact Or.inr ⟨c, hc, hec⟩
      · rintro (⟨_, ⟨c, _, rfl⟩, hec⟩ | ⟨c, _, hec⟩)
        · exact ⟨c, hec⟩
        · exact ⟨c, hec⟩
    rw [hunion, Finset.disjoint_union_left]
  -- Step 1: Expand `E[Z_k / R]` over `σ ∈ T` and apply edge-deletion monotonicity of `R`.
  have hstep1 :
      gnpExp n p (fun G => v3ZkTrunc n k a m_cap G / R G)
        ≤ (1 / (k.factorial : ℝ)) *
            ∑ σ ∈ T, (1 - p) ^ (restEdges σ).card *
              gnpExp n p (fun G => if matchingIndep G (S_of σ) then 1 / R G else 0) := by
    have hrew :
        gnpExp n p (fun G => v3ZkTrunc n k a m_cap G / R G)
          = (1 / (k.factorial : ℝ)) *
              ∑ σ ∈ T, gnpExp n p (fun G => if isProperMap G σ then 1 / R G else 0) := by
      unfold gnpExp v3ZkTrunc
      simp_rw [coloringSubsetCount_eq_sum_indicator, div_div, Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      refine Finset.sum_congr rfl fun G _ => ?_
      by_cases h : isProperMap G σ
      · simp only [h, ↓reduceIte]; ring
      · simp [h]
    rw [hrew]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
    have heq1 :
        gnpExp n p (fun G => if isProperMap G σ then 1 / R G else 0)
          = gnpExp n p (fun G => if Disjoint (restEdges σ) G.edgeFinset
              then (if matchingIndep G (S_of σ) then 1 / R G else 0) else 0) := by
      unfold gnpExp
      refine Finset.sum_congr rfl fun G _ => ?_
      dsimp only
      rw [hproper_iff G σ]
      by_cases h1 : matchingIndep G (S_of σ) <;> by_cases h2 : Disjoint (restEdges σ) G.edgeFinset <;>
        simp [h1, h2]
    rw [heq1, gnpExp_indicator_disjoint_eq n p (restEdges σ) (hrest_sub σ)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
    refine gnpExp_mono hp0 hp1.le fun G => ?_
    let G' := graphOfFinset (G.edgeFinset \ restEdges σ)
    have hG'_le : G' ≤ G := by
      intro u v hadj
      have hmem : s(u, v) ∈ G'.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
      rw [edgeFinset_graphOfFinset (Finset.sdiff_subset.trans (edgeFinset_subset_edgePairs G))] at hmem
      exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp hmem).1
    have hind_iff : matchingIndep G' (S_of σ) ↔ matchingIndep G (S_of σ) := by
      rw [matchingIndep_iff_disjoint_edgeFinset, matchingIndep_iff_disjoint_edgeFinset,
        edgeFinset_graphOfFinset (Finset.sdiff_subset.trans (edgeFinset_subset_edgePairs G))]
      constructor
      · intro hd
        rw [Finset.disjoint_left]
        intro e heS heG
        have hneR : e ∉ restEdges σ := Finset.disjoint_left.mp (hdisj_SR σ) heS
        exact Finset.disjoint_left.mp hd heS (Finset.mem_sdiff.mpr ⟨heG, hneR⟩)
      · intro hd; exact hd.mono_right Finset.sdiff_subset
    dsimp only [G'] at hG'_le hind_iff ⊢
    rw [hind_iff]
    by_cases h : matchingIndep G (S_of σ)
    · simp only [h, ↓reduceIte]
      have hR_le : R G ≤ R G' := v3Rk_antitone n k a m_cap q hG'_le
      exact one_div_le_one_div_of_le (v3Rk_pos n k a m_cap q G) hR_le
    · simp [h]
  -- Step 2: Fiber `T` over `𝒮 ∈ allTwoLayerMatchings n a m_cap`.
  have hfiber_bound : ∀ 𝒮 ∈ allTwoLayerMatchings n a m_cap,
      (1 / (k.factorial : ℝ)) *
          ∑ σ ∈ T.filter (fun σ => S_of σ = 𝒮), (1 - p) ^ (restEdges σ).card
        ≤ matchingWeight n k a q 𝒮 := by
    intro 𝒮 h𝒮
    have h𝒮_mem := Finset.mem_filter.mp h𝒮
    have h𝒮_sub : 𝒮 ⊆ twoLayerLabels n a := Finset.mem_powerset.mp h𝒮_mem.1
    have h𝒮_pd : (𝒮 : Set (Finset (Fin n))).PairwiseDisjoint id := h𝒮_mem.2.1
    have h𝒮_card : 𝒮.card ≤ m_cap := h𝒮_mem.2.2
    set r := 𝒮.card
    set V_S := matchingVerts 𝒮
    set v_S := n - V_S.card
    set l_S := k - r
    have hVS_le : V_S.card ≤ a * r := by
      have h1 : V_S.card ≤ ∑ W ∈ 𝒮, W.card := Finset.card_biUnion_le
      have h2 : ∑ W ∈ 𝒮, W.card ≤ ∑ _W ∈ 𝒮, a := by
        refine Finset.sum_le_sum fun W hW => ?_
        rcases Finset.mem_union.mp (h𝒮_sub hW) with hWa | hWb
        · exact (Finset.mem_powersetCard.mp hWa).2.le
        · have := (Finset.mem_powersetCard.mp hWb).2; omega
      rw [Finset.sum_const, smul_eq_mul] at h2
      have h2' : ∑ W ∈ 𝒮, W.card ≤ a * r := by simpa [r, Nat.mul_comm] using h2
      omega
    have hvS_pos : 1 ≤ v_S := by
      have : a * r ≤ a * m_cap := Nat.mul_le_mul_left a h𝒮_card
      omega
    have hlS_pos : 1 ≤ l_S := by omega
    have hmean_S : (v_S : ℝ) / (l_S : ℝ) < ((a - 2 : ℕ) : ℝ) :=
      hmean_lt r h𝒮_card V_S.card hVS_le
    -- Decompose `T.filter (S_of σ = 𝒮)` by the ordered assignment of `𝒮` to colors in `Fin k`.
    -- Specifically, let `Emb` be the set of injective maps `ι : 𝒮 → Fin k` (cardinality `k.descFactorial r`).
    -- For each `σ` with `S_of σ = 𝒮`, the map `W ↦ (unique c with colorClassFinset σ c = W)` is an injection `𝒮 ↪ Fin k`,
    -- and the restriction of `σ` to `V \ V_S` maps into `Fin k \ range ι` (size `l_S`) with classes `≤ a - 2`.
    let Emb := (Finset.univ : Finset (𝒮 ↪ Fin k))
    have hEmb_card : Emb.card = k.descFactorial r := by
      have hcard_emb : ∀ (A : Finset (Finset (Fin n))),
          Fintype.card (A ↪ Fin k) = k.descFactorial A.card := by
        intro A
        induction A using Finset.induction_on with
        | empty =>
          have hsub : Subsingleton (({} : Finset (Finset (Fin n))) ↪ Fin k) :=
            ⟨fun f g => by ext x; exact (Finset.notMem_empty x.1 x.2).elim⟩
          have hne : Nonempty (({} : Finset (Finset (Fin n))) ↪ Fin k) :=
            ⟨⟨fun x => (Finset.notMem_empty x.1 x.2).elim, fun x => (Finset.notMem_empty x.1 x.2).elim⟩⟩
          simp [Fintype.card_unique]
        | @insert W A hWA ih =>
          rw [Finset.card_insert_of_notMem hWA, Nat.descFactorial_succ]
          -- Bijection `(insert W A ↪ Fin k) ≃ Σ f : (A ↪ Fin k), {c : Fin k // c ∉ range f}`!
          have hsigma_eq : ∀ (f₁ f₂ : ↥A ↪ Fin k) (hf : f₁ = f₂)
              (c₁ : {c : Fin k // c ∉ Finset.univ.image f₁})
              (c₂ : {c : Fin k // c ∉ Finset.univ.image f₂}),
              c₁.1 = c₂.1 →
              (⟨f₁, c₁⟩ : Σ f : (↥A ↪ Fin k), {c : Fin k // c ∉ Finset.univ.image f}) = ⟨f₂, c₂⟩ := by
            rintro f₁ _ rfl ⟨c₁, h1⟩ ⟨_, h2⟩ rfl; rfl
          let eEmb : (↥(insert W A) ↪ Fin k) ≃ Σ f : (↥A ↪ Fin k), {c : Fin k // c ∉ Finset.univ.image f} :=
            { toFun := fun g =>
                let f : ↥A ↪ Fin k := ⟨fun x => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩,
                  fun x y h => Subtype.ext (Subtype.mk.inj (g.injective h))⟩
                ⟨f, ⟨g ⟨W, Finset.mem_insert_self W A⟩, fun hm => by
                  rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
                  have hxeq : x.1 = W := Subtype.mk.inj (g.injective hx)
                  exact hWA (hxeq ▸ x.2)⟩⟩
              invFun := fun ⟨f, ⟨c, hc⟩⟩ =>
                ⟨fun x => if h : x.1 ∈ A then f ⟨x.1, h⟩ else c, fun x y hxy => by
                  dsimp only at hxy
                  by_cases hx : x.1 ∈ A <;> by_cases hy : y.1 ∈ A
                  · simp only [hx, hy, ↓reduceDIte] at hxy
                    exact Subtype.ext (Subtype.mk.inj (f.injective hxy))
                  · simp only [hx, hy, ↓reduceDIte] at hxy
                    exact (hc (Finset.mem_image.mpr ⟨⟨x.1, hx⟩, Finset.mem_univ _, hxy⟩)).elim
                  · simp only [hx, hy, ↓reduceDIte] at hxy
                    exact (hc (Finset.mem_image.mpr ⟨⟨y.1, hy⟩, Finset.mem_univ _, hxy.symm⟩)).elim
                  · rcases Finset.mem_insert.mp x.2 with hxW | hxA
                    · rcases Finset.mem_insert.mp y.2 with hyW | hyA
                      · exact Subtype.ext (hxW.trans hyW.symm)
                      · exact (hy hyA).elim
                    · exact (hx hxA).elim⟩
              left_inv := fun g => by
                apply Function.Embedding.ext; intro x
                change (if h : x.1 ∈ A then g ⟨x.1, Finset.mem_insert_of_mem h⟩
                  else g ⟨W, Finset.mem_insert_self W A⟩) = g x
                by_cases hx : x.1 ∈ A
                · simp only [hx, ↓reduceDIte]
                · rcases Finset.mem_insert.mp x.2 with hxW | hxA
                  · simp only [hx, ↓reduceDIte]
                    exact congrArg g (Subtype.ext hxW.symm)
                  · exact (hx hxA).elim
              right_inv := fun ⟨f, ⟨c, hc⟩⟩ => by
                dsimp only
                refine hsigma_eq _ f ?_ _ ⟨c, hc⟩ ?_
                · apply Function.Embedding.ext; intro x
                  change (if h : x.1 ∈ A then f ⟨x.1, h⟩ else c) = f x
                  simp only [x.2, ↓reduceDIte]
                · change (if h : W ∈ A then f ⟨W, h⟩ else c) = c
                  simp only [hWA, ↓reduceDIte] }
          rw [Fintype.card_congr eEmb, Fintype.card_sigma]
          have hfiber : ∀ f : A ↪ Fin k, Fintype.card {c : Fin k // c ∉ Finset.univ.image f} = k - A.card := by
            intro f
            rw [show Fintype.card {c : Fin k // c ∉ Finset.univ.image f}
                = (Finset.univ \ Finset.univ.image f).card by
                  rw [← Fintype.card_coe]; refine Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
                    fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩, fun _ => rfl, fun _ => rfl⟩]
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
              Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_coe]
          simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, ih]
          ring
      simpa [Emb, r] using hcard_emb 𝒮
    -- Fix a canonical bijection `eV : (Finset.univ \ V_S : Finset (Fin n)) ≃ Fin v_S`!
    let V_rem : Finset (Fin n) := Finset.univ \ V_S
    have hV_rem_card : V_rem.card = v_S := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    let eV : Fin v_S ≃ V_rem := (Fintype.equivFinOfCardEq (by simp [hV_rem_card])).symm
    -- For each `ι : 𝒮 ↪ Fin k`, fix a canonical bijection `eC ι : (Finset.univ \ range ι) ≃ Fin l_S`!
    let C_rem : (𝒮 ↪ Fin k) → Finset (Fin k) := fun ι => Finset.univ \ (Finset.univ.image ι)
    have hC_rem_card : ∀ ι : 𝒮 ↪ Fin k, (C_rem ι).card = l_S := by
      intro ι
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_coe]
    let eC : (ι : 𝒮 ↪ Fin k) → C_rem ι ≃ Fin l_S := fun ι =>
      Fintype.equivFinOfCardEq (by simp [hC_rem_card ι])
    -- Build an injective map from `T.filter (S_of σ = 𝒮)` into `Emb ×ˢ boundedColorings v_S l_S (a - 2)`
    -- that preserves `(restEdges σ).card = (monoEdges τ).card`!
    have hcol_inj : ∀ σ ∈ T.filter (fun σ => S_of σ = 𝒮),
        ∀ W : 𝒮, ∃! c : Fin k, c ∈ largeColors σ ∧ colorClassFinset σ c = W.1 := by
      intro σ hσ W
      have hS_eq : S_of σ = 𝒮 := (Finset.mem_filter.mp hσ).2
      have hW_mem : W.1 ∈ S_of σ := hS_eq.symm ▸ W.2
      rcases Finset.mem_image.mp hW_mem with ⟨c, hc, hcW⟩
      refine ⟨c, ⟨hc, hcW⟩, ?_⟩
      rintro c' ⟨hc', hc'W⟩
      have hne_W : W.1.Nonempty := by
        have h1 : 1 ≤ (colorClassFinset σ c).card := ((Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2.1 c).1
        rw [hcW] at h1
        exact Finset.card_pos.mp (by omega)
      rcases hne_W with ⟨v, hv⟩
      have hv1 : σ v = c := by
        have hv_c : v ∈ colorClassFinset σ c := hcW.symm ▸ hv
        exact (Finset.mem_filter.mp hv_c).2
      have hv2 : σ v = c' := by
        have hv_c' : v ∈ colorClassFinset σ c' := hc'W.symm ▸ hv
        exact (Finset.mem_filter.mp hv_c').2
      exact hv2.symm.trans hv1
    let toPair : (σ : Fin n → Fin k) → (hσ : σ ∈ T.filter (fun σ => S_of σ = 𝒮)) →
        (𝒮 ↪ Fin k) × (Fin v_S → Fin l_S) := fun σ hσ =>
      let ι : 𝒮 ↪ Fin k :=
        ⟨fun W => (hcol_inj σ hσ W).choose, by
          intro W₁ W₂ hEq
          dsimp only at hEq
          have h1 := (hcol_inj σ hσ W₁).choose_spec.1.2
          have h2 := (hcol_inj σ hσ W₂).choose_spec.1.2
          rw [hEq] at h1
          exact Subtype.ext (h1.symm.trans h2)⟩
      let τ : Fin v_S → Fin l_S := fun i =>
        let v := (eV i).1
        have hv_mem : σ v ∈ C_rem ι := by
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, fun him => ?_⟩
          rcases Finset.mem_image.mp him with ⟨W, _, hWι⟩
          have hclass : colorClassFinset σ (ι W) = W.1 := (hcol_inj σ hσ W).choose_spec.1.2
          have hvW : v ∈ W.1 := by
            rw [← hclass]; simp [colorClassFinset, hWι]
          have hv_not : v ∉ V_S := (Finset.mem_sdiff.mp (eV i).2).2
          exact hv_not (Finset.mem_biUnion.mpr ⟨W.1, W.2, hvW⟩)
        eC ι ⟨σ v, hv_mem⟩
      (ι, τ)
    -- Verify `toPair` lands in `Emb ×ˢ boundedColorings v_S l_S (a - 2)`, is injective, and preserves monoEdges card!
    have htoPair_mem : ∀ (σ : Fin n → Fin k) (hσ : σ ∈ T.filter (fun σ => S_of σ = 𝒮)),
        toPair σ hσ ∈ Emb ×ˢ boundedColorings v_S l_S (a - 2) := by
      intro σ hσ
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [boundedColorings, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun d => ?_⟩
      dsimp only [toPair]
      set ι : ↥𝒮 ↪ Fin k := (toPair σ hσ).1
      set c : Fin k := ((eC ι).symm d).1
      have hc_not_large : c ∉ largeColors σ := by
        intro hcL
        have hWmem : colorClassFinset σ c ∈ 𝒮 := by
          have hS_eq : S_of σ = 𝒮 := (Finset.mem_filter.mp hσ).2
          rw [← hS_eq]; exact Finset.mem_image.mpr ⟨c, hcL, rfl⟩
        have huniq := (hcol_inj σ hσ ⟨colorClassFinset σ c, hWmem⟩).choose_spec.2 c ⟨hcL, rfl⟩
        have hnot_img : c ∉ Finset.univ.image ι := (Finset.mem_sdiff.mp ((eC ι).symm d).2).2
        exact hnot_img (Finset.mem_image.mpr ⟨⟨colorClassFinset σ c, hWmem⟩, Finset.mem_univ _, huniq.symm⟩)
      have hcard_c : (colorClassFinset σ c).card ≤ a - 2 := by
        have hnot : ¬ (a - 1 ≤ (colorClassFinset σ c).card) := fun h =>
          hc_not_large (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
        omega
      have hcard_eq : (colorClassFinset (toPair σ hσ).2 d).card ≤ (colorClassFinset σ c).card := by
        refine Finset.card_le_card_of_injOn (fun i => (eV i).1) ?_ ?_
        · intro i hi
          have hdi : (toPair σ hσ).2 i = d := (Finset.mem_filter.mp hi).2
          have hv_mem : σ (eV i).1 ∈ C_rem ι := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
            rcases Finset.mem_image.mp hmem with ⟨W, _, hWι⟩
            have hclass : colorClassFinset σ (ι W) = W.1 := (hcol_inj σ hσ W).choose_spec.1.2
            have hvW : (eV i).1 ∈ W.1 := by
              rw [← hclass]; simp [colorClassFinset, hWι]
            exact (Finset.mem_sdiff.mp (eV i).2).2 (Finset.mem_biUnion.mpr ⟨W.1, W.2, hvW⟩)
          have hsub_eq : (⟨σ (eV i).1, hv_mem⟩ : C_rem ι) = (eC ι).symm d :=
            (eC ι).injective (by simpa [toPair, ι] using hdi)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val hsub_eq⟩
        · intro i₁ _ i₂ _ heq
          exact eV.injective (Subtype.ext heq)
      exact hcard_eq.trans hcard_c
    have htoPair_edges : ∀ (σ : Fin n → Fin k) (hσ : σ ∈ T.filter (fun σ => S_of σ = 𝒮)),
        (restEdges σ).card = (monoEdges (toPair σ hσ).2).card := by
      intro σ hσ
      set ι := (toPair σ hσ).1
      set τ := (toPair σ hσ).2
      have hC_eq : C_rem ι = Finset.univ \ largeColors σ := by
        ext c
        simp only [C_rem, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hnot hcL
          have hWmem : colorClassFinset σ c ∈ 𝒮 := by
            rw [← (Finset.mem_filter.mp hσ).2]; exact Finset.mem_image.mpr ⟨c, hcL, rfl⟩
          have huniq := (hcol_inj σ hσ ⟨colorClassFinset σ c, hWmem⟩).choose_spec.2 c ⟨hcL, rfl⟩
          exact hnot ⟨⟨colorClassFinset σ c, hWmem⟩, huniq.symm⟩
        · rintro hnot ⟨W, hW⟩
          have hmemL : ι W ∈ largeColors σ := (hcol_inj σ hσ W).choose_spec.1.1
          exact hnot (hW ▸ hmemL)
      have hrest_card : (restEdges σ).card
          = ∑ c ∈ C_rem ι, (colorClassFinset σ c).card.choose 2 := by
        rw [hC_eq]
        unfold restEdges
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun c _ => card_indepEdges _
        · intro c₁ _ c₂ _ hne
          change Disjoint (indepEdges (colorClassFinset σ c₁)) (indepEdges (colorClassFinset σ c₂))
          rw [Finset.disjoint_left]
          intro e he1 he2
          rw [mem_indepEdges_iff] at he1 he2
          induction e using Sym2.ind with
          | _ u v =>
            have h1 : σ u = c₁ := (Finset.mem_filter.mp (he1.2 u (Sym2.mem_mk_left u v))).2
            have h2 : σ u = c₂ := (Finset.mem_filter.mp (he2.2 u (Sym2.mem_mk_left u v))).2
            exact hne (h1.symm.trans h2)
      rw [hrest_card, card_monoEdges]
      rw [← Finset.sum_attach (C_rem ι)]
      refine (Fintype.sum_equiv (eC ι) _ _ fun c => ?_)
      congr 1
      -- Show `(colorClassFinset σ c.1).card = (colorClassFinset τ (eC ι c)).card`.
      refine Finset.card_bij (fun v hv => eV.symm ⟨v, ?_⟩) ?_ ?_ ?_
      · rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, fun hvS => ?_⟩
        change v ∈ 𝒮.biUnion id at hvS
        rcases Finset.mem_biUnion.mp hvS with ⟨W, hW, hvW⟩
        have hclass : colorClassFinset σ (ι ⟨W, hW⟩) = W := (hcol_inj σ hσ ⟨W, hW⟩).choose_spec.1.2
        have hv_col : σ v = ι ⟨W, hW⟩ := by
          have hv' : v ∈ colorClassFinset σ (ι ⟨W, hW⟩) := hclass.symm ▸ hvW
          exact (Finset.mem_filter.mp hv').2
        have hvc : σ v = c.1 := (Finset.mem_filter.mp hv).2
        have hnot_im : c.1 ∉ Finset.univ.image ι := (Finset.mem_sdiff.mp c.2).2
        exact hnot_im (Finset.mem_image.mpr ⟨⟨W, hW⟩, Finset.mem_univ _, by rw [← hv_col, hvc]⟩)
      · intro v hv
        unfold colorClassFinset
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [τ, toPair]
        congr 1
        apply Subtype.ext
        simpa [eV.apply_symm_apply] using (Finset.mem_filter.mp hv).2
      · intro v₁ _ v₂ _ heq
        have := congrArg (fun i => (eV i).1) heq
        simpa using this
      · intro i hi
        have hdi : τ i = eC ι c := (Finset.mem_filter.mp hi).2
        have hsub : (⟨σ (eV i).1, _⟩ : C_rem ι) = c := (eC ι).injective hdi
        refine ⟨(eV i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val hsub⟩, ?_⟩
        simp
    have htoPair_inj : ∀ σ₁ (h₁ : σ₁ ∈ T.filter (fun σ => S_of σ = 𝒮))
        σ₂ (h₂ : σ₂ ∈ T.filter (fun σ => S_of σ = 𝒮)),
        toPair σ₁ h₁ = toPair σ₂ h₂ → σ₁ = σ₂ := by
      intro σ₁ h₁ σ₂ h₂ heq
      have hι : (toPair σ₁ h₁).1 = (toPair σ₂ h₂).1 := congrArg Prod.fst heq
      have hτ : (toPair σ₁ h₁).2 = (toPair σ₂ h₂).2 := congrArg Prod.snd heq
      funext v
      by_cases hv : v ∈ V_S
      · rcases Finset.mem_biUnion.mp hv with ⟨W, hW, hvW⟩
        have hc1 : colorClassFinset σ₁ ((toPair σ₁ h₁).1 ⟨W, hW⟩) = W :=
          (hcol_inj σ₁ h₁ ⟨W, hW⟩).choose_spec.1.2
        have hc2 : colorClassFinset σ₂ ((toPair σ₂ h₂).1 ⟨W, hW⟩) = W :=
          (hcol_inj σ₂ h₂ ⟨W, hW⟩).choose_spec.1.2
        have hv1 : σ₁ v = (toPair σ₁ h₁).1 ⟨W, hW⟩ := by
          have hv' : v ∈ colorClassFinset σ₁ ((toPair σ₁ h₁).1 ⟨W, hW⟩) := hc1.symm ▸ hvW
          exact (Finset.mem_filter.mp hv').2
        have hv2 : σ₂ v = (toPair σ₂ h₂).1 ⟨W, hW⟩ := by
          have hv' : v ∈ colorClassFinset σ₂ ((toPair σ₂ h₂).1 ⟨W, hW⟩) := hc2.symm ▸ hvW
          exact (Finset.mem_filter.mp hv').2
        rw [hv1, hv2, hι]
      · have hv_rem : v ∈ V_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
        set i := eV.symm ⟨v, hv_rem⟩
        have hi_eq := congrFun hτ i
        dsimp only [toPair] at hi_eq
        have hcast : ∀ (ι₁ ι₂ : ↥𝒮 ↪ Fin k) (h : ι₁ = ι₂) (x₁ : ↥(C_rem ι₁)) (x₂ : ↥(C_rem ι₂)),
            eC ι₁ x₁ = eC ι₂ x₂ → x₁.1 = x₂.1 := by
          rintro ι₁ _ rfl x₁ x₂ hce
          exact congrArg Subtype.val ((eC ι₁).injective hce)
        have hv_eq : σ₁ (eV i).1 = σ₂ (eV i).1 := hcast _ _ hι _ _ hi_eq
        have hevi : (eV i).1 = v := by simp [i]
        rwa [hevi] at hv_eq
    -- Sum `(1 - p)^(restEdges σ).card` via the injection `toPair`!
    have hsum_le :
        ∑ σ ∈ T.filter (fun σ => S_of σ = 𝒮), (1 - p) ^ (restEdges σ).card
          ≤ (k.descFactorial r : ℝ)
              * gnpExp v_S p (fun H => (truncatedColoringCount H l_S (a - 2) : ℝ)) := by
      rw [show gnpExp v_S p (fun H => (truncatedColoringCount H l_S (a - 2) : ℝ))
          = ∑ τ ∈ boundedColorings v_S l_S (a - 2), (1 - p) ^ (monoEdges τ).card by
            simpa only [truncatedColoringCount, card_monoEdges] using
              gnpExp_coloringSubsetCount p (boundedColorings v_S l_S (a - 2))]
      have hprod_sum :
          (k.descFactorial r : ℝ) * ∑ τ ∈ boundedColorings v_S l_S (a - 2), (1 - p) ^ (monoEdges τ).card
            = ∑ p_pair ∈ Emb ×ˢ boundedColorings v_S l_S (a - 2), (1 - p) ^ (monoEdges p_pair.2).card := by
        rw [Finset.sum_product]
        dsimp only
        rw [Finset.sum_const, nsmul_eq_mul, hEmb_card]
      rw [hprod_sum]
      rw [← Finset.sum_attach (T.filter (fun σ => S_of σ = 𝒮))]
      let φ : {σ // σ ∈ T.filter (fun σ => S_of σ = 𝒮)} → (𝒮 ↪ Fin k) × (Fin v_S → Fin l_S) :=
        fun x => toPair x.1 x.2
      have hφ_inj : Function.Injective φ := fun x y h => Subtype.ext (htoPair_inj x.1 x.2 y.1 y.2 h)
      have hrew_im :
          ∑ x ∈ (T.filter (fun σ => S_of σ = 𝒮)).attach, (1 - p) ^ (restEdges x.1).card
            = ∑ y ∈ (T.filter (fun σ => S_of σ = 𝒮)).attach.image φ, (1 - p) ^ (monoEdges y.2).card := by
        rw [Finset.sum_image (fun x _ y _ h => hφ_inj h)]
        refine Finset.sum_congr rfl fun x _ => by rw [htoPair_edges x.1 x.2]
      rw [hrew_im]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg (by linarith) _
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      exact htoPair_mem x.1 x.2
    -- Divide by `k!` using `k.descFactorial r * l_S! = k!` and apply `gnpExp_unordered_truncated_le_exp_v3SInt`!
    have hdesc_eq : (k.descFactorial r : ℝ) / (k.factorial : ℝ) = 1 / (l_S.factorial : ℝ) := by
      have hnat : k.descFactorial r * (k - r).factorial = k.factorial := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ k)
        calc r.factorial * k.choose r * (k - r).factorial
            = k.choose r * r.factorial * (k - r).factorial := by ring
          _ = k.factorial := h
      have hR : (k.descFactorial r : ℝ) * (l_S.factorial : ℝ) = (k.factorial : ℝ) := by
        exact_mod_cast hnat
      have hl_ne : (l_S.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      field_simp [hfac_k_pos.ne', hl_ne]
      linarith
    have hbound_exp := gnpExp_unordered_truncated_le_exp_v3SInt (n := v_S) (k := l_S) (A₀ := a - 2)
      hp1 (by omega) hlS_pos hvS_pos hmean_S
    calc
      (1 / (k.factorial : ℝ)) * ∑ σ ∈ T.filter (fun σ => S_of σ = 𝒮), (1 - p) ^ (restEdges σ).card
          ≤ (1 / (k.factorial : ℝ)) * ((k.descFactorial r : ℝ)
              * gnpExp v_S p (fun H => (truncatedColoringCount H l_S (a - 2) : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((k.descFactorial r : ℝ) / (k.factorial : ℝ))
              * gnpExp v_S p (fun H => (truncatedColoringCount H l_S (a - 2) : ℝ)) := by ring
      _ = gnpExp v_S p (fun H => (truncatedColoringCount H l_S (a - 2) : ℝ)) / (l_S.factorial : ℝ) := by
            rw [hdesc_eq]; ring
      _ ≤ Real.exp (v3SInt (a - 2) (v3q p) v_S l_S) := hbound_exp
      _ = matchingWeight n k a q 𝒮 := rfl
  -- Step 3: Combine Step 1 and Step 2 to obtain exact `E[(∑ 1_𝒮 w_𝒮) / R] = 1`!
  have hfiber_sum :
      (1 / (k.factorial : ℝ)) *
          ∑ σ ∈ T, (1 - p) ^ (restEdges σ).card *
            gnpExp n p (fun G => if matchingIndep G (S_of σ) then 1 / R G else 0)
        ≤ ∑ 𝒮 ∈ allTwoLayerMatchings n a m_cap,
            matchingWeight n k a q 𝒮 *
              gnpExp n p (fun G => if matchingIndep G 𝒮 then 1 / R G else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := S_of) (t := allTwoLayerMatchings n a m_cap) hS_mem]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun 𝒮 h𝒮 => ?_
    have hconst :
        ∑ σ ∈ T.filter (fun σ => S_of σ = 𝒮),
            (1 - p) ^ (restEdges σ).card *
              gnpExp n p (fun G => if matchingIndep G (S_of σ) then 1 / R G else 0)
          = (∑ σ ∈ T.filter (fun σ => S_of σ = 𝒮), (1 - p) ^ (restEdges σ).card)
              * gnpExp n p (fun G => if matchingIndep G 𝒮 then 1 / R G else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
    rw [hconst, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (hfiber_bound 𝒮 h𝒮) ?_
    refine gnpExp_nonneg hp0 hp1.le fun G => ?_
    by_cases h : matchingIndep G 𝒮
    · simp only [h, ↓reduceIte]; exact div_nonneg zero_le_one (v3Rk_pos n k a m_cap q G).le
    · simp [h]
  have htot_eq_one :
      ∑ 𝒮 ∈ allTwoLayerMatchings n a m_cap,
          matchingWeight n k a q 𝒮 *
            gnpExp n p (fun G => if matchingIndep G 𝒮 then 1 / R G else 0)
        = 1 := by
    unfold gnpExp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpt : ∀ G : SimpleGraph (Fin n),
        ∑ 𝒮 ∈ allTwoLayerMatchings n a m_cap,
            matchingWeight n k a q 𝒮 * (gnpWeight n p G * if matchingIndep G 𝒮 then 1 / R G else 0)
          = gnpWeight n p G := by
      intro G
      have h1 :
          ∑ 𝒮 ∈ allTwoLayerMatchings n a m_cap,
              matchingWeight n k a q 𝒮 * (gnpWeight n p G * if matchingIndep G 𝒮 then 1 / R G else 0)
            = gnpWeight n p G * (1 / R G) *
                ∑ 𝒮 ∈ (allTwoLayerMatchings n a m_cap).filter (matchingIndep G),
                  matchingWeight n k a q 𝒮 := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun 𝒮 _ => ?_
        by_cases h : matchingIndep G 𝒮
        · simp only [h, ↓reduceIte]; ring
        · simp [h]
      rw [h1, ← v3Rk_eq_sum_filter n k a m_cap q G]
      have hR_ne : R G ≠ 0 := (v3Rk_pos n k a m_cap q G).ne'
      dsimp only [R] at hR_ne ⊢
      field_simp [hR_ne]
    rw [Finset.sum_congr rfl fun G _ => hpt G, sum_gnpWeight]
  exact hstep1.trans (hfiber_sum.trans htot_eq_one.le)

/-- **Tilted-EGF Tail Bound for Colorings with `> m_cap` Large Classes:**
For `a ≥ 3`, `k ≥ 1`, `n ≥ 1`, `(n : ℝ) / k < a - 2`, using the cap-`(a - 2)` saddle tilt `ν`:
the expected unordered number of proper `k`-colorings with all classes `≤ a` and strictly more
than `m_cap` classes of size `∈ {a - 1, a}` is at most
`exp(S_{a-2}(n, k)) * ∑_{j = m_cap + 1}^{k} C(k, j) * (π_a + π_{a-1})^j`. -/
theorem gnpExp_manyLargeClasses_le {n k a m_cap : ℕ} {p : ℝ}
    (hp1 : p < 1) (ha3 : 3 ≤ a) (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    (hsA : (n : ℝ) / (k : ℝ) < ((a - 2 : ℕ) : ℝ)) :
    let q := v3q p
    let s := (n : ℝ) / (k : ℝ)
    let π_hi := v3PiExtrap (a - 2) q s a + v3PiExtrap (a - 2) q s (a - 1)
    let ManyLarge : Finset (Fin n → Fin k) :=
      (boundedColorings n k a).filter fun σ =>
        m_cap < (Finset.univ.filter fun c : Fin k => a - 1 ≤ (colorClassFinset σ c).card).card
    gnpExp n p (fun G => (coloringSubsetCount ManyLarge G : ℝ) / (k.factorial : ℝ))
      ≤ Real.exp (v3SInt (a - 2) q n k) *
          ∑ j ∈ Finset.Icc (m_cap + 1) k, (k.choose j : ℝ) * π_hi ^ j := by
  intro q s π_hi ManyLarge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hν_pos : 0 < v3SaddleNu (a - 2) q s :=
    (v3SaddleNu_spec (by omega) q (div_pos hn_pos hk_pos) hsA).1
  set ν := v3SaddleNu (a - 2) q s
  have hZ_pos : 0 < tiltedZ (a - 2) ν q := tiltedZ_pos (a - 2) hν_pos q
  have hfac_n_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac_k_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  -- Express `gnpExp` directly as sum over `σ ∈ ManyLarge` of `(1 - p)^{|monoEdges σ|} / k!`.
  have hexp_eq :
      gnpExp n p (fun G => (coloringSubsetCount ManyLarge G : ℝ) / (k.factorial : ℝ))
        = (∑ σ ∈ ManyLarge, (1 - p) ^ (monoEdges σ).card) / (k.factorial : ℝ) := by
    have h1 : (fun G => (coloringSubsetCount ManyLarge G : ℝ) / (k.factorial : ℝ))
        = fun G => (1 / (k.factorial : ℝ)) * (coloringSubsetCount ManyLarge G : ℝ) := by
      ext G; ring
    rw [h1, gnpExp_mul_const, gnpExp_coloringSubsetCount]
    simp_rw [card_monoEdges]
    ring
  rw [hexp_eq]
  -- Group `σ ∈ ManyLarge` by its size profile `α : Fin k → Fin (a + 1)` with `∑ α = n` and `|{c | a - 1 ≤ α c}| > m_cap`.
  let prof : (Fin n → Fin k) → (Fin k → Fin (a + 1)) := fun σ c =>
    ⟨min ((colorClassFinset σ c).card) a, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let GoodProf : Finset (Fin k → Fin (a + 1)) :=
    Finset.univ.filter fun α =>
      (∑ c : Fin k, (α c).1 = n) ∧
      m_cap < (Finset.univ.filter fun c : Fin k => a - 1 ≤ (α c).1).card
  have hprof_mem : ∀ σ ∈ ManyLarge, prof σ ∈ GoodProf := by
    intro σ hσ
    have h1 := (Finset.mem_filter.mp hσ).1
    have h2 := (Finset.mem_filter.mp hσ).2
    have hbdd : ∀ c : Fin k, (colorClassFinset σ c).card ≤ a := (Finset.mem_filter.mp h1).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hsum : ∑ c : Fin k, (colorClassFinset σ c).card = n := by
        have hbi : (Finset.univ : Finset (Fin k)).biUnion (fun c => colorClassFinset σ c) = Finset.univ := by
          ext v; simp [colorClassFinset]
        have hcard := congrArg Finset.card hbi
        rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hcard
        · exact hcard
        · intro c₁ _ c₂ _ hne
          change Disjoint (colorClassFinset σ c₁) (colorClassFinset σ c₂)
          rw [Finset.disjoint_left]; intro v hv₁ hv₂
          exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
      have heq : ∀ c : Fin k, (prof σ c).1 = (colorClassFinset σ c).card := fun c =>
        Nat.min_eq_left (hbdd c)
      simpa [heq] using hsum
    · have heq : (Finset.univ.filter fun c : Fin k => a - 1 ≤ (prof σ c).1)
          = Finset.univ.filter fun c : Fin k => a - 1 ≤ (colorClassFinset σ c).card := by
        ext c; simp [prof, Nat.min_eq_left (hbdd c)]
      rwa [heq]
  have hsum_prof :
      ∑ σ ∈ ManyLarge, (1 - p) ^ (monoEdges σ).card
        ≤ (n.factorial : ℝ) / ν ^ n *
            ∑ α ∈ GoodProf, ∏ c : Fin k, tiltedWeight ν q (α c).1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := prof) (t := GoodProf) hprof_mem]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α hα => ?_
    have hα_sum : ∑ c : Fin k, (α c).1 = n := (Finset.mem_filter.mp hα).2.1
    -- Every `σ` in the fiber has `colorClassFinset σ c` of cardinality `(α c).1`,
    -- and the fiber has size `≤ n! / ∏ (α c)!`!
    have hsub_prof :
        ManyLarge.filter (fun σ => prof σ = α)
          ⊆ Finset.univ.filter (fun σ : Fin n → Fin k => ∀ c : Fin k, (colorClassFinset σ c).card = (α c).1) := by
      intro σ hσ
      have h1 := (Finset.mem_filter.mp hσ).1
      have h2 := (Finset.mem_filter.mp hσ).2
      have hbdd : ∀ c : Fin k, (colorClassFinset σ c).card ≤ a :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
      have hc := congrArg (fun f : Fin k → Fin (a + 1) => (f c).1) h2
      simpa [prof, Nat.min_eq_left (hbdd c)] using hc
    have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin k => ∀ c : Fin k, (colorClassFinset σ c).card = (α c).1),
        (1 - p) ^ (monoEdges σ).card = ∏ c : Fin k, (1 - p) ^ ((α c).1.choose 2) := by
      intro σ hσ
      have hc := (Finset.mem_filter.mp hσ).2
      rw [card_monoEdges, Finset.prod_pow_eq_pow_sum]
      congr 1; exact Finset.sum_congr rfl fun c _ => by rw [hc c]
    calc
      ∑ σ ∈ ManyLarge.filter (fun σ => prof σ = α), (1 - p) ^ (monoEdges σ).card
          ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin k => ∀ c : Fin k, (colorClassFinset σ c).card = (α c).1),
              (1 - p) ^ (monoEdges σ).card :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_prof fun _ _ _ => pow_nonneg (by linarith) _
      _ = (n.factorial : ℝ) / ν ^ n * ∏ c : Fin k, tiltedWeight ν q (α c).1 := by
            -- Reuse `sum_boundedColorings_profile_eq_tilted`!
            have hcard_mult :
                ((Finset.univ.filter (fun σ : Fin n → Fin k => ∀ c : Fin k, (colorClassFinset σ c).card = (α c).1)).card : ℝ)
                  * (∏ c : Fin k, ((α c).1.factorial : ℝ)) = (n.factorial : ℝ) := by
              have h := card_maps_with_profile_mul_prod_factorial (fun c => (α c).1) hα_sum
              exact_mod_cast h
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            have hprod_w :
                ∏ c : Fin k, tiltedWeight ν q (α c).1
                  = ν ^ n * (∏ c : Fin k, (1 - p) ^ ((α c).1.choose 2))
                      / ∏ c : Fin k, ((α c).1.factorial : ℝ) := by
              have htw : ∀ c : Fin k,
                  tiltedWeight ν q (α c).1
                    = (ν ^ (α c).1 * (1 - p) ^ ((α c).1.choose 2)) / ((α c).1.factorial : ℝ) := fun c => by
                have := tiltedWeight_eq_one_sub_p (ν := ν) hp1 (α c).1
                dsimp only [q]
                rw [v3q, this]; ring
              simp_rw [htw, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hα_sum]
            rw [hprod_w]
            have hprod_fac_ne : (∏ c : Fin k, ((α c).1.factorial : ℝ)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun c _ => Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
            have hν_ne : ν ^ n ≠ 0 := (pow_pos hν_pos n).ne'
            field_simp [hν_ne, hprod_fac_ne]
            nlinarith [hcard_mult]
  -- Drop the sum constraint `∑ α = n` and normalize by `tiltedZ (a - 2) ν q ^ k`:
  let AllMany : Finset (Fin k → Fin (a + 1)) :=
    Finset.univ.filter fun α =>
      m_cap < (Finset.univ.filter fun c : Fin k => a - 1 ≤ (α c).1).card
  have hGood_sub : GoodProf ⊆ AllMany := fun α hα =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2.2⟩
  -- For any `α : Fin k → Fin (a + 1)`, partition by the set `L = {c | a - 1 ≤ α c}` of size `j ∈ [m_cap + 1, k]`:
  have hAll_eq :
      (∑ α ∈ AllMany, ∏ c : Fin k, (tiltedWeight ν q (α c).1 / tiltedZ (a - 2) ν q))
        = ∑ j ∈ Finset.Icc (m_cap + 1) k, (k.choose j : ℝ) * π_hi ^ j := by
    let L_of : (Fin k → Fin (a + 1)) → Finset (Fin k) := fun α =>
      Finset.univ.filter fun c : Fin k => a - 1 ≤ (α c).1
    let BigSets : Finset (Finset (Fin k)) :=
      Finset.univ.powerset.filter fun L => m_cap < L.card
    have hL_mem : ∀ α ∈ AllMany, L_of α ∈ BigSets := fun α hα =>
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), (Finset.mem_filter.mp hα).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := L_of) (t := BigSets) hL_mem]
    -- For each fixed `L ⊆ Fin k`, the sum over `α` with `L_of α = L` factors over `c : Fin k`:
    -- for `c ∈ L`, `α c ∈ {a - 1, a}` sums to `π_hi`; for `c ∉ L`, `α c ∈ {0, ..., a - 2}` sums to `1`!
    have hL_eval : ∀ L ∈ BigSets,
        ∑ α ∈ AllMany.filter (fun α => L_of α = L),
            ∏ c : Fin k, (tiltedWeight ν q (α c).1 / tiltedZ (a - 2) ν q)
          = π_hi ^ L.card := by
      intro L hL
      have hL_gt : m_cap < L.card := (Finset.mem_filter.mp hL).2
      let dom : Fin k → Finset (Fin (a + 1)) := fun c =>
        if c ∈ L then Finset.univ.filter (fun x : Fin (a + 1) => a - 1 ≤ x.1)
        else Finset.univ.filter (fun x : Fin (a + 1) => x.1 ≤ a - 2)
      have hfilt_eq : AllMany.filter (fun α => L_of α = L) = Fintype.piFinset dom := by
        ext α
        simp only [AllMany, L_of, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, dom]
        constructor
        · rintro ⟨_, rfl⟩ c
          by_cases hc : c ∈ Finset.univ.filter fun c : Fin k => a - 1 ≤ (α c).1
          · simp only [hc, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (Finset.mem_filter.mp hc).2
          · simp only [hc, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
            have hnot : ¬ (a - 1 ≤ (α c).1) := fun h => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
            omega
        · intro hdom
          have hLeq : (Finset.univ.filter fun c : Fin k => a - 1 ≤ (α c).1) = L := by
            ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hc := hdom c
            by_cases hmem : c ∈ L
            · simp only [hmem, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hc
              exact ⟨fun _ => hmem, fun _ => hc⟩
            · simp only [hmem, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hc
              exact ⟨fun h => (by omega : False).elim, fun h => (hmem h).elim⟩
          exact ⟨hLeq.symm ▸ hL_gt, hLeq⟩
      rw [hfilt_eq, ← Finset.prod_univ_sum (t := dom) (f := fun _ x => tiltedWeight ν q x.1 / tiltedZ (a - 2) ν q)]
      have hfactor : ∀ c : Fin k,
          (∑ x ∈ dom c, tiltedWeight ν q x.1 / tiltedZ (a - 2) ν q) = if c ∈ L then π_hi else 1 := by
        intro c
        dsimp only [dom]
        split_ifs with hc
        · -- Sum over `{a - 1, a}` equals `π_hi`:
          let xa : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
          let xb : Fin (a + 1) := ⟨a - 1, by omega⟩
          have hset : Finset.univ.filter (fun x : Fin (a + 1) => a - 1 ≤ x.1) = {xa, xb} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff, xa, xb]
            have hx := x.2; omega
          have hne : xa ≠ xb := by simp [Fin.ext_iff, xa, xb]; omega
          rw [hset, Finset.sum_pair hne]
          rfl
        · -- Sum over `{0, ..., a - 2}` equals `1`:
          have hsum_range :
              ∑ x ∈ Finset.univ.filter (fun x : Fin (a + 1) => x.1 ≤ a - 2),
                  tiltedWeight ν q x.1 / tiltedZ (a - 2) ν q
                = ∑ i ∈ Finset.range ((a - 2) + 1), tiltedPMF (a - 2) ν q i := by
            refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
            · intro x hx; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hx).2; omega
            · intro x₁ _ x₂ _ h; exact Fin.ext h
            · intro i hi
              have hi_le : i ≤ a - 2 := by rw [Finset.mem_range] at hi; omega
              exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_le⟩, rfl⟩
            · intro x hx
              have hle : x.1 ≤ a - 2 := (Finset.mem_filter.mp hx).2
              simp [tiltedPMF, hle]
          rw [hsum_range, tiltedPMF_sum_eq_one (a - 2) hν_pos q]
      rw [Finset.prod_congr rfl fun c _ => hfactor c, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
      congr 1
      have : Finset.univ.filter (fun c : Fin k => c ∈ L) = L := by ext c; simp
      rw [this]
    rw [Finset.sum_congr rfl hL_eval]
    -- Group `BigSets` by `L.card ∈ Icc (m_cap + 1) k`!
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc (m_cap + 1) k)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj_gt : m_cap < j := by rw [Finset.mem_Icc] at hj; omega
      have hflt : BigSets.filter (fun L => L.card = j) = (Finset.univ : Finset (Fin k)).powersetCard j := by
        ext L
        simp only [BigSets, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hsub, _⟩, rfl⟩; exact ⟨hsub, rfl⟩
        · rintro ⟨hsub, rfl⟩; exact ⟨⟨hsub, hj_gt⟩, rfl⟩
      rw [hflt, Finset.sum_congr rfl fun L hL => by rw [(Finset.mem_powersetCard.mp hL).2],
        Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro L hL
      rw [Finset.mem_Icc]
      have hgt : m_cap < L.card := (Finset.mem_filter.mp hL).2
      have hle : L.card ≤ k := by
        calc L.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = k := Fintype.card_fin k
      omega
  -- Combine with `exp(v3SInt (a - 2) q n k) = (n! / k!) * Z^k / ν^n`!
  have hrhs_eq :
      Real.exp (v3SInt (a - 2) q n k)
        = (n.factorial : ℝ) / (k.factorial : ℝ) * (tiltedZ (a - 2) ν q) ^ k / ν ^ n := by
    unfold v3SInt v3Legendre
    rw [Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log hfac_n_pos, Real.exp_log hfac_k_pos,
      Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log hZ_pos, Real.exp_log hν_pos]
    ring
  rw [hrhs_eq, ← hAll_eq]
  have hsum_drop :
      ∑ α ∈ GoodProf, ∏ c : Fin k, tiltedWeight ν q (α c).1
        ≤ (tiltedZ (a - 2) ν q) ^ k *
            ∑ α ∈ AllMany, ∏ c : Fin k, (tiltedWeight ν q (α c).1 / tiltedZ (a - 2) ν q) := by
    rw [Finset.mul_sum]
    have hterm_eq : ∀ α : Fin k → Fin (a + 1),
        (tiltedZ (a - 2) ν q) ^ k * ∏ c : Fin k, (tiltedWeight ν q (α c).1 / tiltedZ (a - 2) ν q)
          = ∏ c : Fin k, tiltedWeight ν q (α c).1 := by
      intro α
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      field_simp [(pow_pos hZ_pos k).ne']
    simp_rw [hterm_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hGood_sub fun α _ _ =>
      Finset.prod_nonneg fun c _ => (tiltedWeight_pos hν_pos q _).le
  calc
    (∑ σ ∈ ManyLarge, (1 - p) ^ (monoEdges σ).card) / (k.factorial : ℝ)
        ≤ ((n.factorial : ℝ) / ν ^ n * ∑ α ∈ GoodProf, ∏ c : Fin k, tiltedWeight ν q (α c).1)
            / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_right hsum_prof hfac_k_pos.le
    _ ≤ ((n.factorial : ℝ) / ν ^ n * ((tiltedZ (a - 2) ν q) ^ k *
            ∑ α ∈ AllMany, ∏ c : Fin k, (tiltedWeight ν q (α c).1 / tiltedZ (a - 2) ν q)))
            / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_drop (by positivity)) hfac_k_pos.le
    _ = (n.factorial : ℝ) / (k.factorial : ℝ) * (tiltedZ (a - 2) ν q) ^ k / ν ^ n *
          ∑ α ∈ AllMany, ∏ c : Fin k, (tiltedWeight ν q (α c).1 / tiltedZ (a - 2) ν q) := by ring

/-- **Lemma 12.2 Consequence (`eq:v3-tl-lower`):**
For every `η > 0`, `P(χ(G) ≤ k) ≤ P(ℜ_k(G) ≥ η) + η + μ_{a+1} + overflow_tail`. -/
theorem gnpProb_chromaticNumber_le_of_v3Rk {n k a m_cap : ℕ} {p η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hη : 0 < η)
    (ha3 : 3 ≤ a) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hm_lt_k : m_cap < k) (ham_lt_n : a * m_cap < n)
    (hmean_lt : ∀ r ≤ m_cap, ∀ y ≤ a * r,
      ((n - y : ℕ) : ℝ) / ((k - r : ℕ) : ℝ) < ((a - 2 : ℕ) : ℝ)) :
    let q := v3q p
    let s := (n : ℝ) / (k : ℝ)
    let π_hi := v3PiExtrap (a - 2) q s a + v3PiExtrap (a - 2) q s (a - 1)
    gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞))
      ≤ gnpProb n p (fun G => η ≤ v3Rk n k a m_cap q G)
        + η
        + v3Mu n p (a + 1)
        + Real.exp (v3SInt (a - 2) q n k) *
            ∑ j ∈ Finset.Icc (m_cap + 1) k, (k.choose j : ℝ) * π_hi ^ j := by
  intro q s π_hi
  let ManyLarge : Finset (Fin n → Fin k) :=
    (boundedColorings n k a).filter fun σ =>
      m_cap < (Finset.univ.filter fun c : Fin k => a - 1 ≤ (colorClassFinset σ c).card).card
  -- Event decomposition: if `χ(G) ≤ k`, then either `∃` independent `(a+1)`-set, OR
  -- `∃` surjective proper `k`-coloring with classes `≤ a` and `> m_cap` large classes (so `coloringSubsetCount ManyLarge G ≥ k!`),
  -- OR `1 ≤ v3ZkTrunc G`, in which case either `η ≤ v3Rk G` or `1 ≤ v3ZkTrunc G ∧ v3Rk G < η`!
  have hsub_ev : ∀ G : SimpleGraph (Fin n), G.chromaticNumber ≤ (k : ℕ∞) →
      (η ≤ v3Rk n k a m_cap q G) ∨
      (1 ≤ v3ZkTrunc n k a m_cap G ∧ v3Rk n k a m_cap q G < η) ∨
      (1 ≤ indepSetCount G (a + 1)) ∨
      ((k.factorial : ℝ) ≤ (coloringSubsetCount ManyLarge G : ℝ)) := by
    intro G hchi
    by_cases hR : η ≤ v3Rk n k a m_cap q G
    · exact Or.inl hR
    · push Not at hR
      by_cases hI : 1 ≤ indepSetCount G (a + 1)
      · exact Or.inr (Or.inr (Or.inl hI))
      · push Not at hI
        have hno_a1 : ∀ S : Finset (Fin n), S.card = a + 1 → ¬ isIndepSet G S := by
          intro S hSc hS
          have hpos : 0 < indepSetCount G (a + 1) := by
            unfold indepSetCount
            exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩, hS⟩⟩
          omega
        have hcol : G.Colorable k := (chromaticNumber_le_iff_colorable_bridge G).mp hchi
        rcases hcol with ⟨C⟩
        have hbdd : ∀ c : Fin k, (colorClassFinset (fun v => C v) c).card ≤ a := by
          intro c
          by_contra hgt; push Not at hgt
          rcases Finset.exists_subset_card_eq hgt with ⟨S, hSc, hcardS⟩
          apply hno_a1 S hcardS
          intro u hu v hv hadj
          have h1 : C u = c := (Finset.mem_filter.mp (hSc hu)).2
          have h2 : C v = c := (Finset.mem_filter.mp (hSc hv)).2
          exact C.valid hadj (h1.trans h2.symm)
        obtain ⟨τ, hprop, hsurj, hτ_bdd⟩ :=
          exists_surjective_properMap_of_bounded hkn (by omega : 1 ≤ a) (fun v => C v)
            (fun _ _ hadj => C.valid hadj) hbdd
        -- Permuting colors of `τ` gives `k!` distinct proper `k`-colorings with the same class-size multiset!
        let permMap : Equiv.Perm (Fin k) → (Fin n → Fin k) := fun π v => π (τ v)
        have hperm_inj : Function.Injective permMap := by
          intro π₁ π₂ heq
          apply Equiv.ext; intro c
          rcases hsurj c with ⟨v, rfl⟩
          exact congrFun heq v
        have hperm_class : ∀ π : Equiv.Perm (Fin k), ∀ c : Fin k,
            colorClassFinset (permMap π) c = colorClassFinset τ (π.symm c) := by
          intro π c; ext v
          simp only [colorClassFinset, permMap, Finset.mem_filter, Finset.mem_univ, true_and]
          exact π.eq_symm_apply.symm
        have hperm_prop : ∀ π : Equiv.Perm (Fin k), isProperMap G (permMap π) := by
          intro π u v hadj hEq
          exact hprop u v hadj (π.injective hEq)
        have hperm_large : ∀ π : Equiv.Perm (Fin k),
            (Finset.univ.filter fun c : Fin k => a - 1 ≤ (colorClassFinset (permMap π) c).card).card
              = (Finset.univ.filter fun c : Fin k => a - 1 ≤ (colorClassFinset τ c).card).card := by
          intro π
          refine Finset.card_bij (fun c _ => π.symm c) ?_ ?_ ?_
          · intro c hc
            rw [Finset.mem_filter, hperm_class] at hc
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩
          · intro c₁ _ c₂ _ h; exact π.symm.injective h
          · intro c hc
            refine ⟨π c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
            rw [hperm_class, Equiv.symm_apply_apply]
            exact (Finset.mem_filter.mp hc).2
        by_cases hmany : m_cap < (Finset.univ.filter fun c : Fin k => a - 1 ≤ (colorClassFinset τ c).card).card
        · right; right; right
          have hsub_many : Finset.univ.image permMap ⊆ ManyLarge.filter (isProperMap G) := by
            intro σ hσ
            rcases Finset.mem_image.mp hσ with ⟨π, _, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩, ?_⟩, hperm_prop π⟩
            · rw [hperm_class]; exact hτ_bdd _
            · rw [hperm_large]; exact hmany
          have hcard := Finset.card_le_card hsub_many
          rw [Finset.card_image_of_injective _ hperm_inj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard
          exact_mod_cast hcard
        · push Not at hmany
          right; left
          refine ⟨?_, hR⟩
          unfold v3ZkTrunc
          rw [one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos k))]
          have hsub_tr : Finset.univ.image permMap ⊆ (truncatedLargeColorings n k a m_cap).filter (isProperMap G) := by
            intro σ hσ
            rcases Finset.mem_image.mp hσ with ⟨π, _, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_, ?_⟩, hperm_prop π⟩
            · rw [hperm_class]
              refine ⟨?_, hτ_bdd _⟩
              rcases hsurj (π.symm c) with ⟨v, hv⟩
              exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
            · rw [hperm_large]; exact hmany
          have hcard := Finset.card_le_card hsub_tr
          rw [Finset.card_image_of_injective _ hperm_inj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard
          exact_mod_cast hcard
  -- Union bound over the 4 events:
  have h1 := gnpProb_mono hp0 hp1.le hsub_ev
  have hu1 := gnpProb_union_le hp0 hp1.le (fun G => η ≤ v3Rk n k a m_cap q G)
    (fun G => (1 ≤ v3ZkTrunc n k a m_cap G ∧ v3Rk n k a m_cap q G < η) ∨
              (1 ≤ indepSetCount G (a + 1)) ∨
              ((k.factorial : ℝ) ≤ (coloringSubsetCount ManyLarge G : ℝ)))
  have hu2 := gnpProb_union_le hp0 hp1.le
    (fun G => 1 ≤ v3ZkTrunc n k a m_cap G ∧ v3Rk n k a m_cap q G < η)
    (fun G => (1 ≤ indepSetCount G (a + 1)) ∨
              ((k.factorial : ℝ) ≤ (coloringSubsetCount ManyLarge G : ℝ)))
  have hu3 := gnpProb_union_le hp0 hp1.le
    (fun G => 1 ≤ indepSetCount G (a + 1))
    (fun G => (k.factorial : ℝ) ≤ (coloringSubsetCount ManyLarge G : ℝ))
  -- Bound Event 2 by `η * E[Z_k / R_k] ≤ η`:
  have hE2 : gnpProb n p (fun G => 1 ≤ v3ZkTrunc n k a m_cap G ∧ v3Rk n k a m_cap q G < η) ≤ η := by
    have hm := gnpExp_markov (n := n) hp0 hp1.le (t := 1 / η) (one_div_pos.mpr hη)
      (fun G => v3ZkTrunc n k a m_cap G / v3Rk n k a m_cap q G)
      (fun G => div_nonneg (v3ZkTrunc_nonneg n k a m_cap G) (v3Rk_pos n k a m_cap q G).le)
    have hmono : gnpProb n p (fun G => 1 ≤ v3ZkTrunc n k a m_cap G ∧ v3Rk n k a m_cap q G < η)
        ≤ gnpProb n p (fun G => 1 / η ≤ v3ZkTrunc n k a m_cap G / v3Rk n k a m_cap q G) := by
      refine gnpProb_mono hp0 hp1.le fun G ⟨hZ, hR⟩ => ?_
      have hRpos := v3Rk_pos n k a m_cap q G
      calc 1 / η ≤ 1 / v3Rk n k a m_cap q G := one_div_le_one_div_of_le hRpos hR.le
        _ ≤ v3ZkTrunc n k a m_cap G / v3Rk n k a m_cap q G := div_le_div_of_nonneg_right hZ hRpos.le
    have hnorm := gnpExp_v3ZkTrunc_div_v3Rk_le_one (n := n) (k := k) (a := a) (m_cap := m_cap)
      hp0 hp1 ha3 hk1 hm_lt_k ham_lt_n hmean_lt
    calc
      gnpProb n p (fun G => 1 ≤ v3ZkTrunc n k a m_cap G ∧ v3Rk n k a m_cap q G < η)
          ≤ gnpExp n p (fun G => v3ZkTrunc n k a m_cap G / v3Rk n k a m_cap q G) / (1 / η) :=
            hmono.trans hm
      _ = η * gnpExp n p (fun G => v3ZkTrunc n k a m_cap G / v3Rk n k a m_cap q G) := by
            field_simp [hη.ne']
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hnorm hη.le
      _ = η := mul_one η
  -- Bound Event 3 by `μ_{a+1}`:
  have hE3 : gnpProb n p (fun G => 1 ≤ indepSetCount G (a + 1)) ≤ v3Mu n p (a + 1) := by
    rw [v3Mu_eq_gnpExp]
    have hm := gnpExp_markov (n := n) hp0 hp1.le (t := (1 : ℝ)) zero_lt_one
      (fun G => (indepSetCount G (a + 1) : ℝ)) (fun G => Nat.cast_nonneg _)
    rw [div_one] at hm
    exact (gnpProb_mono hp0 hp1.le fun G h => by exact_mod_cast h).trans hm
  -- Bound Event 4 by `gnpExp_manyLargeClasses_le`:
  have hE4 : gnpProb n p (fun G => (k.factorial : ℝ) ≤ (coloringSubsetCount ManyLarge G : ℝ))
      ≤ Real.exp (v3SInt (a - 2) q n k) *
          ∑ j ∈ Finset.Icc (m_cap + 1) k, (k.choose j : ℝ) * π_hi ^ j := by
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hm := gnpExp_markov (n := n) hp0 hp1.le (t := (1 : ℝ)) zero_lt_one
      (fun G => (coloringSubsetCount ManyLarge G : ℝ) / (k.factorial : ℝ)) (fun G => by positivity)
    rw [div_one] at hm
    have hmono : gnpProb n p (fun G => (k.factorial : ℝ) ≤ (coloringSubsetCount ManyLarge G : ℝ))
        ≤ gnpProb n p (fun G => 1 ≤ (coloringSubsetCount ManyLarge G : ℝ) / (k.factorial : ℝ)) :=
      gnpProb_mono hp0 hp1.le fun G h => (one_le_div hfac_pos).mpr h
    have htail := gnpExp_manyLargeClasses_le (n := n) (k := k) (a := a) (m_cap := m_cap)
      hp1 ha3 hk1 (by omega) (by simpa using hmean_lt 0 (Nat.zero_le _) 0 (by simp))
    exact hmono.trans (hm.trans htail)
  linarith

/-! ### Part 3: Section 12.4 & Remark 12.2 — Location, Two-Layer Scale Bounds, and Strip Check -/

/-- Elementary inequality: `log(1 + x)^2 < x` for all `x > 0`. -/
theorem sq_log_one_add_lt {x : ℝ} (hx : 0 < x) :
    (Real.log (1 + x)) ^ 2 < x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : 1 + x < Real.exp (Real.sqrt x) := by
    have hexp := Real.sum_le_exp_of_nonneg hsq.le 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    have hx_eq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
    -- `1 + √x + x/2 + x√x/6 > 1 + x`? Check `√x - x/2 + x√x/6 = √x * (1 - √x/2 + x/6) = √x * ((√x - 3/2)^2/6 + 5/8) > 0`!
    have hpos : 0 < Real.sqrt x * (1 - Real.sqrt x / 2 + x / 6) := by
      refine mul_pos hsq ?_
      have : 1 - Real.sqrt x / 2 + x / 6 = (Real.sqrt x - 3 / 2) ^ 2 / 6 + 5 / 8 := by nlinarith [hx_eq]
      nlinarith [sq_nonneg (Real.sqrt x - 3 / 2)]
    have hcub : (Real.sqrt x) ^ 3 = x * Real.sqrt x := by rw [pow_succ, hx_eq]
    nlinarith [hexp, hx_eq, hcub, hpos]
  have hlog : Real.log (1 + x) < Real.sqrt x := by
    rw [← Real.log_exp (Real.sqrt x)]
    exact Real.log_lt_log (by linarith) h1
  have hlog_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  nlinarith [Real.sq_sqrt hx.le]

/-- Exact ratio of consecutive independent-set expectations:
`μ_{j - 1} / μ_j = (j / (n - j + 1)) * exp(q * (j - 1))`. -/
theorem v3Mu_pred_div_v3Mu {n j : ℕ} {p : ℝ} (hj : 1 ≤ j) (hjn : j ≤ n) (hp1 : p < 1) :
    v3Mu n p (j - 1) / v3Mu n p j
      = ((j : ℝ) / ((n - j + 1 : ℕ) : ℝ)) * Real.exp (v3q p * ((j - 1 : ℕ) : ℝ)) := by
  have h1p : 0 < 1 - p := by linarith
  have hch : n.choose j * j = n.choose (j - 1) * (n - j + 1) := by
    have h := Nat.choose_succ_right_eq n (j - 1)
    have hj1 : j - 1 + 1 = j := by omega
    have hsub : n - (j - 1) = n - j + 1 := by omega
    rw [hj1, hsub] at h
    exact h
  have hchR : (n.choose j : ℝ) * (j : ℝ) = (n.choose (j - 1) : ℝ) * ((n - j + 1 : ℕ) : ℝ) := by
    exact_mod_cast hch
  have hB : j.choose 2 = (j - 1).choose 2 + (j - 1) := by
    have h := Nat.choose_succ_succ (j - 1) 1
    have hj1 : (j - 1).succ = j := by omega
    rw [hj1, show Nat.succ 1 = 2 by rfl, Nat.choose_one_right] at h
    omega
  have hexp : Real.exp (v3q p * ((j - 1 : ℕ) : ℝ)) = ((1 - p) ^ (j - 1))⁻¹ := by
    unfold v3q
    rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h1p]
  unfold v3Mu
  rw [hB, pow_add, hexp]
  have hne1 : (n.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjn).ne'
  have hne2 : ((n - j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne3 : (1 - p) ^ (j - 1).choose 2 ≠ 0 := (pow_pos h1p _).ne'
  have hne4 : (1 - p) ^ (j - 1) ≠ 0 := (pow_pos h1p _).ne'
  field_simp [hne1, hne2, hne3, hne4]
  linarith [hchR]

/-- Sharp bounds on `s₀ = v3S0 n p` and `D = v3D n p` in the regime `p * L ≥ 1`, `H ≥ 100 log L`. -/
theorem v3S0_and_v3D_bounds {n : ℕ} {p : ℝ}
    (hL : 10 ^ 4 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : 100 * Real.log (v3L n) ≤ v3H p)
    (hH_hi : v3H p ≤ 2 * v3L n) :
    let L := v3L n
    let H := v3H p
    let s₀ := v3S0 n p
    let D := v3D n p
    2 * H * (L - 3 * Real.log L) ≤ s₀ ∧
    s₀ ≤ 2 * H * L ∧
    L - 3 * Real.log L ≤ Real.log ((n : ℝ) / s₀) ∧
    Real.log ((n : ℝ) / s₀) ≤ L ∧
    2 * H * (L - 3 * Real.log L) ^ 2 ≤ D ∧
    D ≤ 2 * H * L ^ 2 := by
  intro L H s₀ D
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt; push Not at hlt
    have : n ≤ 1 := by omega
    have hlog : Real.log (n : ℝ) ≤ 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with rfl | rfl <;> simp
    dsimp only [L, v3L] at hL; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hH_pos : 0 < H := v3H_pos hp0 (by linarith)
  have hspec := v3S0_spec hn_ge2 hp0 (by linarith)
  have hs₀_pos : 0 < s₀ := hspec.1
  have hs₀_lt : s₀ < (n : ℝ) := hspec.2.1
  have hs₀_eq : s₀ = 2 * H * Real.log ((n : ℝ) / s₀) := hspec.2.2
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlogL_le : Real.log L ≤ L / 100 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < L / 100 by positivity)
    -- Better: `Real.log (L / 100) + Real.log 100 = Real.log L` and `Real.log 100 ≤ 5`!
    -- Even simpler: `Real.log (L / 1000) ≤ L / 1000` and `Real.log 1000 ≤ 7`!
    have h2 : L / 1000 > 0 := by positivity
    have h3 : Real.log L = Real.log (L / 1000) + Real.log 1000 := by
      rw [← Real.log_mul h2.ne' (by norm_num)]; congr 1; ring
    have h4 : Real.log (L / 1000) ≤ L / 1000 := by linarith [Real.log_le_sub_one_of_pos h2]
    have h5 : Real.log 1000 ≤ 7 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h7]
      calc (1000 : ℝ) ≤ (2.71 : ℝ) ^ 7 := by norm_num
        _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
    linarith
  -- Step 1: `s₀ ≥ 1` (since if `s₀ < 1`, then `2 H log(n/s₀) ≥ 2 H L > 1`, contradiction).
  have hs₀_ge1 : 1 ≤ s₀ := by
    by_contra hlt; push Not at hlt
    have hdiv : (n : ℝ) ≤ (n : ℝ) / s₀ := (le_div_iff₀ hs₀_pos).mpr (by nlinarith)
    have hlog : L ≤ Real.log ((n : ℝ) / s₀) := Real.log_le_log hn_pos hdiv
    have hH1 : 1 ≤ H := by
      have : 1 ≤ Real.log L := by
        rw [Real.le_log_iff_exp_le hL_pos]
        linarith [Real.exp_one_lt_d9, hL]
      linarith
    nlinarith [hs₀_eq, hlog, hH1, hL]
  -- Step 2: `log(n / s₀) ≤ L`, so `s₀ ≤ 2 * H * L`.
  have hlog_ub : Real.log ((n : ℝ) / s₀) ≤ L := by
    rw [Real.log_div hn_pos.ne' hs₀_pos.ne']
    have hlog_s₀ : 0 ≤ Real.log s₀ := Real.log_nonneg hs₀_ge1
    dsimp only [L, v3L]; linarith
  have hs₀_ub : s₀ ≤ 2 * H * L := by nlinarith [hs₀_eq, hlog_ub, hH_pos]
  -- Step 3: `s₀ ≤ 4 L^2 ≤ L^3`, so `log s₀ ≤ 3 log L` and `log(n / s₀) ≥ L - 3 log L`!
  have hs₀_le_L3 : s₀ ≤ L ^ 3 := by
    have : 2 * H * L ≤ 4 * L ^ 2 := by nlinarith [hH_hi, hL_pos]
    nlinarith [hs₀_ub, hL]
  have hlog_s₀_le : Real.log s₀ ≤ 3 * Real.log L := by
    have h1 := Real.log_le_log hs₀_pos hs₀_le_L3
    rw [Real.log_pow] at h1
    simpa using h1
  have hlog_lb : L - 3 * Real.log L ≤ Real.log ((n : ℝ) / s₀) := by
    rw [Real.log_div hn_pos.ne' hs₀_pos.ne']
    have hL_eq : Real.log (n : ℝ) = L := rfl
    linarith [hL_eq, hlog_s₀_le]
  have hs₀_lb : 2 * H * (L - 3 * Real.log L) ≤ s₀ := by nlinarith [hs₀_eq, hlog_lb, hH_pos]
  have hD_lb : 2 * H * (L - 3 * Real.log L) ^ 2 ≤ D := by
    dsimp only [D, v3D]
    have hpos_m : 0 ≤ L - 3 * Real.log L := by linarith
    have := mul_le_mul hs₀_lb hlog_lb hpos_m (by positivity)
    linarith
  have hD_ub : D ≤ 2 * H * L ^ 2 := by
    dsimp only [D, v3D]
    have hpos_m : 0 ≤ Real.log ((n : ℝ) / s₀) := by linarith
    have := mul_le_mul hs₀_ub hlog_ub hpos_m (by positivity)
    linarith
  exact ⟨hs₀_lb, hs₀_ub, hlog_lb, hlog_ub, hD_lb, hD_ub⟩

/-- Elementary log-binomial comparison: for `1 ≤ j ≤ n / 2`,
`j * log(n / j) + j - (j^2 / n + log(2 π j) / 2 + 1) ≤ log C(n, j) ≤ j * log(n / j) + j`. -/
theorem log_choose_two_sided {n j : ℕ} (hj : 1 ≤ j) (h2j : 2 * j ≤ n) :
    (j : ℝ) * Real.log ((n : ℝ) / (j : ℝ)) + (j : ℝ)
        - ((j : ℝ) ^ 2 / (n : ℝ) + Real.log (2 * Real.pi * (j : ℝ)) / 2 + 1)
      ≤ Real.log (n.choose j : ℝ)
    ∧ Real.log (n.choose j : ℝ)
      ≤ (j : ℝ) * Real.log ((n : ℝ) / (j : ℝ)) + (j : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hjn : j < n := by omega
  constructor
  · have hdesc_lo : (j : ℝ) * Real.log (n : ℝ) - (j : ℝ) ^ 2 / (n : ℝ)
        ≤ Real.log (n.descFactorial j : ℝ) := by
      have hprod : (n.descFactorial j : ℝ) = ∏ t ∈ Finset.range j, ((n - t : ℕ) : ℝ) := by
        have hnat : ∀ m : ℕ, n.descFactorial m = ∏ t ∈ Finset.range m, (n - t) := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, mul_comm, ih]
        rw [hnat j, Nat.cast_prod]
      rw [hprod, Real.log_prod fun t ht => Nat.cast_ne_zero.mpr (by have := Finset.mem_range.mp ht; omega)]
      have hterm : ∀ t ∈ Finset.range j,
          Real.log (n : ℝ) - 2 * (t : ℝ) / (n : ℝ) ≤ Real.log ((n - t : ℕ) : ℝ) := by
        intro t ht
        have htj : t < j := Finset.mem_range.mp ht
        have hcast : ((n - t : ℕ) : ℝ) = (n : ℝ) * (1 - (t : ℝ) / (n : ℝ)) := by
          rw [Nat.cast_sub (by omega)]; field_simp [hn_pos.ne']
        have htn_le : (t : ℝ) / (n : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hn_pos]; have : (2 : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * t ≤ n)
          linarith
        have h1m_pos : 0 < 1 - (t : ℝ) / (n : ℝ) := by linarith
        rw [hcast, Real.log_mul hn_pos.ne' h1m_pos.ne']
        have hq := le_log_one_sub_quad (show 0 ≤ (t : ℝ) / (n : ℝ) by positivity) htn_le
        have hsq : ((t : ℝ) / (n : ℝ)) ^ 2 ≤ (t : ℝ) / (n : ℝ) := by
          nlinarith [show 0 ≤ (t : ℝ) / (n : ℝ) by positivity]
        have h2t : 2 * (t : ℝ) / (n : ℝ) = (t : ℝ) / (n : ℝ) + (t : ℝ) / (n : ℝ) := by ring
        linarith
      calc
        (j : ℝ) * Real.log (n : ℝ) - (j : ℝ) ^ 2 / (n : ℝ)
            ≤ ∑ t ∈ Finset.range j, (Real.log (n : ℝ) - 2 * (t : ℝ) / (n : ℝ)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              have hst : ∑ t ∈ Finset.range j, (2 * (t : ℝ) / (n : ℝ))
                  = ((j : ℝ) * ((j : ℝ) - 1)) / (n : ℝ) := by
                have h1 : ∑ t ∈ Finset.range j, (2 * (t : ℝ) / (n : ℝ))
                    = (2 / (n : ℝ)) * ∑ t ∈ Finset.range j, (t : ℝ) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
                rw [h1]
                have hnat := Finset.sum_range_id j
                have hR : ∑ t ∈ Finset.range j, (t : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
                  rw [← Nat.cast_sum, hnat]
                  have hev : 2 ∣ j * (j - 1) := (Nat.even_mul_pred_self j).two_dvd
                  rw [Nat.cast_div hev (by norm_num), Nat.cast_mul, Nat.cast_sub hj, Nat.cast_one]
                  norm_num
                rw [hR]; ring
              rw [hst]
              have : (j : ℝ) * ((j : ℝ) - 1) / (n : ℝ) ≤ (j : ℝ) ^ 2 / (n : ℝ) :=
                div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
              linarith
        _ ≤ ∑ t ∈ Finset.range j, Real.log ((n - t : ℕ) : ℝ) := Finset.sum_le_sum hterm
    have hfac_hi := log_factorial_le_robbins hj
    have hch_eq : Real.log (n.choose j : ℝ) = Real.log (n.descFactorial j : ℝ) - Real.log (j.factorial : ℝ) := by
      have hnat : n.choose j * j.factorial = n.descFactorial j := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      have hR : (n.choose j : ℝ) * (j.factorial : ℝ) = (n.descFactorial j : ℝ) := by exact_mod_cast hnat
      have hpos1 : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjn.le)
      have hpos2 : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
      rw [← hR, Real.log_mul hpos1.ne' hpos2.ne']; ring
    have h12 : 1 / (12 * (j : ℝ)) ≤ 1 := by
      have h1j : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      rw [div_le_one (by positivity)]; linarith
    have hlog_mul : Real.log (2 * Real.pi * (j : ℝ)) = Real.log (2 * Real.pi) + Real.log (j : ℝ) :=
      Real.log_mul (by positivity) hj_pos.ne'
    rw [hch_eq, Real.log_div hn_pos.ne' hj_pos.ne', hlog_mul]
    linarith
  · have hst := log_choose_le_stirling (n := n) (a := j) hj hjn.le
    rw [Real.log_div hn_pos.ne' hj_pos.ne']
    have hlog2pi : 0 ≤ Real.log (2 * Real.pi * (j : ℝ)) := by
      apply Real.log_nonneg
      have h1j : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have hpi := Real.pi_gt_three
      nlinarith
    linarith

set_option maxHeartbeats 1200000 in
/-- **Sharp Location of `a = v3ACut n p`, `μ_a`, `μ_b`, `μ_{a-2}`, and `T_u` (`Lemma 12.1` / `eq:v3-tl-facts`):**
Under `L ≥ 10^4`, `0 < p ≤ 1/2`, `100 * log L ≤ H ≤ (3/2) * L`, and `100 * L^4 ≤ n`:
1. `s₀ + 2 * H - 4 ≤ a ≤ s₀ + 2 * H + 4`,
2. `1 / log L ≤ μ_a` and `μ_{a+1} < 1 / log L`,
3. `(1/2) * (n / s₀) * μ_a ≤ μ_b ≤ 20 * (n / s₀) * μ_a`,
4. `μ_a ≤ 20 * n / (s₀ * log L)` and `μ_b ≥ (1/2) * n / (s₀ * log L)` and `μ_{a-2} ≥ n^2 / L^6`,
5. For every `u ∈ {a - 2, a - 1, a}`, `exp(-12) * T ≤ T_u ≤ exp(12) * T`,
6. `T_b / μ_b ≤ L^4 * exp(-2 * H)`. -/
theorem v3ACut_location_bounds {n : ℕ} {p : ℝ}
    (hL : 10 ^ 4 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : 100 * Real.log (v3L n) ≤ v3H p)
    (hH_hi : v3H p ≤ (3 / 2 : ℝ) * v3L n)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ)) :
    let L := v3L n
    let H := v3H p
    let s₀ := v3S0 n p
    let a := v3ACut n p
    let b := a - 1
    let T := v3TwoLayerT n p
    (s₀ + 2 * H - 4 ≤ (a : ℝ) ∧ (a : ℝ) ≤ s₀ + 2 * H + 4) ∧
    (1 / Real.log L ≤ v3Mu n p a ∧ v3Mu n p (a + 1) < 1 / Real.log L) ∧
    ((1 / 2 : ℝ) * ((n : ℝ) / s₀) * v3Mu n p a ≤ v3Mu n p b ∧
      v3Mu n p b ≤ 20 * ((n : ℝ) / s₀) * v3Mu n p a) ∧
    (v3Mu n p a ≤ 20 * (n : ℝ) / (s₀ * Real.log L) ∧
      (1 / 2 : ℝ) * (n : ℝ) / (s₀ * Real.log L) ≤ v3Mu n p b ∧
      (n : ℝ) ^ 2 / L ^ 6 ≤ v3Mu n p (a - 2)) ∧
    (∀ u ∈ ({a - 2, a - 1, a} : Finset ℕ),
      Real.exp (-12) * T ≤ v3TProxy n p u ∧ v3TProxy n p u ≤ Real.exp 12 * T) ∧
    (v3TProxy n p b / v3Mu n p b ≤ L ^ 4 * Real.exp (-2 * H)) := by
  intro L H s₀ a b T
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hH_pos : 0 < H := v3H_pos hp0 (by linarith)
  have hq_pos : 0 < v3q p := v3q_pos hp0 (by linarith)
  have hqH : v3q p * H = 1 := by dsimp only [H, v3H]; field_simp [hq_pos.ne']
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hL_n
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlogL_ge9 : 9 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL_pos]
    have h1 : Real.exp 9 < 10000 := by
      have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [this]
      calc (Real.exp 1) ^ 9 < (2.72 : ℝ) ^ 9 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        _ < 10000 := by norm_num
    linarith
  have hH_ge900 : 900 ≤ H := by linarith
  have hlogL_le : Real.log L ≤ L / 100 := by
    have h2 : L / 1000 > 0 := by positivity
    have h3 : Real.log L = Real.log (L / 1000) + Real.log 1000 := by
      rw [← Real.log_mul h2.ne' (by norm_num)]; congr 1; ring
    have h4 : Real.log (L / 1000) ≤ L / 1000 := by linarith [Real.log_le_sub_one_of_pos h2]
    have h5 : Real.log 1000 ≤ 7 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h7]
      calc (1000 : ℝ) ≤ (2.71 : ℝ) ^ 7 := by norm_num
        _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
    linarith
  have hs_bds := v3S0_and_v3D_bounds hL hp0 hp1 hH_lo (by linarith)
  obtain ⟨hs₀_lb, hs₀_ub, hlog_lb, hlog_ub, _, _⟩ := hs_bds
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt; push Not at hlt
    have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
    have hL4 : (10 : ℝ) ^ 16 ≤ L ^ 4 := by
      calc (10 : ℝ) ^ 16 = ((10 : ℝ) ^ 4) ^ 4 := by norm_num
        _ ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
    linarith
  have hs₀_spec := v3S0_spec hn_ge2 hp0 (by linarith)
  have hs₀_pos : 0 < s₀ := hs₀_spec.1
  have hqs₀ : v3q p * s₀ = 2 * Real.log ((n : ℝ) / s₀) := by
    have h := hs₀_spec.2.2
    have h1 := congrArg (fun x => v3q p * x) h
    have hr : v3q p * (2 * v3H p * Real.log ((n : ℝ) / s₀)) = 2 * (v3q p * H) * Real.log ((n : ℝ) / s₀) := by ring
    rw [hr, hqH] at h1; linarith
  have hs₀_ge : 1000 * L ≤ s₀ := by nlinarith [hs₀_lb, hH_ge900, hlogL_le, hL]
  have hs₀_le4L2 : s₀ ≤ 4 * L ^ 2 := by nlinarith [hs₀_ub, hH_hi, hL_pos]
  -- Sharp evaluation of `log μ_j` for any `j` in `[s₀, s₀ + 2 * H + 10]`:
  have hlog_mu_sharp : ∀ j : ℕ, s₀ ≤ (j : ℝ) → (j : ℝ) ≤ s₀ + 2 * H + 10 →
      let w := (j : ℝ) - s₀
      (2 * H - w + 1) * Real.log ((n : ℝ) / s₀) - w ^ 2 / (2 * H) - L / 2 ≤ Real.log (v3Mu n p j) ∧
      Real.log (v3Mu n p j) ≤ (2 * H - w + 1) * Real.log ((n : ℝ) / s₀) - w ^ 2 / (2 * H) + L / 2 := by
    intro j hj_lo hj_hi w
    have hj_pos : 1 ≤ j := by
      have : (1 : ℝ) ≤ (j : ℝ) := by linarith
      exact_mod_cast this
    have hj_le5L2 : (j : ℝ) ≤ 5 * L ^ 2 := by nlinarith [hs₀_le4L2, hH_hi, hL]
    have h2j_n : 2 * j ≤ n := by
      have : (2 : ℝ) * (j : ℝ) ≤ (n : ℝ) := by nlinarith [hj_le5L2, hL_n, hL]
      exact_mod_cast this
    have hch := log_choose_two_sided hj_pos h2j_n
    have hmu_log : Real.log (v3Mu n p j) = Real.log (n.choose j : ℝ) - v3q p * (j.choose 2 : ℝ) := by
      unfold v3Mu v3q
      have h1p : 0 < 1 - p := by linarith
      rw [Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne' (pow_pos h1p _).ne',
        Real.log_pow]
      ring
    rw [hmu_log]
    have hB : (j.choose 2 : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := choose_two_cast j
    have hw_nn : 0 ≤ w := by dsimp only [w]; linarith
    have hw_ub : w ≤ 2 * H + 10 := by dsimp only [w]; linarith
    have hw_div_s₀ : w / s₀ ≤ 1 / 100 := by
      rw [div_le_iff₀ hs₀_pos]
      nlinarith [hs₀_lb, hlogL_le, hL, hH_ge900]
    have hj_posR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_pos
    have hlog_j_s₀_ub : Real.log ((j : ℝ) / s₀) ≤ w / s₀ := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hj_posR hs₀_pos)
      have h2 : (j : ℝ) / s₀ - 1 = w / s₀ := by dsimp only [w]; field_simp [hs₀_pos.ne']
      linarith
    have hlog_j_s₀_lo : w / s₀ - (w / s₀) ^ 2 ≤ Real.log ((j : ℝ) / s₀) := by
      have hj_div : (j : ℝ) / s₀ = 1 + w / s₀ := by dsimp only [w]; field_simp [hs₀_pos.ne']; ring
      rw [hj_div]
      have h1 := le_log_one_add_quad (show 0 ≤ w / s₀ by positivity)
      nlinarith [sq_nonneg (w / s₀)]
    have hlog_nj : Real.log ((n : ℝ) / (j : ℝ)) = Real.log ((n : ℝ) / s₀) - Real.log ((j : ℝ) / s₀) := by
      rw [Real.log_div hn_pos.ne' hj_posR.ne', Real.log_div hn_pos.ne' hs₀_pos.ne',
        Real.log_div hj_posR.ne' hs₀_pos.ne']; ring
    have hw2_s₀ : w ^ 2 / s₀ ≤ 100 := by
      rw [div_le_iff₀ hs₀_pos]
      have h1 : w ^ 2 ≤ (3 * H) ^ 2 := by nlinarith only [hw_nn, hw_ub, hH_ge900]
      have h2 : (3 * H) ^ 2 ≤ 100 * (2 * H * (L - 3 * Real.log L)) := by
        have h9 : 9 * H ≤ 200 * (L - 3 * Real.log L) := by linarith only [hH_hi, hlogL_le, hL]
        nlinarith only [h9, hH_pos]
      linarith only [h1, h2, hs₀_lb]
    have hcancel_lo : -(100 : ℝ) ≤ w - (j : ℝ) * Real.log ((j : ℝ) / s₀) := by
      have hj_eq : (j : ℝ) = s₀ + w := by dsimp only [w]; ring
      have h1 : (j : ℝ) * Real.log ((j : ℝ) / s₀) ≤ (j : ℝ) * (w / s₀) :=
        mul_le_mul_of_nonneg_left hlog_j_s₀_ub hj_posR.le
      have h2 : (j : ℝ) * (w / s₀) = w + w ^ 2 / s₀ := by rw [hj_eq]; field_simp [hs₀_pos.ne']
      linarith only [h1, h2, hw2_s₀]
    have hcancel_hi : w - (j : ℝ) * Real.log ((j : ℝ) / s₀) ≤ 100 := by
      have hj_eq : (j : ℝ) = s₀ + w := by dsimp only [w]; ring
      have h1 : (j : ℝ) * (w / s₀ - (w / s₀) ^ 2) ≤ (j : ℝ) * Real.log ((j : ℝ) / s₀) :=
        mul_le_mul_of_nonneg_left hlog_j_s₀_lo hj_posR.le
      have h2 : (j : ℝ) * (w / s₀ - (w / s₀) ^ 2) = w - w ^ 3 / s₀ ^ 2 := by rw [hj_eq]; field_simp [hs₀_pos.ne']; ring
      have h3 : w ^ 3 / s₀ ^ 2 ≤ 100 := by
        have hrew : w ^ 3 / s₀ ^ 2 = (w ^ 2 / s₀) * (w / s₀) := by ring
        rw [hrew]; nlinarith only [hw2_s₀, hw_div_s₀, show 0 ≤ w ^ 2 / s₀ by positivity, show 0 ≤ w / s₀ by positivity]
      linarith only [h1, h2, h3]
    have hmain : (j : ℝ) * Real.log ((n : ℝ) / s₀) + (j : ℝ) - v3q p * (j.choose 2 : ℝ)
        = (2 * H - w + 1) * Real.log ((n : ℝ) / s₀) - w ^ 2 / (2 * H) + w + w / (2 * H) := by
      set Lns := Real.log ((n : ℝ) / s₀)
      have hj_eq : (j : ℝ) = s₀ + w := by dsimp only [w]; ring
      have hs₀_eq' : s₀ = 2 * H * Lns := hs₀_spec.2.2
      have hq_inv : v3q p = 1 / H := by dsimp only [H, v3H]; rw [one_div_one_div]
      rw [hB, hj_eq, hs₀_eq', hq_inv]
      field_simp [hH_pos.ne']
      ring
    have hw_2H : 0 ≤ w / (2 * H) ∧ w / (2 * H) ≤ 2 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      linarith [hw_ub, hH_ge900]
    have hrem_lo : (j : ℝ) ^ 2 / (n : ℝ) + Real.log (2 * Real.pi * (j : ℝ)) / 2 + 1 ≤ L / 4 := by
      have hj2 : (j : ℝ) ^ 2 / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; nlinarith [hj_le5L2, hL_n, hL]
      have hlogj : Real.log (2 * Real.pi * (j : ℝ)) ≤ 10 * Real.log L := by
        have h1 : 2 * Real.pi * (j : ℝ) ≤ L ^ 10 := by
          have hpi : Real.pi < 4 := Real.pi_lt_four
          have hL3 : (40 : ℝ) * L ^ 2 ≤ L ^ 3 := by
            have : L ^ 3 = L * L ^ 2 := by ring
            rw [this]; nlinarith [hL, sq_nonneg L]
          have hL10 : L ^ 3 ≤ L ^ 10 := pow_le_pow_right₀ (by linarith) (by omega)
          nlinarith [hj_le5L2, hpi, hL3, hL10]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2; simpa using h2
      linarith [hlogL_le, hL]
    rw [hlog_nj] at hch
    have hrew1 : (j : ℝ) * (Real.log ((n : ℝ) / s₀) - Real.log ((j : ℝ) / s₀)) + (j : ℝ) - v3q p * (j.choose 2 : ℝ)
        = ((j : ℝ) * Real.log ((n : ℝ) / s₀) + (j : ℝ) - v3q p * (j.choose 2 : ℝ))
          - (j : ℝ) * Real.log ((j : ℝ) / s₀) := by ring
    constructor
    · linarith [hch.1, hrew1, hmain, hcancel_lo, hw_2H.1, hrem_lo, hL]
    · linarith [hch.2, hrew1, hmain, hcancel_hi, hw_2H.2, hL]
  -- Monotonicity of `v3Mu n p j` for `j ≥ s₀`: `μ_{j-1} / μ_j ≥ 1` whenever `j ≥ s₀ + 1`!
  have hmu_dec : ∀ j : ℕ, s₀ + 1 ≤ (j : ℝ) → j ≤ n → v3Mu n p j < v3Mu n p (j - 1) := by
    intro j hj_lo hjn
    have hj1 : 1 ≤ j := by
      have : (1 : ℝ) ≤ (j : ℝ) := by linarith [hs₀_ge, hL]
      exact_mod_cast this
    have hrat := v3Mu_pred_div_v3Mu hj1 hjn (by linarith only [hp1])
    have hmu_pos : 0 < v3Mu n p j := by
      unfold v3Mu
      have h1p : 0 < 1 - p := by linarith
      exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hjn)) (pow_pos h1p _)
    suffices hgt1 : 1 < v3Mu n p (j - 1) / v3Mu n p j by
      rwa [one_lt_div hmu_pos] at hgt1
    rw [hrat]
    have hexp_ge : Real.exp (v3q p * s₀) ≤ Real.exp (v3q p * ((j - 1 : ℕ) : ℝ)) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hq_pos.le)
      rw [Nat.cast_sub hj1, Nat.cast_one]; linarith
    have hexp_s₀ : Real.exp (v3q p * s₀) = ((n : ℝ) / s₀) ^ 2 := by
      rw [hqs₀, mul_comm, Real.exp_mul, Real.exp_log (div_pos hn_pos hs₀_pos)]
      norm_cast
    have hj_ge_s₀ : s₀ ≤ (j : ℝ) := by linarith
    have hden_le : ((n - j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n - j + 1 ≤ n by omega)
    have hden_pos : (0 : ℝ) < ((n - j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfrac_ge : s₀ / (n : ℝ) ≤ (j : ℝ) / ((n - j + 1 : ℕ) : ℝ) := by
      calc s₀ / (n : ℝ) ≤ (j : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hj_ge_s₀ hn_pos.le
        _ ≤ (j : ℝ) / ((n - j + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    have hprod_ge : (n : ℝ) / s₀ ≤ ((j : ℝ) / ((n - j + 1 : ℕ) : ℝ)) * Real.exp (v3q p * ((j - 1 : ℕ) : ℝ)) := by
      calc (n : ℝ) / s₀ = (s₀ / (n : ℝ)) * ((n : ℝ) / s₀) ^ 2 := by field_simp [hn_pos.ne', hs₀_pos.ne']
        _ ≤ ((j : ℝ) / ((n - j + 1 : ℕ) : ℝ)) * Real.exp (v3q p * ((j - 1 : ℕ) : ℝ)) :=
            mul_le_mul hfrac_ge (hexp_s₀ ▸ hexp_ge) (by positivity) (by positivity)
    have hns_gt1 : 1 < (n : ℝ) / s₀ := by
      rw [one_lt_div hs₀_pos]; nlinarith [hs₀_le4L2, hL_n, hL]
    linarith
  -- Evaluate at `j_lo := ⌊s₀ + 2 * H - 3⌋₊` and `j_hi := ⌈s₀ + 2 * H + 3⌉₊`!
  set j_lo := Nat.floor (s₀ + 2 * H - 3)
  set j_hi := Nat.ceil (s₀ + 2 * H + 3)
  have hj_lo_bounds : s₀ + 2 * H - 4 ≤ (j_lo : ℝ) ∧ (j_lo : ℝ) ≤ s₀ + 2 * H - 3 := by
    have hnn : 0 ≤ s₀ + 2 * H - 3 := by linarith [hs₀_ge, hL, hH_ge900]
    exact ⟨by linarith [Nat.lt_floor_add_one (s₀ + 2 * H - 3)], Nat.floor_le hnn⟩
  have hj_hi_bounds : s₀ + 2 * H + 3 ≤ (j_hi : ℝ) ∧ (j_hi : ℝ) ≤ s₀ + 2 * H + 4 :=
    ⟨Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (show 0 ≤ s₀ + 2 * H + 3 by linarith [hs₀_ge, hL, hH_ge900])]⟩
  have hj_lo_le_n : j_lo ≤ n := by
    have : (j_lo : ℝ) ≤ (n : ℝ) := by nlinarith [hj_lo_bounds.2, hs₀_le4L2, hH_hi, hL_n, hL]
    exact_mod_cast this
  have hj_hi_le_n : j_hi ≤ n := by
    have : (j_hi : ℝ) ≤ (n : ℝ) := by nlinarith [hj_hi_bounds.2, hs₀_le4L2, hH_hi, hL_n, hL]
    exact_mod_cast this
  -- Show `1 / log L ≤ μ_{j_lo}` (in fact `μ_{j_lo} ≥ exp(L / 4) ≥ 1`):
  have hmu_jlo_ge : 1 / Real.log L ≤ v3Mu n p j_lo := by
    have hs := (hlog_mu_sharp j_lo (by linarith [hj_lo_bounds.1, hH_ge900]) (by linarith [hj_lo_bounds.2])).1
    set w := (j_lo : ℝ) - s₀
    have hw_le : w ≤ 2 * H - 3 := by dsimp only [w]; linarith [hj_lo_bounds.2]
    have hw_nn : 0 ≤ w := by dsimp only [w]; linarith [hj_lo_bounds.1, hH_ge900]
    have hw2 : w ^ 2 / (2 * H) ≤ 2 * H := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hw_le, hw_nn]
    have hlog_pos : 0 < Real.log (v3Mu n p j_lo) := by
      have h1 : 4 * (L - 3 * Real.log L) ≤ (2 * H - w + 1) * Real.log ((n : ℝ) / s₀) := by
        have h4 : 4 ≤ 2 * H - w + 1 := by linarith [hw_le]
        exact mul_le_mul h4 hlog_lb (by linarith [hlogL_le, hL]) (by linarith)
      linarith [hs, h1, hw2, hH_hi, hlogL_le, hL]
    have hmu_ge1 : 1 ≤ v3Mu n p j_lo := by
      have h1 := Real.exp_le_exp.mpr hlog_pos.le
      rw [Real.exp_zero, Real.exp_log (by
        unfold v3Mu; have h1p : 0 < 1 - p := by linarith
        exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj_lo_le_n)) (pow_pos h1p _))] at h1
      exact h1
    have hinv_le1 : 1 / Real.log L ≤ 1 := by rw [div_le_one hlogL_pos]; linarith
    exact hinv_le1.trans hmu_ge1
  -- Show `μ_{j_hi} < 1 / log L` (in fact `log μ_{j_hi} ≤ - L < - log(log L)`):
  have hmu_jhi_lt : v3Mu n p j_hi < 1 / Real.log L := by
    have hs := (hlog_mu_sharp j_hi (by linarith [hj_hi_bounds.1, hH_ge900]) (by linarith [hj_hi_bounds.2])).2
    set w := (j_hi : ℝ) - s₀
    have hw_ge : 2 * H + 3 ≤ w := by dsimp only [w]; linarith [hj_hi_bounds.1]
    have hneg_w : (2 * H - w + 1) * Real.log ((n : ℝ) / s₀) ≤ -2 * (L - 3 * Real.log L) := by
      have h1 : 2 * H - w + 1 ≤ -2 := by linarith only [hw_ge]
      have h2 : 0 ≤ Real.log ((n : ℝ) / s₀) := by linarith only [hlog_lb, hlogL_le, hL]
      have h3 : (2 * H - w + 1) * Real.log ((n : ℝ) / s₀) ≤ -2 * Real.log ((n : ℝ) / s₀) := by
        nlinarith only [h1, h2]
      linarith only [h3, hlog_lb]
    have hw2_nn : 0 ≤ w ^ 2 / (2 * H) := by positivity
    have hlog_lt : Real.log (v3Mu n p j_hi) < -Real.log (Real.log L) := by
      have hll : Real.log (Real.log L) ≤ Real.log L := by
        linarith only [Real.log_le_sub_one_of_pos hlogL_pos]
      have hs' : Real.log (v3Mu n p j_hi) ≤ (2 * H - w + 1) * Real.log ((n : ℝ) / s₀) - w ^ 2 / (2 * H) + L / 2 := hs
      linarith only [hs', hneg_w, hw2_nn, hlogL_le, hL, hll]
    have hmu_pos : 0 < v3Mu n p j_hi := by
      unfold v3Mu; have h1p : 0 < 1 - p := by linarith
      exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj_hi_le_n)) (pow_pos h1p _)
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rwa [Real.exp_log hmu_pos, Real.exp_neg, Real.exp_log hlogL_pos, ← one_div] at hexp
  -- Deduce `j_lo ≤ a < j_hi` directly from `v3ACut` definition and `hmu_dec`!
  have hj_hi_pos : 1 ≤ j_hi := by
    have : (1 : ℝ) ≤ (j_hi : ℝ) := by linarith only [hj_hi_bounds.1, hs₀_ge, hL, hH_ge900]
    exact_mod_cast this
  have hdec_ge : ∀ j : ℕ, j_hi ≤ j → j ≤ n → v3Mu n p j < 1 / Real.log L := by
    intro j hj_ge hjn
    induction j with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hj_ge with heq | hgt
      · rw [← heq]; exact hmu_jhi_lt
      · have hlt := hmu_dec (m + 1) (by
          have : (j_hi : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hj_ge
          linarith only [this, hj_hi_bounds.1, hH_ge900]) hjn
        have hsub : (m + 1) - 1 = m := by omega
        rw [hsub] at hlt
        exact hlt.trans (ih (by omega) (by omega))
  have ha_ge : j_lo ≤ a := by
    have hmem : j_lo ∈ (Finset.range (n + 1)).filter (fun j => 1 / Real.log (Real.log (n : ℝ)) ≤ v3Mu n p j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmu_jlo_ge⟩
    exact Finset.le_sup (f := id) hmem
  have ha_lt : a < j_hi := by
    have hne : ((Finset.range (n + 1)).filter (fun j => 1 / Real.log (Real.log (n : ℝ)) ≤ v3Mu n p j)).Nonempty :=
      ⟨j_lo, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmu_jlo_ge⟩⟩
    have ha_mem : a ∈ (Finset.range (n + 1)).filter (fun j => 1 / Real.log (Real.log (n : ℝ)) ≤ v3Mu n p j) := by
      have := Finset.exists_mem_eq_sup _ hne id
      rcases this with ⟨j, hj, heq⟩
      have : a = j := heq
      rwa [this]
    have ha_le_n : a ≤ n := by have := Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1; omega
    have ha_ge_mu : 1 / Real.log L ≤ v3Mu n p a := (Finset.mem_filter.mp ha_mem).2
    by_contra hge; push Not at hge
    linarith [hdec_ge a hge ha_le_n, ha_ge_mu]
  have ha_bounds : s₀ + 2 * H - 4 ≤ (a : ℝ) ∧ (a : ℝ) ≤ s₀ + 2 * H + 4 := by
    have h1 : (j_lo : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge
    have h2 : (a : ℝ) ≤ (j_hi : ℝ) := by exact_mod_cast ha_lt.le
    exact ⟨by linarith [hj_lo_bounds.1], by linarith [hj_hi_bounds.2]⟩
  have ha_ge10 : 10 ≤ a := by
    have : (10 : ℝ) ≤ (a : ℝ) := by linarith [ha_bounds.1, hs₀_ge, hL, hH_ge900]
    exact_mod_cast this
  have ha_le_n : a + 1 ≤ n := by omega
  have hmu_a_ge : 1 / Real.log L ≤ v3Mu n p a := by
    have hne : ((Finset.range (n + 1)).filter (fun j => 1 / Real.log (Real.log (n : ℝ)) ≤ v3Mu n p j)).Nonempty :=
      ⟨j_lo, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmu_jlo_ge⟩⟩
    rcases Finset.exists_mem_eq_sup _ hne id with ⟨j, hj, heq⟩
    have : a = j := heq
    rw [this]; exact (Finset.mem_filter.mp hj).2
  have hmu_a1_lt : v3Mu n p (a + 1) < 1 / Real.log L := by
    by_contra hge; push Not at hge
    have hmem : a + 1 ∈ (Finset.range (n + 1)).filter (fun j => 1 / Real.log (Real.log (n : ℝ)) ≤ v3Mu n p j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
    have hle : a + 1 ≤ a := Finset.le_sup (f := id) hmem
    omega
  -- Consecutive ratio bounds at `j ∈ {a - 1, a, a + 1}`:
  -- `μ_{j-1} / μ_j ∈ [(1/2) * (n / s₀), 20 * (n / s₀)]`!
  have hstep_ratio : ∀ j : ℕ, s₀ + 2 * H - 6 ≤ (j : ℝ) → (j : ℝ) ≤ s₀ + 2 * H + 6 →
      (1 / 2 : ℝ) * ((n : ℝ) / s₀) ≤ v3Mu n p (j - 1) / v3Mu n p j ∧
      v3Mu n p (j - 1) / v3Mu n p j ≤ 20 * ((n : ℝ) / s₀) := by
    intro j hj_lo hj_hi
    have hj1 : 1 ≤ j := by
      have : (1 : ℝ) ≤ (j : ℝ) := by linarith only [hj_lo, hs₀_ge, hL, hH_ge900]
      exact_mod_cast this
    have hj_le5L2 : (j : ℝ) ≤ 5 * L ^ 2 := by
      have h3L : 2 * H + 6 ≤ L ^ 2 := by nlinarith only [hH_hi, hL]
      linarith only [hj_hi, hs₀_le4L2, h3L]
    have hjn : j ≤ n := by
      have hL24 : 5 * L ^ 2 ≤ 100 * L ^ 4 := by
        have h1 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith only [hL]) (by omega)
        nlinarith only [h1, sq_nonneg L]
      have : (j : ℝ) ≤ (n : ℝ) := by linarith only [hj_le5L2, hL24, hL_n]
      exact_mod_cast this
    rw [v3Mu_pred_div_v3Mu hj1 hjn (by linarith only [hp1])]
    have hexp_s₀ : Real.exp (v3q p * s₀) = ((n : ℝ) / s₀) ^ 2 := by
      rw [hqs₀, mul_comm, Real.exp_mul, Real.exp_log (div_pos hn_pos hs₀_pos)]; norm_cast
    have hexp_split : Real.exp (v3q p * ((j - 1 : ℕ) : ℝ))
        = ((n : ℝ) / s₀) ^ 2 * Real.exp (v3q p * (((j - 1 : ℕ) : ℝ) - s₀)) := by
      rw [← hexp_s₀, ← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    have hq_diff_lo : (19 / 10 : ℝ) ≤ v3q p * (((j - 1 : ℕ) : ℝ) - s₀) := by
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
      have h1 : 2 * H - 7 ≤ ((j - 1 : ℕ) : ℝ) - s₀ := by linarith only [hj_lo, hcast]
      have h2 := mul_le_mul_of_nonneg_left h1 hq_pos.le
      have h3 : v3q p * (2 * H - 7) = 2 - 7 / H := by
        have hq_inv : v3q p = 1 / H := by dsimp only [H, v3H]; rw [one_div_one_div]
        rw [hq_inv]; field_simp [hH_pos.ne']
      have h7 : 7 / H ≤ 1 / 10 := by rw [div_le_iff₀ hH_pos]; linarith only [hH_ge900]
      linarith only [h2, h3, h7]
    have hq_diff_hi : v3q p * (((j - 1 : ℕ) : ℝ) - s₀) ≤ (21 / 10 : ℝ) := by
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
      have h1 : ((j - 1 : ℕ) : ℝ) - s₀ ≤ 2 * H + 5 := by linarith only [hj_hi, hcast]
      have h2 := mul_le_mul_of_nonneg_left h1 hq_pos.le
      have h3 : v3q p * (2 * H + 5) = 2 + 5 / H := by
        have hq_inv : v3q p = 1 / H := by dsimp only [H, v3H]; rw [one_div_one_div]
        rw [hq_inv]; field_simp [hH_pos.ne']
      have h5 : 5 / H ≤ 1 / 10 := by rw [div_le_iff₀ hH_pos]; linarith only [hH_ge900]
      linarith only [h2, h3, h5]
    have he_lo : (1 : ℝ) ≤ Real.exp (v3q p * (((j - 1 : ℕ) : ℝ) - s₀)) :=
      Real.one_le_exp (by linarith only [hq_diff_lo])
    have he_hi : Real.exp (v3q p * (((j - 1 : ℕ) : ℝ) - s₀)) ≤ 9 := by
      calc Real.exp (v3q p * (((j - 1 : ℕ) : ℝ) - s₀))
          ≤ Real.exp (21 / 10 : ℝ) := Real.exp_le_exp.mpr hq_diff_hi
        _ = Real.exp 1 * Real.exp 1 * Real.exp (1 / 10 : ℝ) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
        _ ≤ (2.72 : ℝ) * (2.72 : ℝ) * (1 + 1 / 10 + (1 / 10) ^ 2) := by
            have he : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
            have h4 := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num)
            have hsq : Real.exp 1 * Real.exp 1 ≤ (2.72 : ℝ) * 2.72 :=
              mul_le_mul he he (Real.exp_pos 1).le (by norm_num)
            exact mul_le_mul hsq h4 (Real.exp_pos _).le (by norm_num)
        _ ≤ 9 := by norm_num
    have hj_s₀_lo : (1 / 2 : ℝ) * s₀ ≤ (j : ℝ) := by linarith only [hj_lo, hs₀_ge, hL, hH_ge900]
    have hj_s₀_hi : (j : ℝ) ≤ 2 * s₀ := by
      have : 2 * H + 6 ≤ s₀ := by nlinarith only [hs₀_lb, hlogL_le, hL, hH_ge900]
      linarith only [hj_hi, this]
    have hden_pos : (0 : ℝ) < ((n - j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_le : ((n - j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n - j + 1 ≤ n by omega)
    have hden_ge : (9 / 10 : ℝ) * (n : ℝ) ≤ ((n - j + 1 : ℕ) : ℝ) := by
      have hcast : ((n - j + 1 : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hjn, Nat.cast_one]
      have hL24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith only [hL]) (by omega)
      have : (j : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) := by nlinarith only [hj_le5L2, hL_n, hL24, sq_nonneg L]
      linarith only [hcast, this]
    have hfrac_lo : (1 / 2 : ℝ) * (s₀ / (n : ℝ)) ≤ (j : ℝ) / ((n - j + 1 : ℕ) : ℝ) := by
      calc (1 / 2 : ℝ) * (s₀ / (n : ℝ)) = ((1 / 2 : ℝ) * s₀) / (n : ℝ) := by ring
        _ ≤ (j : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hj_s₀_lo hn_pos.le
        _ ≤ (j : ℝ) / ((n - j + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    have hfrac_hi : (j : ℝ) / ((n - j + 1 : ℕ) : ℝ) ≤ (20 / 9 : ℝ) * (s₀ / (n : ℝ)) := by
      calc (j : ℝ) / ((n - j + 1 : ℕ) : ℝ)
          ≤ (2 * s₀) / ((9 / 10 : ℝ) * (n : ℝ)) := div_le_div₀ (by positivity) hj_s₀_hi (by positivity) hden_ge
        _ = (20 / 9 : ℝ) * (s₀ / (n : ℝ)) := by ring
    constructor
    · calc (1 / 2 : ℝ) * ((n : ℝ) / s₀)
          = ((1 / 2 : ℝ) * (s₀ / (n : ℝ))) * (((n : ℝ) / s₀) ^ 2 * 1) := by field_simp [hn_pos.ne', hs₀_pos.ne']
        _ ≤ ((j : ℝ) / ((n - j + 1 : ℕ) : ℝ)) * (((n : ℝ) / s₀) ^ 2 * Real.exp (v3q p * (((j - 1 : ℕ) : ℝ) - s₀))) :=
            mul_le_mul hfrac_lo (mul_le_mul_of_nonneg_left he_lo (by positivity)) (by positivity) (by positivity)
    · calc ((j : ℝ) / ((n - j + 1 : ℕ) : ℝ)) * (((n : ℝ) / s₀) ^ 2 * Real.exp (v3q p * (((j - 1 : ℕ) : ℝ) - s₀)))
          ≤ ((20 / 9 : ℝ) * (s₀ / (n : ℝ))) * (((n : ℝ) / s₀) ^ 2 * 9) :=
            mul_le_mul hfrac_hi (mul_le_mul_of_nonneg_left he_hi (by positivity)) (by positivity) (by positivity)
        _ = 20 * ((n : ℝ) / s₀) := by field_simp [hn_pos.ne', hs₀_pos.ne']
  -- Apply `hstep_ratio` at `a`, `a + 1`, and `a - 1`!
  have hmu_a_pos : 0 < v3Mu n p a := lt_of_lt_of_le (by positivity) hmu_a_ge
  have hmu_a1_pos : 0 < v3Mu n p (a + 1) := by
    unfold v3Mu; have h1p : 0 < 1 - p := by linarith
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos ha_le_n)) (pow_pos h1p _)
  have hrat_a := hstep_ratio a (by linarith [ha_bounds.1]) (by linarith [ha_bounds.2])
  have hrat_a1 := hstep_ratio (a + 1) (by push_cast; linarith [ha_bounds.1]) (by push_cast; linarith [ha_bounds.2])
  have hrat_b := hstep_ratio (a - 1) (by rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]; linarith [ha_bounds.1])
    (by rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]; linarith [ha_bounds.2])
  have hmub_lo : (1 / 2 : ℝ) * ((n : ℝ) / s₀) * v3Mu n p a ≤ v3Mu n p b := by
    have := (le_div_iff₀ hmu_a_pos).mp hrat_a.1
    exact this
  have hmub_hi : v3Mu n p b ≤ 20 * ((n : ℝ) / s₀) * v3Mu n p a :=
    (div_le_iff₀ hmu_a_pos).mp hrat_a.2
  have hmua_hi : v3Mu n p a ≤ 20 * (n : ℝ) / (s₀ * Real.log L) := by
    have h1 : v3Mu n p a ≤ 20 * ((n : ℝ) / s₀) * v3Mu n p (a + 1) := by
      have := (div_le_iff₀ hmu_a1_pos).mp hrat_a1.2
      simpa using this
    calc v3Mu n p a ≤ 20 * ((n : ℝ) / s₀) * v3Mu n p (a + 1) := h1
      _ ≤ 20 * ((n : ℝ) / s₀) * (1 / Real.log L) := mul_le_mul_of_nonneg_left hmu_a1_lt.le (by positivity)
      _ = 20 * (n : ℝ) / (s₀ * Real.log L) := by ring
  have hmub_abs_lo : (1 / 2 : ℝ) * (n : ℝ) / (s₀ * Real.log L) ≤ v3Mu n p b := by
    calc (1 / 2 : ℝ) * (n : ℝ) / (s₀ * Real.log L)
        = (1 / 2 : ℝ) * ((n : ℝ) / s₀) * (1 / Real.log L) := by ring
      _ ≤ (1 / 2 : ℝ) * ((n : ℝ) / s₀) * v3Mu n p a := mul_le_mul_of_nonneg_left hmu_a_ge (by positivity)
      _ ≤ v3Mu n p b := hmub_lo
  have hmu_a2_lo : (n : ℝ) ^ 2 / L ^ 6 ≤ v3Mu n p (a - 2) := by
    have hmub_pos : 0 < v3Mu n p b := lt_of_lt_of_le (by positivity) hmub_abs_lo
    have h1 : (1 / 2 : ℝ) * ((n : ℝ) / s₀) * v3Mu n p b ≤ v3Mu n p (a - 2) := by
      have := (le_div_iff₀ hmub_pos).mp hrat_b.1
      simpa [b, show a - 1 - 1 = a - 2 by omega] using this
    have h2 : (1 / 4 : ℝ) * (n : ℝ) ^ 2 / (s₀ ^ 2 * Real.log L) ≤ v3Mu n p (a - 2) := by
      calc (1 / 4 : ℝ) * (n : ℝ) ^ 2 / (s₀ ^ 2 * Real.log L)
          = (1 / 2 : ℝ) * ((n : ℝ) / s₀) * ((1 / 2 : ℝ) * (n : ℝ) / (s₀ * Real.log L)) := by ring
        _ ≤ (1 / 2 : ℝ) * ((n : ℝ) / s₀) * v3Mu n p b := mul_le_mul_of_nonneg_left hmub_abs_lo (by positivity)
        _ ≤ v3Mu n p (a - 2) := h1
    have hden_le : 4 * (s₀ ^ 2 * Real.log L) ≤ L ^ 6 := by
      have hs2 : s₀ ^ 2 ≤ 16 * L ^ 4 := by nlinarith only [hs₀_le4L2, hs₀_pos]
      have h1 : 4 * (s₀ ^ 2 * Real.log L) ≤ 64 * L ^ 4 * (L / 100) := by nlinarith only [hs2, hlogL_le, hlogL_pos, sq_nonneg s₀]
      have h2 : L ^ 5 ≤ L ^ 6 := by
        have : L ^ 6 = L * L ^ 5 := by ring
        rw [this]; nlinarith only [hL, pow_nonneg hL_pos.le 5]
      have h3 : 64 * L ^ 4 * (L / 100) = (64 / 100 : ℝ) * L ^ 5 := by ring
      nlinarith only [h1, h2, h3, pow_nonneg hL_pos.le 5]
    calc (n : ℝ) ^ 2 / L ^ 6 ≤ (n : ℝ) ^ 2 / (4 * (s₀ ^ 2 * Real.log L)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
      _ = (1 / 4 : ℝ) * (n : ℝ) ^ 2 / (s₀ ^ 2 * Real.log L) := by ring
      _ ≤ v3Mu n p (a - 2) := h2
  -- Evaluate `v3TProxy n p u` for `u ∈ {a - 2, a - 1, a}` vs `T = n * exp(-2 H) / (L * H^{3/2})`:
  have hT_bounds : ∀ u ∈ ({a - 2, a - 1, a} : Finset ℕ),
      Real.exp (-12) * T ≤ v3TProxy n p u ∧ v3TProxy n p u ≤ Real.exp 12 * T := by
    intro u hu
    have hu_range : s₀ + 2 * H - 6 ≤ (u : ℝ) ∧ (u : ℝ) ≤ s₀ + 2 * H + 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · rw [Nat.cast_sub (by omega : 2 ≤ a)]; push_cast; exact ⟨by linarith only [ha_bounds.1], by linarith only [ha_bounds.2]⟩
      · rw [Nat.cast_sub (by omega : 1 ≤ a)]; push_cast; exact ⟨by linarith only [ha_bounds.1], by linarith only [ha_bounds.2]⟩
      · exact ⟨by linarith only [ha_bounds.1], ha_bounds.2⟩
    set w := (u : ℝ) - s₀
    have hw_lo : 2 * H - 6 ≤ w := by dsimp only [w]; linarith only [hu_range.1]
    have hw_hi : w ≤ 2 * H + 4 := by dsimp only [w]; linarith only [hu_range.2]
    have hexp_diff : -2 * H - 10 ≤ -(w ^ 2 / 2 * (1 / H + 1 / s₀)) ∧
        -(w ^ 2 / 2 * (1 / H + 1 / s₀)) ≤ -2 * H + 12 := by
      have h1 : w ^ 2 / (2 * H) ≤ 2 * H + 8 + 8 / H := by
        rw [div_le_iff₀ (by positivity)]
        have hwsq : w ^ 2 ≤ (2 * H + 4) ^ 2 := by nlinarith only [hw_lo, hw_hi, hH_ge900]
        have heq : (2 * H + 8 + 8 / H) * (2 * H) = (2 * H + 4) ^ 2 := by field_simp [hH_pos.ne']; ring
        linarith only [hwsq, heq]
      have h2 : 2 * H - 12 ≤ w ^ 2 / (2 * H) := by
        rw [le_div_iff₀ (by positivity)]
        have hwsq : (2 * H - 6) ^ 2 ≤ w ^ 2 := by nlinarith only [hw_lo, hw_hi, hH_ge900]
        nlinarith only [hwsq, hH_ge900]
      have h3 : 0 ≤ w ^ 2 / (2 * s₀) ∧ w ^ 2 / (2 * s₀) ≤ 18 / 10 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have hwsq : w ^ 2 ≤ (201 / 100 * H) ^ 2 := by nlinarith only [hw_lo, hw_hi, hH_ge900]
        have hs₀_ge19 : (19 / 10 : ℝ) * H * L ≤ s₀ := by nlinarith only [hs₀_lb, hlogL_le, hL, hH_pos]
        have hH_le : (201 / 100 : ℝ) ^ 2 * H ≤ (36 / 10 : ℝ) * (19 / 10 : ℝ) * L := by
          nlinarith only [hH_hi, hL]
        have hstep : (201 / 100 * H) ^ 2 ≤ (18 / 10 : ℝ) * (2 * ((19 / 10 : ℝ) * H * L)) := by
          have hrew1 : (201 / 100 * H) ^ 2 = ((201 / 100 : ℝ) ^ 2 * H) * H := by ring
          have hrew2 : (18 / 10 : ℝ) * (2 * ((19 / 10 : ℝ) * H * L)) = ((36 / 10 : ℝ) * (19 / 10 : ℝ) * L) * H := by ring
          nlinarith only [hH_le, hrew1, hrew2, hH_pos]
        nlinarith only [hwsq, hstep, hs₀_ge19]
      have hrew : -(w ^ 2 / 2 * (1 / H + 1 / s₀)) = -(w ^ 2 / (2 * H)) - w ^ 2 / (2 * s₀) := by ring
      have h8H : 8 / H ≤ 1 / 10 := by rw [div_le_iff₀ hH_pos]; linarith only [hH_ge900]
      rw [hrew]
      exact ⟨by linarith only [h1, h3.2, h8H], by linarith only [h2, h3.1]⟩
    have hH32 : (H : ℝ) ^ (3 / 2 : ℝ) = H * Real.sqrt H := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hH_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    have hpref_lo : Real.exp (-2) / (L * H ^ (3 / 2 : ℝ)) ≤ 1 / (s₀ * Real.sqrt (2 * Real.pi * H)) := by
      rw [hH32, Real.exp_neg, ← one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
      have hsqrt_eq : Real.sqrt (2 * Real.pi * H) = Real.sqrt (2 * Real.pi) * Real.sqrt H :=
        Real.sqrt_mul (by positivity) H
      have h2pi : Real.sqrt (2 * Real.pi) ≤ 3 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith only [Real.pi_lt_four]
      have he2 : (6 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith only [h]
      rw [hsqrt_eq]
      have h1 : s₀ * (Real.sqrt (2 * Real.pi) * Real.sqrt H) ≤ (2 * H * L) * (3 * Real.sqrt H) :=
        mul_le_mul hs₀_ub (mul_le_mul_of_nonneg_right h2pi (Real.sqrt_nonneg H)) (by positivity) (by positivity)
      have hpos_m : 0 < L * (H * Real.sqrt H) := mul_pos hL_pos (mul_pos hH_pos (Real.sqrt_pos.mpr hH_pos))
      have hrew : (2 * H * L) * (3 * Real.sqrt H) = 6 * (L * (H * Real.sqrt H)) := by ring
      nlinarith only [h1, he2, hpos_m, hrew]
    have hpref_hi : 1 / (s₀ * Real.sqrt (2 * Real.pi * H)) ≤ 1 / (L * H ^ (3 / 2 : ℝ)) := by
      rw [hH32]
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have hsqrt_eq : Real.sqrt (2 * Real.pi * H) = Real.sqrt (2 * Real.pi) * Real.sqrt H :=
        Real.sqrt_mul (by positivity) H
      have h2pi : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith only [Real.pi_gt_three]
      have hs₀_ge1 : H * L ≤ s₀ := by nlinarith only [hs₀_lb, hlogL_le, hL, hH_pos]
      rw [hsqrt_eq]
      have hmul := mul_le_mul hs₀_ge1 (mul_le_mul_of_nonneg_right h2pi (Real.sqrt_nonneg H)) (by positivity) hs₀_pos.le
      nlinarith only [hmul, mul_pos hL_pos (mul_pos hH_pos (Real.sqrt_pos.mpr hH_pos))]
    unfold v3TProxy
    dsimp only [T, v3TwoLayerT]
    have hrew_rhs : (n : ℝ) * Real.exp (-2 * H) / (L * H ^ (3 / 2 : ℝ))
        = (n : ℝ) * (1 / (L * H ^ (3 / 2 : ℝ))) * Real.exp (-2 * H) := by ring
    rw [show -((u : ℝ) - s₀) ^ 2 / 2 * (1 / H + 1 / s₀) = -(w ^ 2 / 2 * (1 / H + 1 / s₀)) by dsimp only [w]; ring]
    rw [hrew_rhs]
    have h_l_eq : (n : ℝ) / (s₀ * Real.sqrt (2 * Real.pi * H)) = (n : ℝ) * (1 / (s₀ * Real.sqrt (2 * Real.pi * H))) := by ring
    rw [h_l_eq]
    constructor
    · calc Real.exp (-12) * ((n : ℝ) * (1 / (L * H ^ (3 / 2 : ℝ))) * Real.exp (-2 * H))
          = (n : ℝ) * (Real.exp (-2) / (L * H ^ (3 / 2 : ℝ))) * Real.exp (-2 * H - 10) := by
            rw [show -2 * H - 10 = -2 * H + -10 by ring, Real.exp_add]
            have : Real.exp (-12) = Real.exp (-2) * Real.exp (-10) := by rw [← Real.exp_add]; congr 1; norm_num
            rw [this]; ring
        _ ≤ (n : ℝ) * (1 / (s₀ * Real.sqrt (2 * Real.pi * H))) * Real.exp (-(w ^ 2 / 2 * (1 / H + 1 / s₀))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpref_lo hn_pos.le) (Real.exp_le_exp.mpr hexp_diff.1) (by positivity) (by positivity)
    · calc (n : ℝ) * (1 / (s₀ * Real.sqrt (2 * Real.pi * H))) * Real.exp (-(w ^ 2 / 2 * (1 / H + 1 / s₀)))
          ≤ (n : ℝ) * (1 / (L * H ^ (3 / 2 : ℝ))) * Real.exp (-2 * H + 12) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpref_hi hn_pos.le) (Real.exp_le_exp.mpr hexp_diff.2) (by positivity) (by positivity)
        _ = Real.exp 12 * ((n : ℝ) * (1 / (L * H ^ (3 / 2 : ℝ))) * Real.exp (-2 * H)) := by
            rw [Real.exp_add]; ring
  -- Finally bound `T_b / μ_b ≤ L^4 * exp(-2 * H)`!
  have hTb_mub : v3TProxy n p b / v3Mu n p b ≤ L ^ 4 * Real.exp (-2 * H) := by
    have hTb := (hT_bounds b (by simp [b])).2
    have hT_pos : 0 < T := by dsimp only [T, v3TwoLayerT]; positivity
    have hmub_pos : 0 < v3Mu n p b := lt_of_lt_of_le (by positivity) hmub_abs_lo
    calc v3TProxy n p b / v3Mu n p b
        ≤ (Real.exp 12 * T) / ((1 / 2 : ℝ) * (n : ℝ) / (s₀ * Real.log L)) :=
          div_le_div₀ (by positivity) hTb (by positivity) hmub_abs_lo
      _ = (2 * Real.exp 12 * s₀ * Real.log L / (L * H ^ (3 / 2 : ℝ))) * Real.exp (-2 * H) := by
          dsimp only [T, v3TwoLayerT]
          change (Real.exp 12 * ((n : ℝ) * Real.exp (-2 * H) / (L * H ^ (3 / 2 : ℝ)))) /
              ((1 / 2 : ℝ) * (n : ℝ) / (s₀ * Real.log L)) = _
          field_simp [hn_pos.ne', hL_pos.ne', hs₀_pos.ne', hlogL_pos.ne', (Real.rpow_pos_of_pos hH_pos _).ne']
      _ ≤ L ^ 4 * Real.exp (-2 * H) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [div_le_iff₀ (by positivity)]
          have hH32_ge : (1000 : ℝ) ≤ H ^ (3 / 2 : ℝ) := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hH_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
            have hsq : (30 : ℝ) ≤ Real.sqrt H := by rw [Real.le_sqrt (by norm_num) hH_pos.le]; linarith only [hH_ge900]
            nlinarith only [hH_ge900, hsq]
          have he12 : Real.exp 12 ≤ 200000 := by
            have he : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
            have h12 : Real.exp 12 = (Real.exp 1) ^ 12 := by rw [← Real.exp_natCast_mul]; norm_num
            rw [h12]
            calc (Real.exp 1) ^ 12 ≤ (2.72 : ℝ) ^ 12 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 12
              _ ≤ 200000 := by norm_num
          have h1 : 2 * Real.exp 12 * s₀ * Real.log L ≤ 16000 * L ^ 3 := by
            have hm1 := mul_le_mul he12 hs₀_le4L2 hs₀_pos.le (by norm_num)
            have hm2 := mul_le_mul hm1 hlogL_le hlogL_pos.le (by positivity)
            linarith only [hm2, show 2 * (200000 * (4 * L ^ 2) * (L / 100)) = 16000 * L ^ 3 by ring]
          have h2 : 16000 * L ^ 3 ≤ L ^ 4 * (L * 1000) := by
            have hL5 : L ^ 4 * (L * 1000) = 1000 * L ^ 2 * L ^ 3 := by ring
            have hL2 : (100 : ℝ) ≤ L ^ 2 := by nlinarith only [hL]
            rw [hL5]; nlinarith only [hL2, pow_nonneg hL_pos.le 3]
          have h3 : L ^ 4 * (L * 1000) ≤ L ^ 4 * (L * H ^ (3 / 2 : ℝ)) := by
            gcongr
          linarith only [h1, h2, h3]
  exact ⟨ha_bounds, ⟨hmu_a_ge, hmu_a1_lt⟩, ⟨hmub_lo, hmub_hi⟩, ⟨hmua_hi, hmub_abs_lo, hmu_a2_lo⟩,
    hT_bounds, hTb_mub⟩

set_option maxHeartbeats 800000 in
/-- **Section 12.4 — Exact Upper and Lower Bounds on `σ_tot = v3TwoLayerSigma n p`:**
There are explicit absolute constants `c₀ > 0` and `C₀ > 0` such that whenever `L ≥ 10^4`,
`0 < p ≤ 1/2`, `100 * log L ≤ H ≤ (3/2) * L`, and `100 * L^4 ≤ n`:
1. **Upper bound (always):**
   `v3TwoLayerSigma n p ≤ C₀ * n^{1/2} * exp(-H) / (H^{7/4} * L^{5/2})`.
2. **Lower bound (whenever `n^{1/2} * exp(-2 H) ≥ H * L^{1/2}`):**
   `c₀ * n^{1/4} * exp(-H) / (H^{3/2} * L^{9/4}) ≤ v3TwoLayerSigma n p`. -/
theorem v3TwoLayerSigma_bounds {n : ℕ} {p : ℝ}
    (hL : 10 ^ 4 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : 100 * Real.log (v3L n) ≤ v3H p)
    (hH_hi : v3H p ≤ (3 / 2 : ℝ) * v3L n)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ)) :
    let L := v3L n
    let H := v3H p
    (v3TwoLayerSigma n p
        ≤ 10 ^ 4 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-H)
            / (H ^ (7 / 4 : ℝ) * L ^ (5 / 2 : ℝ))) ∧
    ((H * L ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-2 * H)) →
      10 ^ (-15 : ℤ) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-H)
          / (H ^ (3 / 2 : ℝ) * L ^ (9 / 4 : ℝ))
        ≤ v3TwoLayerSigma n p) := by
  intro L H
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hH_pos : 0 < H := v3H_pos hp0 (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hL_n
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlogL_le : Real.log L ≤ L / 100 := by
    have h2 : L / 1000 > 0 := by positivity
    have h3 : Real.log L = Real.log (L / 1000) + Real.log 1000 := by
      rw [← Real.log_mul h2.ne' (by norm_num)]; congr 1; ring
    have h4 : Real.log (L / 1000) ≤ L / 1000 := by linarith [Real.log_le_sub_one_of_pos h2]
    have h5 : Real.log 1000 ≤ 7 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h7]
      calc (1000 : ℝ) ≤ (2.71 : ℝ) ^ 7 := by norm_num
        _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
    linarith
  have hloc := v3ACut_location_bounds hL hp0 hp1 hH_lo hH_hi hL_n
  obtain ⟨_, ⟨hmu_a_ge, _⟩, ⟨hmub_lo, hmub_hi⟩, ⟨hmua_hi, hmub_abs_lo, _⟩, hT_bds, hTb_mub⟩ := hloc
  have hs_bds := v3S0_and_v3D_bounds hL hp0 hp1 hH_lo (by linarith)
  obtain ⟨hs₀_lb, hs₀_ub, _, _, hD_lb, hD_ub⟩ := hs_bds
  set a := v3ACut n p
  set b := a - 1
  set s₀ := v3S0 n p
  set D := v3D n p
  set T := v3TwoLayerT n p
  have hs₀_pos : 0 < s₀ := by nlinarith [hs₀_lb, hlogL_le, hL, hH_pos]
  have hD_lo' : H * L ^ 2 ≤ D := by
    have h1 : (9 / 10 : ℝ) * L ≤ L - 3 * Real.log L := by linarith
    have h2 : (81 / 100 : ℝ) * L ^ 2 ≤ (L - 3 * Real.log L) ^ 2 := by nlinarith
    nlinarith [hD_lb, h2, hH_pos]
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_lo'
  have hmua_pos : 0 < v3Mu n p a := lt_of_lt_of_le (by positivity) hmu_a_ge
  have hmub_pos : 0 < v3Mu n p b := lt_of_lt_of_le (by positivity) hmub_abs_lo
  have hT_pos : 0 < T := by dsimp only [T, v3TwoLayerT]; positivity
  have hTa_bds := hT_bds a (by simp)
  have hTb_bds := hT_bds b (by simp [b])
  have hTa_pos : 0 < v3TProxy n p a := lt_of_lt_of_le (by positivity) hTa_bds.1
  have hTb_pos : 0 < v3TProxy n p b := lt_of_lt_of_le (by positivity) hTb_bds.1
  constructor
  · -- Upper bound: `A_n^2 < T_a + T_b ≤ 2 e^{12} T`, divide by `D ≥ H L^2`!
    have hA_sq : (v3TwoLayerA n p) ^ 2 ≤ 2 * Real.exp 12 * T := by
      unfold v3TwoLayerA
      rw [Real.sq_sqrt (by positivity)]
      have h1 : v3Mu n p a * (Real.log (1 + v3TProxy n p a / v3Mu n p a)) ^ 2 ≤ v3TProxy n p a := by
        have hlt := sq_log_one_add_lt (div_pos hTa_pos hmua_pos)
        have hmul := mul_le_mul_of_nonneg_left hlt.le hmua_pos.le
        rwa [mul_div_cancel₀ _ hmua_pos.ne'] at hmul
      have h2 : v3Mu n p b * (Real.log (1 + v3TProxy n p b / v3Mu n p b)) ^ 2 ≤ v3TProxy n p b := by
        have hlt := sq_log_one_add_lt (div_pos hTb_pos hmub_pos)
        have hmul := mul_le_mul_of_nonneg_left hlt.le hmub_pos.le
        rwa [mul_div_cancel₀ _ hmub_pos.ne'] at hmul
      linarith [hTa_bds.2, hTb_bds.2]
    have hsqrt_T : Real.sqrt T = (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-H) / (L ^ (1 / 2 : ℝ) * H ^ (3 / 4 : ℝ)) := by
      have hT_eq : T = (n : ℝ) * Real.exp (-2 * H) / (L * H ^ (3 / 2 : ℝ)) := rfl
      rw [hT_eq, Real.sqrt_div (by positivity), Real.sqrt_mul hn_pos.le, Real.sqrt_mul hL_pos.le,
        ← Real.exp_half, Real.sqrt_eq_rpow (n : ℝ), Real.sqrt_eq_rpow L,
        Real.sqrt_eq_rpow (H ^ (3 / 2 : ℝ)), ← Real.rpow_mul hH_pos.le,
        show (-2 * H) / 2 = -H by ring, show (3 / 2 : ℝ) * (1 / 2) = 3 / 4 by norm_num]
    have hA_le : v3TwoLayerA n p ≤ 10 ^ 4 * Real.sqrt T := by
      have hsq : Real.sqrt (2 * Real.exp 12) ≤ 10 ^ 4 := by
        rw [Real.sqrt_le_left (by positivity)]
        have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        have h12 : Real.exp 12 = (Real.exp 1) ^ 12 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h12]
        have : (Real.exp 1) ^ 12 ≤ (2.72 : ℝ) ^ 12 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 12
        linarith [show (2.72 : ℝ) ^ 12 ≤ 200000 by norm_num]
      calc v3TwoLayerA n p = Real.sqrt ((v3TwoLayerA n p) ^ 2) := (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
        _ ≤ Real.sqrt (2 * Real.exp 12 * T) := Real.sqrt_le_sqrt hA_sq
        _ = Real.sqrt (2 * Real.exp 12) * Real.sqrt T := Real.sqrt_mul (by positivity) T
        _ ≤ 10 ^ 4 * Real.sqrt T := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
    unfold v3TwoLayerSigma
    calc v3TwoLayerA n p / D
        ≤ (10 ^ 4 * Real.sqrt T) / (H * L ^ 2) := div_le_div₀ (by positivity) hA_le (by positivity) hD_lo'
      _ = 10 ^ 4 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-H) / (H ^ (7 / 4 : ℝ) * L ^ (5 / 2 : ℝ)) := by
          rw [hsqrt_T]
          have hH74 : H ^ (3 / 4 : ℝ) * H = H ^ (7 / 4 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one H]
            rw [← Real.rpow_add hH_pos]; norm_num
          have hL52 : L ^ (1 / 2 : ℝ) * L ^ 2 = L ^ (5 / 2 : ℝ) := by
            rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]; norm_num
          rw [← hH74, ← hL52]; ring
  · -- Lower bound under `H * L^{1/2} ≤ n^{1/2} * exp(-2 H)`:
    intro hcond
    -- First show `T_b / μ_b ≤ 1` (since `L^4 exp(-2 H) ≤ L^4 * L^{-200} ≤ 1`):
    have hTb_mub_le1 : v3TProxy n p b / v3Mu n p b ≤ 1 := by
      refine hTb_mub.trans ?_
      have h1 : 4 * Real.log L ≤ 2 * H := by linarith
      have h2 : L ^ 4 = Real.exp (4 * Real.log L) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log hL_pos]; norm_cast
      rw [h2, ← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by linarith)
    -- Elementary: for `0 ≤ x ≤ 1`, `x / 2 ≤ log(1 + x)` (since `log(1 + x) ≥ x - x^2 / 2 ≥ x / 2`? Actually `le_log_one_add_quad` gives `x - x^2`, wait at `x = 1` that's `0`! Use `x / 2 ≤ log(1 + x)` by concavity of `log(1 + x)` on `[0, 1]`: `log(1 + x) ≥ x * log 2 ≥ x / 2`!):
    have hlog_ge_half : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x / 2 ≤ Real.log (1 + x) := by
      intro x hx0 hx1
      -- `1 + x ≥ exp(x / 2)` on `[0, 1]` because `exp(x/2) ≤ 1 + x/2 + (x/2)^2 ≤ 1 + x`!
      have hexp : Real.exp (x / 2) ≤ 1 + x := by
        have h := exp_le_one_add_add_sq (show 0 ≤ x / 2 by linarith) (by linarith)
        nlinarith
      rw [← Real.log_exp (x / 2)]
      exact Real.log_le_log (Real.exp_pos _) hexp
    -- Lower bound on `A_n^2`:
    -- Case 1 (`μ_a ≤ T`): `T_a / μ_a ≥ exp(-12)`, so `log(1 + T_a / μ_a) ≥ exp(-12) / 2` (using `min(1, exp(-12))`),
    -- and `μ_b log^2(1 + T_b / μ_b) ≥ (1/4) T_b^2 / μ_b ≥ (1/80) exp(-24) T^2 s₀ / (n μ_a)`.
    -- By AM-GM: `A_n^2 ≥ c * T * √(s₀ / n)`!
    -- Case 2 (`μ_a > T`): `T_a / μ_a ≤ exp(12)`, so `log(1 + T_a / μ_a) ≥ log(1 + x) ≥ x / (2 exp 12)` (scaling by `exp(-12)`),
    -- giving `A_n^2 ≥ c' * T^2 / μ_a ≥ c'' * T^2 * s₀ / n`!
    -- And under `H L^{1/2} ≤ n^{1/2} exp(-2 H)`, `T * √(s₀ / n) ≥ 1`, so `T^2 s₀ / n ≥ T √(s₀ / n)`!
    have hs₀_geHL : H * L ≤ s₀ := by nlinarith only [hs₀_lb, hlogL_le, hL, hH_pos]
    have hsqrt_s₀ : Real.sqrt (H * L) / (n : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt (s₀ / (n : ℝ)) := by
      rw [Real.sqrt_div (by positivity), ← Real.sqrt_eq_rpow (n : ℝ)]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hs₀_geHL) (Real.sqrt_nonneg (n : ℝ))
    have hprod : T * (Real.sqrt (H * L) / (n : ℝ) ^ (1 / 2 : ℝ))
        = ((n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-2 * H)) / (H * L ^ (1 / 2 : ℝ)) := by
      have hT_eq : T = (n : ℝ) * Real.exp (-2 * H) / (L * H ^ (3 / 2 : ℝ)) := rfl
      rw [hT_eq, Real.sqrt_mul hH_pos.le, Real.sqrt_eq_rpow H, Real.sqrt_eq_rpow L]
      have hn1 : (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos]; norm_num
      have hL1 : L ^ (1 / 2 : ℝ) / L = (L ^ (1 / 2 : ℝ))⁻¹ := by
        rw [div_eq_iff hL_pos.ne', inv_mul_eq_div, eq_div_iff (Real.rpow_pos_of_pos hL_pos _).ne',
          ← Real.rpow_add hL_pos]; norm_num
      have hH32 : H ^ (1 / 2 : ℝ) / H ^ (3 / 2 : ℝ) = H⁻¹ := by
        rw [← Real.rpow_sub hH_pos, show (1 / 2 : ℝ) - 3 / 2 = -1 by norm_num, Real.rpow_neg_one]
      calc (n : ℝ) * Real.exp (-2 * H) / (L * H ^ (3 / 2 : ℝ)) *
            (H ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ))
          = ((n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) * Real.exp (-2 * H) *
              (L ^ (1 / 2 : ℝ) / L) * (H ^ (1 / 2 : ℝ) / H ^ (3 / 2 : ℝ)) := by ring
        _ = (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-2 * H) * (L ^ (1 / 2 : ℝ))⁻¹ * H⁻¹ := by
              rw [hn1, hL1, hH32]
        _ = ((n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-2 * H)) / (H * L ^ (1 / 2 : ℝ)) := by
              field_simp [hH_pos.ne', (Real.rpow_pos_of_pos hL_pos _).ne']
    have hT_sqrt_ge : (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-2 * H) / (H * L ^ (1 / 2 : ℝ))
        ≤ T * Real.sqrt (s₀ / (n : ℝ)) := by
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left hsqrt_s₀ hT_pos.le
    have hT_sq_ge : (1 : ℝ) ≤ T * Real.sqrt (s₀ / (n : ℝ)) :=
      ((one_le_div (by positivity)).mpr hcond).trans hT_sqrt_ge
    have hAsq_lo : Real.exp (-54) * (T * Real.sqrt (s₀ / (n : ℝ))) ≤ (v3TwoLayerA n p) ^ 2 := by
      unfold v3TwoLayerA
      rw [Real.sq_sqrt (by positivity)]
      by_cases hcase : v3Mu n p a ≤ T
      · -- Case 1: `μ_a ≤ T`
        have hlog_a : Real.exp (-12) / 2 ≤ Real.log (1 + v3TProxy n p a / v3Mu n p a) := by
          have h1 : Real.exp (-12) ≤ v3TProxy n p a / v3Mu n p a := by
            rw [le_div_iff₀ hmua_pos]
            calc Real.exp (-12) * v3Mu n p a ≤ Real.exp (-12) * T := mul_le_mul_of_nonneg_left hcase (Real.exp_pos _).le
              _ ≤ v3TProxy n p a := hTa_bds.1
          have h2 : Real.exp (-12) / 2 ≤ Real.log (1 + Real.exp (-12)) :=
            hlog_ge_half (Real.exp (-12)) (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by norm_num))
          exact h2.trans (Real.log_le_log (by positivity) (by linarith))
        have hterm_a : (Real.exp (-24) / 4) * v3Mu n p a
            ≤ v3Mu n p a * (Real.log (1 + v3TProxy n p a / v3Mu n p a)) ^ 2 := by
          have hsq : Real.exp (-24) / 4 ≤ (Real.log (1 + v3TProxy n p a / v3Mu n p a)) ^ 2 := by
            have : (Real.exp (-12) / 2) ^ 2 = Real.exp (-24) / 4 := by
              rw [div_pow, ← Real.exp_natCast_mul]; congr 1
              · congr 1; norm_num
              · norm_num
            rw [← this]; exact pow_le_pow_left₀ (by positivity) hlog_a 2
          nlinarith [hmua_pos]
        have hlog_b : (v3TProxy n p b / v3Mu n p b) / 2 ≤ Real.log (1 + v3TProxy n p b / v3Mu n p b) :=
          hlog_ge_half _ (by positivity) hTb_mub_le1
        have hterm_b : (Real.exp (-24) / 80) * (T ^ 2 * s₀ / ((n : ℝ) * v3Mu n p a))
            ≤ v3Mu n p b * (Real.log (1 + v3TProxy n p b / v3Mu n p b)) ^ 2 := by
          have h1 : (v3TProxy n p b) ^ 2 / (4 * v3Mu n p b)
              ≤ v3Mu n p b * (Real.log (1 + v3TProxy n p b / v3Mu n p b)) ^ 2 := by
            have hsq := pow_le_pow_left₀ (by positivity) hlog_b 2
            have hmul := mul_le_mul_of_nonneg_left hsq hmub_pos.le
            have hrew : v3Mu n p b * ((v3TProxy n p b / v3Mu n p b) / 2) ^ 2 = (v3TProxy n p b) ^ 2 / (4 * v3Mu n p b) := by
              field_simp [hmub_pos.ne']; ring
            linarith
          have h2 : Real.exp (-24) * T ^ 2 ≤ (v3TProxy n p b) ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hTb_bds.1 2
            rw [mul_pow, ← Real.exp_natCast_mul] at this
            rwa [show ((2 : ℕ) : ℝ) * (-12 : ℝ) = -24 by norm_num] at this
          have h3 : (Real.exp (-24) * T ^ 2) / (4 * (20 * ((n : ℝ) / s₀) * v3Mu n p a))
              ≤ (v3TProxy n p b) ^ 2 / (4 * v3Mu n p b) :=
            div_le_div₀ (by positivity) h2 (by positivity) (by nlinarith [hmub_hi])
          have hrew2 : (Real.exp (-24) * T ^ 2) / (4 * (20 * ((n : ℝ) / s₀) * v3Mu n p a))
              = (Real.exp (-24) / 80) * (T ^ 2 * s₀ / ((n : ℝ) * v3Mu n p a)) := by
            field_simp [hn_pos.ne', hs₀_pos.ne', hmua_pos.ne']; ring
          linarith
        have hamgm : 2 * Real.sqrt (((Real.exp (-24) / 80) * v3Mu n p a)
              * ((Real.exp (-24) / 80) * (T ^ 2 * s₀ / ((n : ℝ) * v3Mu n p a))))
            ≤ (Real.exp (-24) / 80) * v3Mu n p a + (Real.exp (-24) / 80) * (T ^ 2 * s₀ / ((n : ℝ) * v3Mu n p a)) := by
          have hsq := sq_nonneg (Real.sqrt ((Real.exp (-24) / 80) * v3Mu n p a)
            - Real.sqrt ((Real.exp (-24) / 80) * (T ^ 2 * s₀ / ((n : ℝ) * v3Mu n p a))))
          rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            mul_assoc 2, ← Real.sqrt_mul (by positivity)] at hsq
          linarith
        have hprod_eq : ((Real.exp (-24) / 80) * v3Mu n p a)
              * ((Real.exp (-24) / 80) * (T ^ 2 * s₀ / ((n : ℝ) * v3Mu n p a)))
            = ((Real.exp (-24) / 80) * T) ^ 2 * (s₀ / (n : ℝ)) := by
          field_simp [hmua_pos.ne', hn_pos.ne']
        rw [hprod_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hamgm
        have hcoeff : Real.exp (-54) ≤ 2 * (Real.exp (-24) / 80) := by
          have h6 : (40 : ℝ) ≤ Real.exp 6 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 5
            norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
          have h54 : Real.exp (-54) ≤ Real.exp (-30) := Real.exp_le_exp.mpr (by norm_num)
          have hrew : Real.exp (-30) = Real.exp (-24) / Real.exp 6 := by
            rw [← Real.exp_sub]; congr 1; norm_num
          have h30 : Real.exp (-30) ≤ 2 * (Real.exp (-24) / 80) := by
            rw [hrew, show 2 * (Real.exp (-24) / 80) = Real.exp (-24) / 40 by ring]
            exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) h6
          linarith
        have hstep1 : Real.exp (-54) * (T * Real.sqrt (s₀ / (n : ℝ)))
            ≤ 2 * ((Real.exp (-24) / 80) * T * Real.sqrt (s₀ / (n : ℝ))) := by
          nlinarith [hcoeff, mul_nonneg hT_pos.le (Real.sqrt_nonneg (s₀ / (n : ℝ)))]
        linarith [hterm_a, hterm_b, hamgm, hstep1,
          show (Real.exp (-24) / 80) * v3Mu n p a ≤ (Real.exp (-24) / 4) * v3Mu n p a by
            nlinarith [Real.exp_pos (-24 : ℝ), hmua_pos]]
      · -- Case 2: `T < μ_a`
        push Not at hcase
        have hx_le1 : Real.exp (-12) * (v3TProxy n p a / v3Mu n p a) ≤ 1 := by
          rw [← mul_div_assoc, div_le_one hmua_pos]
          calc Real.exp (-12) * v3TProxy n p a ≤ Real.exp (-12) * (Real.exp 12 * T) :=
                mul_le_mul_of_nonneg_left hTa_bds.2 (Real.exp_pos _).le
            _ = T := by rw [← mul_assoc, ← Real.exp_add]; norm_num
            _ ≤ v3Mu n p a := hcase.le
        have hlog_a : (Real.exp (-12) / 2) * (v3TProxy n p a / v3Mu n p a)
            ≤ Real.log (1 + v3TProxy n p a / v3Mu n p a) := by
          have h1 := hlog_ge_half (Real.exp (-12) * (v3TProxy n p a / v3Mu n p a)) (by positivity) hx_le1
          have h2 : Real.exp (-12) * (v3TProxy n p a / v3Mu n p a) ≤ v3TProxy n p a / v3Mu n p a := by
            have : Real.exp (-12) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
            nlinarith [div_nonneg hTa_pos.le hmua_pos.le]
          have h3 := Real.log_le_log (by positivity) (by linarith : 1 + Real.exp (-12) * (v3TProxy n p a / v3Mu n p a) ≤ 1 + v3TProxy n p a / v3Mu n p a)
          linarith
        have hterm_a : (Real.exp (-48) / 80) * (T ^ 2 * s₀ / (n : ℝ))
            ≤ v3Mu n p a * (Real.log (1 + v3TProxy n p a / v3Mu n p a)) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hlog_a 2
          have hmul := mul_le_mul_of_nonneg_left hsq hmua_pos.le
          have hrew : v3Mu n p a * ((Real.exp (-12) / 2) * (v3TProxy n p a / v3Mu n p a)) ^ 2
              = (Real.exp (-24) / 4) * ((v3TProxy n p a) ^ 2 / v3Mu n p a) := by
            have he24 : (Real.exp (-12)) ^ 2 = Real.exp (-24) := by rw [← Real.exp_natCast_mul]; congr 1; norm_num
            field_simp [hmua_pos.ne']; rw [he24]; ring
          have hTa2 : Real.exp (-24) * T ^ 2 ≤ (v3TProxy n p a) ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hTa_bds.1 2
            rw [mul_pow, ← Real.exp_natCast_mul] at this
            rwa [show ((2 : ℕ) : ℝ) * (-12 : ℝ) = -24 by norm_num] at this
          have hmua_le : v3Mu n p a ≤ 20 * (n : ℝ) / s₀ := by
            calc v3Mu n p a ≤ 20 * (n : ℝ) / (s₀ * Real.log L) := hmua_hi
              _ ≤ 20 * (n : ℝ) / (s₀ * 1) := div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (mul_le_mul_of_nonneg_left (by
                      have : 1 ≤ Real.log L := by
                        rw [Real.le_log_iff_exp_le hL_pos]; linarith [Real.exp_one_lt_d9, hL]
                      exact this) hs₀_pos.le)
              _ = 20 * (n : ℝ) / s₀ := by ring
          have hdiv : (Real.exp (-24) * T ^ 2) / (20 * (n : ℝ) / s₀) ≤ (v3TProxy n p a) ^ 2 / v3Mu n p a :=
            div_le_div₀ (by positivity) hTa2 hmua_pos hmua_le
          have hcomb : (Real.exp (-24) / 4) * ((Real.exp (-24) * T ^ 2) / (20 * (n : ℝ) / s₀))
              = (Real.exp (-48) / 80) * (T ^ 2 * s₀ / (n : ℝ)) := by
            have he48 : Real.exp (-24) * Real.exp (-24) = Real.exp (-48) := by rw [← Real.exp_add]; congr 1; norm_num
            have h1 : (Real.exp (-24) / 4) * ((Real.exp (-24) * T ^ 2) / (20 * (n : ℝ) / s₀))
                = (Real.exp (-24) * Real.exp (-24)) / 80 * (T ^ 2 * s₀ / (n : ℝ)) := by
              field_simp [hn_pos.ne', hs₀_pos.ne']; ring
            rw [h1, he48]
          nlinarith only [hmul, hrew, hdiv, hcomb, Real.exp_pos (-24 : ℝ)]
        have hsq_ge : T * Real.sqrt (s₀ / (n : ℝ)) ≤ T ^ 2 * s₀ / (n : ℝ) := by
          have hsq_id : (T * Real.sqrt (s₀ / (n : ℝ))) ^ 2 = T ^ 2 * s₀ / (n : ℝ) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
          rw [← hsq_id]
          nlinarith only [hT_sq_ge]
        have hcoeff : Real.exp (-54) ≤ Real.exp (-48) / 80 := by
          have h6 : (80 : ℝ) ≤ Real.exp 6 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 6
            norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith only [h]
          have hrew : Real.exp (-54) = Real.exp (-48) / Real.exp 6 := by
            rw [← Real.exp_sub]; congr 1; norm_num
          rw [hrew]
          exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) h6
        have hterm_b_nn : 0 ≤ v3Mu n p b * (Real.log (1 + v3TProxy n p b / v3Mu n p b)) ^ 2 := by positivity
        calc Real.exp (-54) * (T * Real.sqrt (s₀ / (n : ℝ)))
            ≤ (Real.exp (-48) / 80) * (T ^ 2 * s₀ / (n : ℝ)) :=
              mul_le_mul hcoeff hsq_ge (by positivity) (by positivity)
          _ ≤ v3Mu n p a * (Real.log (1 + v3TProxy n p a / v3Mu n p a)) ^ 2 := hterm_a
          _ ≤ _ := by linarith only [hterm_b_nn]
    -- Take square root and divide by `D ≤ 2 H L^2`!
    have hA_lo : Real.exp (-27) * ((n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-H) / (H ^ (1 / 2 : ℝ) * L ^ (1 / 4 : ℝ)))
        ≤ v3TwoLayerA n p := by
      have h1 : Real.exp (-54) * ((n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-2 * H) / (H * L ^ (1 / 2 : ℝ)))
          ≤ (v3TwoLayerA n p) ^ 2 :=
        (mul_le_mul_of_nonneg_left hT_sqrt_ge (Real.exp_pos _).le).trans hAsq_lo
      have hsq := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (show 0 ≤ v3TwoLayerA n p from Real.sqrt_nonneg _), Real.sqrt_mul (Real.exp_pos _).le,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hH_pos.le,
        ← Real.exp_half, ← Real.exp_half,
        Real.sqrt_eq_rpow ((n : ℝ) ^ (1 / 2 : ℝ)), Real.sqrt_eq_rpow H,
        Real.sqrt_eq_rpow (L ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hL_pos.le,
        show (-54 : ℝ) / 2 = -27 by norm_num,
        show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
        show (-2 * H) / 2 = -H by ring] at hsq
      exact hsq
    have hc0_le : (10 : ℝ) ^ (-15 : ℤ) ≤ Real.exp (-27) / 2 := by
      have h27 : Real.exp 27 ≤ (10 : ℝ) ^ 14 / 2 := by
        have he : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
        have hpow : Real.exp 27 = (Real.exp 1) ^ 27 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [hpow]
        calc (Real.exp 1) ^ 27 ≤ (2.72 : ℝ) ^ 27 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 27
          _ ≤ (10 : ℝ) ^ 14 / 2 := by norm_num
      rw [Real.exp_neg, div_eq_mul_inv, ← mul_inv, show (10 : ℝ) ^ (-15 : ℤ) = ((10 : ℝ) ^ 15)⁻¹ by norm_num]
      refine inv_anti₀ (by positivity) ?_
      nlinarith only [h27, Real.exp_pos (27 : ℝ)]
    unfold v3TwoLayerSigma
    calc (10 : ℝ) ^ (-15 : ℤ) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-H) / (H ^ (3 / 2 : ℝ) * L ^ (9 / 4 : ℝ))
        = ((10 : ℝ) ^ (-15 : ℤ) * 2) * ((n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-H) / (H ^ (1 / 2 : ℝ) * L ^ (1 / 4 : ℝ)))
            / (2 * H * L ^ 2) := by
          have hH32 : H ^ (1 / 2 : ℝ) * H = H ^ (3 / 2 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one H]
            rw [← Real.rpow_add hH_pos]; norm_num
          have hL94 : L ^ (1 / 4 : ℝ) * L ^ 2 = L ^ (9 / 4 : ℝ) := by
            rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]; norm_num
          rw [← hH32, ← hL94]; ring
      _ ≤ (Real.exp (-27) * ((n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-H) / (H ^ (1 / 2 : ℝ) * L ^ (1 / 4 : ℝ))))
            / (2 * H * L ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hnn : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-H) / (H ^ (1 / 2 : ℝ) * L ^ (1 / 4 : ℝ)) := by positivity
          nlinarith [hc0_le]
      _ ≤ v3TwoLayerA n p / D := div_le_div₀ (show 0 ≤ v3TwoLayerA n p from Real.sqrt_nonneg _) hA_lo hD_pos hD_ub

/-- **Forced `H ≤ L / 2 - (5 / 2) log L` (`eq:v3-tl-H`):**
Whenever `v3TwoLayerSigma n p ≥ 10^4` (in particular along any subsequence with `σ_tot → ∞`),
we have `H ≤ L / 2 - (5 / 2) * log L` (hence `H ≤ L / 2`). -/
theorem v3TwoLayerSigma_large_imp_H_le {n : ℕ} {p : ℝ}
    (hL : 10 ^ 4 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : 100 * Real.log (v3L n) ≤ v3H p)
    (hH_hi : v3H p ≤ (3 / 2 : ℝ) * v3L n)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hσ : 10 ^ 4 ≤ v3TwoLayerSigma n p) :
    v3H p ≤ v3L n / 2 - (5 / 2 : ℝ) * Real.log (v3L n) := by
  set L := v3L n
  set H := v3H p
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hH_pos : 0 < H := v3H_pos hp0 (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hL_n
  have hub := (v3TwoLayerSigma_bounds hL hp0 hp1 hH_lo hH_hi hL_n).1
  have hle : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-H) / (H ^ (7 / 4 : ℝ) * L ^ (5 / 2 : ℝ)) := by
    have hrew : 10 ^ 4 * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-H) / (H ^ (7 / 4 : ℝ) * L ^ (5 / 2 : ℝ))
        = 10 ^ 4 * ((n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-H) / (H ^ (7 / 4 : ℝ) * L ^ (5 / 2 : ℝ))) := by ring
    dsimp only [L, H] at hrew ⊢
    linarith only [hσ, hub, hrew]
  have hH_ge1 : (1 : ℝ) ≤ H := by
    have : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL_pos]; linarith [Real.exp_one_lt_d9, hL]
    linarith
  have hH74_ge1 : (1 : ℝ) ≤ H ^ (7 / 4 : ℝ) := Real.one_le_rpow hH_ge1 (by norm_num)
  have h1 : L ^ (5 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-H) := by
    have hmul := (one_le_div (by positivity)).mp hle
    have hL52_pos : 0 < L ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hL_pos _
    nlinarith [hmul, hH74_ge1, hL52_pos]
  have hlog := Real.log_le_log (by positivity) h1
  rw [Real.log_rpow hL_pos, Real.log_mul (Real.rpow_pos_of_pos hn_pos _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hn_pos, Real.log_exp] at hlog
  dsimp only [L, v3L] at hlog ⊢
  linarith

/-- **Section 12.4 Strip Check (`p * L ≥ 4 + 100 * log L / L ⟹ σ_tot ≥ c₀ * L^{9/4}`):**
For large `n`, whenever `p * L ≥ 4 + 100 * log L / L` and `H ≥ 100 * log L`:
1. `H ≤ L / 4 - 6 * log L`,
2. `H * L^{1/2} ≤ n^{1/2} * exp(-2 * H)` (lower-bound condition holds!),
3. `10^{-15} * L^{9/4} ≤ v3TwoLayerSigma n p` (so `σ_tot / L^2 → ∞`!). -/
theorem v3TwoLayerSigma_strip_lower {n : ℕ} {p : ℝ}
    (hL : 10 ^ 6 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : 100 * Real.log (v3L n) ≤ v3H p)
    (hstrip : 4 + 100 * Real.log (v3L n) / v3L n ≤ p * v3L n)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ)) :
    let L := v3L n
    let H := v3H p
    H ≤ L / 4 - 6 * Real.log L ∧
    H * L ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-2 * H) ∧
    10 ^ (-15 : ℤ) * L ^ (9 / 4 : ℝ) ≤ v3TwoLayerSigma n p := by
  intro L H
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hH_pos : 0 < H := v3H_pos hp0 (by linarith)
  have hq_pos : 0 < v3q p := v3q_pos hp0 (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hL_n
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlogL_le : Real.log L ≤ L / 1000 := by
    have h2 : L / 10000 > 0 := by positivity
    have h3 : Real.log L = Real.log (L / 10000) + Real.log 10000 := by
      rw [← Real.log_mul h2.ne' (by norm_num)]; congr 1; ring
    have h4 : Real.log (L / 10000) ≤ L / 10000 := by linarith [Real.log_le_sub_one_of_pos h2]
    have h5 : Real.log 10000 ≤ 10 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h10]
      calc (10000 : ℝ) ≤ (2.71 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he.le 10
    linarith
  -- Step 1: `H = 1/q ≤ 1/p ≤ L / (4 + 100 log L / L) ≤ L / 4 - 6 log L`!
  have hH_le : H ≤ L / 4 - 6 * Real.log L := by
    have hq_ge_p : p ≤ v3q p := v3q_ge_p (by linarith)
    have hH_le_invp : H ≤ 1 / p := by
      dsimp only [H, v3H]
      exact one_div_le_one_div_of_le hp0 hq_ge_p
    have h1p_le : 1 / p ≤ L / (4 + 100 * Real.log L / L) := by
      rw [div_le_div_iff₀ hp0 (by positivity), one_mul]
      linarith
    have hfrac : L / (4 + 100 * Real.log L / L) ≤ L / 4 - 6 * Real.log L := by
      rw [div_le_iff₀ (by positivity)]
      have hprod : (L / 4 - 6 * Real.log L) * (4 + 100 * Real.log L / L)
          = L + Real.log L - 600 * (Real.log L) ^ 2 / L := by
        field_simp [hL_pos.ne']; ring
      have hrem : 600 * (Real.log L) ^ 2 / L ≤ Real.log L := by
        rw [div_le_iff₀ hL_pos]
        nlinarith [hlogL_le, hlogL_pos]
      linarith
    exact hH_le_invp.trans (h1p_le.trans hfrac)
  -- Step 2: `exp(-H) ≥ n^{-1/4} * L^6`!
  have hexp_negH : (n : ℝ) ^ (-(1 / 4 : ℝ)) * L ^ 6 ≤ Real.exp (-H) := by
    have h1 : Real.exp (-(L / 4 - 6 * Real.log L)) ≤ Real.exp (-H) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(L / 4 - 6 * Real.log L)) = (n : ℝ) ^ (-(1 / 4 : ℝ)) * L ^ 6 := by
      rw [show -(L / 4 - 6 * Real.log L) = -(1 / 4 : ℝ) * L + 6 * Real.log L by ring,
        Real.exp_add, Real.rpow_def_of_pos hn_pos]
      have hL6 : Real.exp (6 * Real.log L) = L ^ 6 := by
        rw [mul_comm, Real.exp_mul, Real.exp_log hL_pos]; norm_cast
      rw [hL6]
      have hL_eq : Real.log (n : ℝ) = L := rfl
      rw [hL_eq]; congr 1; congr 1; ring
    linarith
  have hcond : H * L ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-2 * H) := by
    have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 12 ≤ Real.exp (-2 * H) := by
      have hsq := pow_le_pow_left₀ (by positivity) hexp_negH 2
      rw [mul_pow, ← Real.exp_natCast_mul, ← Real.rpow_mul_natCast hn_pos.le, ← pow_mul] at hsq
      norm_num at hsq
      rwa [show -(2 * H) = -2 * H by ring] at hsq
    have h2 : L ^ 12 ≤ (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-2 * H) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ)).le
      have hcan : (n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 12) = L ^ 12 := by
        rw [← mul_assoc, ← Real.rpow_add hn_pos]; norm_num
      linarith
    have hHL : H * L ^ (1 / 2 : ℝ) ≤ L ^ 12 := by
      have hH_le_L : H ≤ L := by linarith
      have hL12 : L ^ (1 / 2 : ℝ) ≤ L := by
        conv_rhs => rw [← Real.rpow_one L]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hL2 : L ^ 2 ≤ L ^ 12 := pow_le_pow_right₀ (by linarith) (by omega)
      nlinarith [hH_le_L, hL12, hL2, hH_pos, hL_pos]
    exact hHL.trans h2
  -- Step 3: Apply `v3TwoLayerSigma_bounds`!
  have hlb := (v3TwoLayerSigma_bounds (by linarith) hp0 hp1 hH_lo (by linarith) hL_n).2 hcond
  have hnum : L ^ 6 ≤ (n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-H) := by
    have hmul := mul_le_mul_of_nonneg_left hexp_negH (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ)).le
    have hcan : (n : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) ^ (-(1 / 4 : ℝ)) * L ^ 6) = L ^ 6 := by
      rw [← mul_assoc, ← Real.rpow_add hn_pos]; norm_num
    linarith
  have hden : H ^ (3 / 2 : ℝ) * L ^ (9 / 4 : ℝ) ≤ L ^ (15 / 4 : ℝ) := by
    have hH_le_L : H ^ (3 / 2 : ℝ) ≤ L ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hH_pos.le (by linarith) (by norm_num)
    have hprod : L ^ (3 / 2 : ℝ) * L ^ (9 / 4 : ℝ) = L ^ (15 / 4 : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    rw [← hprod]
    exact mul_le_mul_of_nonneg_right hH_le_L (by positivity)
  have hfrac : L ^ (9 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-H) / (H ^ (3 / 2 : ℝ) * L ^ (9 / 4 : ℝ)) := by
    calc L ^ (9 / 4 : ℝ) = L ^ 6 / L ^ (15 / 4 : ℝ) := by
          rw [← Real.rpow_natCast L 6, ← Real.rpow_sub hL_pos]; norm_num
      _ ≤ ((n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-H)) / (H ^ (3 / 2 : ℝ) * L ^ (9 / 4 : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
  have hsig : (10 : ℝ) ^ (-15 : ℤ) * L ^ (9 / 4 : ℝ) ≤ v3TwoLayerSigma n p := by
    calc (10 : ℝ) ^ (-15 : ℤ) * L ^ (9 / 4 : ℝ)
        ≤ (10 : ℝ) ^ (-15 : ℤ) * ((n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-H) / (H ^ (3 / 2 : ℝ) * L ^ (9 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (10 : ℝ) ^ (-15 : ℤ) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-H) / (H ^ (3 / 2 : ℝ) * L ^ (9 / 4 : ℝ)) := by ring
      _ ≤ v3TwoLayerSigma n p := hlb
  exact ⟨hH_le, hcond, hsig⟩

end ChiGnpE2E



