module

public import ChiGnpE2E.V3TwoLayerNonexist
public import ChiGnpE2E.V3TwoLayerPairs
public import ChiGnpE2E.V3TwoLayerNearSum
import Mathlib.Tactic

/-!
# Existence Above the Centre at a Frozen Reference Density (`V3TwoLayerExistence`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

For `G ~ G(n, p')` with `|p' - p| ≤ 2 (log L) √(p / N)` and all weights computed at `p`, this file
proves the Paley–Zygmund lower bound of Sections 12.3 and 12.6 of Paper 13 v3: with
`𝔮_i = E_p[min(1, e^{-J₀ - h} ℜ_k)^i]`, `h = D / √H`,
`(𝔮₁ - ε)² ≤ (𝔮₂ + ε) P_{p'}(χ(G) ≤ k)`, `ε = 10 / log L`.

The edge likelihood is capped on the typical event `e(G) ≤ p' N + 4 (log L) √(p N)`, so nearly equal
pairs need only one tilt.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Indicators, forcing and structural facts -/

/-- Indicator that no pair of `E` is an edge. -/
noncomputable def v3Ind {n : ℕ} (E : Finset (Sym2 (Fin n))) (G : SimpleGraph (Fin n)) : ℝ :=
  if Disjoint E G.edgeFinset then 1 else 0

theorem v3Ind_nonneg {n : ℕ} (E : Finset (Sym2 (Fin n))) (G : SimpleGraph (Fin n)) :
    0 ≤ v3Ind E G := by unfold v3Ind; split_ifs <;> norm_num

theorem v3Ind_le_one {n : ℕ} (E : Finset (Sym2 (Fin n))) (G : SimpleGraph (Fin n)) :
    v3Ind E G ≤ 1 := by unfold v3Ind; split_ifs <;> norm_num

theorem v3Ind_mul {n : ℕ} (E F : Finset (Sym2 (Fin n))) (G : SimpleGraph (Fin n)) :
    v3Ind E G * v3Ind F G = v3Ind (E ∪ F) G := by
  unfold v3Ind
  simp only [Finset.disjoint_union_left]
  by_cases h1 : Disjoint E G.edgeFinset <;> by_cases h2 : Disjoint F G.edgeFinset <;> simp [h1, h2]

theorem v3Ind_anti {n : ℕ} {E F : Finset (Sym2 (Fin n))} (h : E ⊆ F) (G : SimpleGraph (Fin n)) :
    v3Ind F G ≤ v3Ind E G := by
  unfold v3Ind
  by_cases h1 : Disjoint F G.edgeFinset
  · simp [h1, Finset.disjoint_of_subset_left h h1]
  · rw [ite_eq_right h1]; split_ifs <;> norm_num

/-- The graph `G` with the pairs of `E` deleted. -/
noncomputable def v3Del {n : ℕ} (G : SimpleGraph (Fin n)) (E : Finset (Sym2 (Fin n))) :
    SimpleGraph (Fin n) := graphOfFinset (G.edgeFinset \ E)

theorem v3Del_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) (E : Finset (Sym2 (Fin n))) :
    (v3Del G E).edgeFinset = G.edgeFinset \ E :=
  edgeFinset_graphOfFinset (Finset.sdiff_subset.trans (edgeFinset_subset_edgePairs G))

theorem v3Del_le {n : ℕ} (G : SimpleGraph (Fin n)) (E : Finset (Sym2 (Fin n))) : v3Del G E ≤ G := by
  rw [← SimpleGraph.edgeFinset_subset_edgeFinset, v3Del_edgeFinset]
  exact Finset.sdiff_subset

/-- Deleting pairs outside `F` does not change `v3Ind F`. -/
theorem v3Ind_del {n : ℕ} {E F : Finset (Sym2 (Fin n))} (h : Disjoint E F)
    (G : SimpleGraph (Fin n)) : v3Ind F (v3Del G E) = v3Ind F G := by
  have h1 : Disjoint F (G.edgeFinset \ E) ↔ Disjoint F G.edgeFinset := by
    constructor
    · intro h2
      rw [Finset.disjoint_left] at h2 h ⊢
      intro e he hG
      exact h2 he (Finset.mem_sdiff.mpr ⟨hG, fun hE => h hE he⟩)
    · intro h2; exact Finset.disjoint_of_subset_right Finset.sdiff_subset h2
  unfold v3Ind
  rw [v3Del_edgeFinset]
  simp only [h1]

/-- Forcing the pairs of `E` to be absent (exact form). -/
theorem gnpExp_force {n : ℕ} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {E : Finset (Sym2 (Fin n))}
    (hE : E ⊆ edgePairs n) (Φ : SimpleGraph (Fin n) → ℝ) :
    gnpExp n r (fun G => v3Ind E G * Φ G) = (1 - r) ^ E.card * gnpExp n r (fun G => Φ (v3Del G E)) :=
  gnpExp_disjoint_mul n h0 h1 hE Φ

/-- Forcing the pairs of `E` when the integrand does not increase under their deletion. -/
theorem gnpExp_force_le {n : ℕ} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {E : Finset (Sym2 (Fin n))}
    (hE : E ⊆ edgePairs n) {Φ Ψ : SimpleGraph (Fin n) → ℝ} (hΦ : ∀ G, Φ (v3Del G E) ≤ Ψ G) :
    gnpExp n r (fun G => v3Ind E G * Φ G) ≤ (1 - r) ^ E.card * gnpExp n r Ψ := by
  rw [gnpExp_force h0 h1 hE]
  exact mul_le_mul_of_nonneg_left (gnpExp_mono h0 h1 hΦ) (pow_nonneg (by linarith only [h1]) _)

/-- Linearity over finite sums. -/
theorem gnpExp_finset_sum {n : ℕ} {ι : Type*} (r : ℝ) (s : Finset ι)
    (f : ι → SimpleGraph (Fin n) → ℝ) :
    gnpExp n r (fun G => ∑ i ∈ s, f i G) = ∑ i ∈ s, gnpExp n r (f i) := by
  unfold gnpExp
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- The matchings of the two-layer normalizer. -/
noncomputable abbrev v3M (n : ℕ) (p : ℝ) : Finset (Finset (Finset (Fin n))) :=
  allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p)

/-- Abbreviation for `w_𝒮`. -/
noncomputable abbrev v3W (n k : ℕ) (p : ℝ) (𝒮 : Finset (Finset (Fin n))) : ℝ :=
  matchingWeight n k (v3ACut n p) (v3q p) 𝒮

/-- `ℜ_k(G) = ∑_𝒮 1_𝒮 w_𝒮`. -/
theorem v3Rk_eq_sum_ind {n k : ℕ} {p : ℝ} (G : SimpleGraph (Fin n)) :
    v3Rk n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G
      = ∑ 𝒮 ∈ v3M n p, v3Ind (matchingEdges 𝒮) G * v3W n k p 𝒮 := by
  rw [v3Rk_eq_sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun 𝒮 _ => ?_
  unfold v3Ind
  by_cases h : matchingIndep G 𝒮
  · rw [ite_eq_left h, ite_eq_left ((matchingIndep_iff_disjoint_edgeFinset G 𝒮).mp h), one_mul]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((matchingIndep_iff_disjoint_edgeFinset G 𝒮).mpr h')),
      zero_mul]

/-- Structural facts on `f ∈ HC_𝒮`. -/
theorem v3HC_facts {n k : ℕ} {p : ℝ} (R : V3Reg n k p) {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ v3M n p) {f : Fin (k - 𝒮.card) → Finset (Fin n)} (hf : f ∈ v3HC n k p 𝒮) :
    coloringEdges f ⊆ edgePairs n ∧ (coloringEdges f).card = v3HF n k p 𝒮 ∧
    Disjoint (coloringEdges f) (matchingEdges 𝒮) := by
  refine ⟨coloringEdges_subset_edgePairs f, ?_, ?_⟩
  · rw [coloringEdges_card_eq hf, v3HF_eq_sum R h𝒮]
  · exact coloringEdges_disjoint_matchingEdges fun c => (Finset.mem_filter.mp hf).2.1 c

/-- `F_𝒮` is close to `F_∅` on the scale of the tilt. -/
theorem v3HF_shift {n k : ℕ} {p δ : ℝ} (R : V3Reg n k p) (hδ : |δ| ≤ (v3L n) ^ 3 / (n : ℝ))
    {𝒮 : Finset (Finset (Fin n))} (h𝒮 : 𝒮 ∈ v3M n p) :
    |δ * ((v3HF n k p 𝒮 : ℝ) - v3FE n k p)| ≤ 1 / (100 * v3L n) := by
  have S := R.base.sizes
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  have hL_pos := S.L_pos
  have hn := S.n_pos
  have hempty : (∅ : Finset (Finset (Fin n))) ∈ v3M n p := empty_mem_matchingsIn _ _
  have h1 := (v3HF_bounds R h𝒮 hempty).2
  have hm1 : (v3L n) ^ 99 ≤ (v3TwoLayerMCap n p : ℝ) := S.m_lo
  have hm0 : (0 : ℝ) ≤ (v3TwoLayerMCap n p : ℝ) := Nat.cast_nonneg _
  have h2 : 2 * (v3L n) ^ 16 * (v3TwoLayerMCap n p : ℝ) + 2 * (v3L n) ^ 10
      ≤ 4 * (v3L n) ^ 16 * (v3TwoLayerMCap n p : ℝ) := by
    have h3 : (v3L n) ^ 10 * 1 ≤ (v3L n) ^ 16 * (v3TwoLayerMCap n p : ℝ) :=
      mul_le_mul (pow_le_pow_right₀ hL1 (by norm_num))
        ((one_le_pow₀ hL1).trans hm1) zero_le_one (by positivity)
    linarith only [h3]
  rw [abs_mul]
  calc |δ| * |(v3HF n k p 𝒮 : ℝ) - v3FE n k p|
      ≤ (v3L n) ^ 3 / (n : ℝ) * (4 * (v3L n) ^ 16 * (v3TwoLayerMCap n p : ℝ)) :=
        mul_le_mul hδ (h1.trans h2) (abs_nonneg _) (by positivity)
    _ = 4 * (v3L n) ^ 19 * (v3TwoLayerMCap n p : ℝ) / (n : ℝ) := by ring
    _ ≤ 1 / (100 * v3L n) := by
        rw [div_le_div_iff₀ hn (by positivity), one_mul]
        refine le_trans ?_ S.m_hi
        calc 4 * (v3L n) ^ 19 * (v3TwoLayerMCap n p : ℝ) * (100 * v3L n)
            = 400 * (v3L n) ^ 20 * (v3TwoLayerMCap n p : ℝ) := by ring
          _ ≤ (v3L n) ^ 100 * (v3TwoLayerMCap n p : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ hm0
              calc 400 * (v3L n) ^ 20 ≤ v3L n * (v3L n) ^ 20 :=
                    mul_le_mul_of_nonneg_right (le_trans (by norm_num) S.L_big) (by positivity)
                _ = (v3L n) ^ 21 := by ring
                _ ≤ _ := pow_le_pow_right₀ hL1 (by norm_num)

/-- `|e^x - 1| ≤ 2 |x|` for `|x| ≤ 1 / 2`. -/
theorem abs_exp_sub_one_le_two {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.exp x - 1| ≤ 2 * |x| := by
  have h1 := Real.abs_exp_sub_one_le (x := x) (by linarith only [hx])
  exact h1

/-! ### Part 2: The test statistic -/

/-- Edge cap of the typical event. -/
noncomputable def v3Cap (n : ℕ) (p p' : ℝ) : ℝ :=
  p' * (n.choose 2 : ℝ) + 4 * Real.log (v3L n) * Real.sqrt (p * (n.choose 2 : ℝ))

/-- Indicator of the typical event `e(G) ≤ p' N + 4 (log L) √(p N)`. -/
noncomputable def v3Typ (n : ℕ) (p p' : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  if (G.edgeFinset.card : ℝ) ≤ v3Cap n p p' then 1 else 0

/-- Per-coloring weight `g_𝒮 = w_𝒮 e^{q F_𝒮} / |HC_𝒮|`. -/
noncomputable def v3GW (n k : ℕ) (p : ℝ) (𝒮 : Finset (Finset (Fin n))) : ℝ :=
  v3W n k p 𝒮 * Real.exp (v3q p * (v3HF n k p 𝒮 : ℝ)) / ((v3HC n k p 𝒮).card : ℝ)

/-- Weighted count of proper partitions with rounded histograms. -/
noncomputable def v3Xsum (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ 𝒮 ∈ v3M n p, ∑ f ∈ v3HC n k p 𝒮,
    v3GW n k p 𝒮 * (v3Ind (matchingEdges 𝒮) G * v3Ind (coloringEdges f) G)

/-- Logarithmic floor `J₀ + h`. -/
noncomputable def v3Floor (n : ℕ) (p : ℝ) : ℝ := Real.exp (v3J0 n p + v3Gap n p)

/-- `ℜ⁺ = max(ℜ_k, e^{J₀ + h})`. -/
noncomputable def v3RP (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  v3RkPlus n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) (v3Floor n p) G

/-- The test statistic. -/
noncomputable def v3Y (n k : ℕ) (p p' : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  v3Typ n p p' G * (Real.exp (v3Theta n k p p' * (G.edgeFinset.card : ℝ))
    * (v3Xsum n k p G / v3RP n k p G))

theorem v3RP_pos (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : 0 < v3RP n k p G :=
  v3RkPlus_pos _ _ _ _ _ _ _

theorem v3RP_anti {n : ℕ} (k : ℕ) (p : ℝ) {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ ≤ G₂) :
    v3RP n k p G₂ ≤ v3RP n k p G₁ := v3RkPlus_antitone _ _ _ _ _ _ h

theorem v3Floor_le_RP (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) :
    v3Floor n p ≤ v3RP n k p G := le_max_right _ _

theorem v3Rk_le_RP (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) :
    v3Rk n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G ≤ v3RP n k p G := le_max_left _ _

theorem v3GW_nonneg (n k : ℕ) (p : ℝ) (𝒮 : Finset (Finset (Fin n))) : 0 ≤ v3GW n k p 𝒮 :=
  div_nonneg (mul_nonneg (matchingWeight_pos _ _ _ _ _).le (Real.exp_pos _).le) (Nat.cast_nonneg _)

theorem v3Xsum_nonneg (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : 0 ≤ v3Xsum n k p G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (v3GW_nonneg _ _ _ _) (mul_nonneg (v3Ind_nonneg _ _) (v3Ind_nonneg _ _))

theorem v3Typ_nonneg (n : ℕ) (p p' : ℝ) (G : SimpleGraph (Fin n)) : 0 ≤ v3Typ n p p' G := by
  unfold v3Typ; split_ifs <;> norm_num

theorem v3Y_nonneg (n k : ℕ) (p p' : ℝ) (G : SimpleGraph (Fin n)) : 0 ≤ v3Y n k p p' G :=
  mul_nonneg (v3Typ_nonneg _ _ _ _) (mul_nonneg (Real.exp_pos _).le
    (div_nonneg (v3Xsum_nonneg _ _ _ _) (v3RP_pos _ _ _ _).le))

/-- `Y > 0` implies `χ(G) ≤ k`. -/
theorem chromaticNumber_le_of_v3Y_pos {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p)
    (G : SimpleGraph (Fin n)) (h : 0 < v3Y n k p p' G) : G.chromaticNumber ≤ (k : ℕ∞) := by
  have hX : v3Xsum n k p G ≠ 0 := by
    intro h0
    unfold v3Y at h
    rw [h0, zero_div, mul_zero, mul_zero] at h
    exact lt_irrefl _ h
  obtain ⟨𝒮, h𝒮, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hX
  obtain ⟨f, hf, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have h3 := right_ne_zero_of_mul h2
  have h4 : Disjoint (matchingEdges 𝒮) G.edgeFinset := by
    by_contra hc
    exact left_ne_zero_of_mul h3 (ite_eq_right hc)
  have h5 : Disjoint (coloringEdges f) G.edgeFinset := by
    by_contra hc
    exact right_ne_zero_of_mul h3 (ite_eq_right hc)
  exact chromaticNumber_le_of_matching_and_histColoring R.hk1 (R.matching_central h𝒮).1.le
    (Finset.mem_filter.mp h𝒮).2.1 hf h4 h5

/-- Weight identity `|HC_𝒮| g_𝒮 e^{-q F_𝒮} = w_𝒮`. -/
theorem v3GW_sum {n k : ℕ} {p : ℝ} (R : V3Reg n k p) {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ v3M n p) :
    ((v3HC n k p 𝒮).card : ℝ) * v3GW n k p 𝒮
      = v3W n k p 𝒮 * Real.exp (v3q p * (v3HF n k p 𝒮 : ℝ)) := by
  have h : ((v3HC n k p 𝒮).card : ℝ) ≠ 0 := by
    exact_mod_cast (v3HC_weight_le R h𝒮).1.ne'
  unfold v3GW
  field_simp

/-! ### Part 3: First moment -/

/-- Number of matchings with at most `m` members. -/
theorem card_matchingsIn_le {n m : ℕ} (ℱ : Finset (Finset (Fin n))) :
    (matchingsIn m ℱ).card ≤ (ℱ.card + 1) ^ m := by
  have h1 : (matchingsIn m ℱ).card ≤ ∑ j ∈ Finset.range (m + 1), ℱ.card.choose j := by
    have h2 : matchingsIn m ℱ ⊆ (Finset.range (m + 1)).biUnion fun j => ℱ.powersetCard j := by
      intro 𝒮 h
      obtain ⟨h3, -, h4⟩ := Finset.mem_filter.mp h
      exact Finset.mem_biUnion.mpr ⟨𝒮.card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp h3, rfl⟩⟩
    refine (Finset.card_le_card h2).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
    exact Finset.sum_congr rfl fun j _ => Finset.card_powersetCard _ _
  refine h1.trans ?_
  have h3 : ∀ M m : ℕ, ∑ j ∈ Finset.range (m + 1), M ^ j ≤ (M + 1) ^ m := by
    intro M m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h4 : M ^ (m + 1) ≤ M * (M + 1) ^ m := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ M) m)
      calc _ ≤ (M + 1) ^ m + M * (M + 1) ^ m := Nat.add_le_add ih h4
        _ = (M + 1) ^ (m + 1) := by ring
  exact (Finset.sum_le_sum fun j _ => Nat.choose_le_pow _ _).trans (h3 _ _)

/-- Insertion multipliers are at most `e^{3L}`, hence `w_𝒮 ≤ e^{3 L |𝒮|} w_∅`. -/
theorem v3W_le {n k : ℕ} {p : ℝ} (R : V3Reg n k p) :
    ∀ 𝒮 ∈ v3M n p, v3W n k p 𝒮
      ≤ Real.exp (3 * v3L n * (𝒮.card : ℝ)) * Real.exp (v3SInt (v3ACut n p - 2) (v3q p) n k) := by
  have S := R.base.sizes
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hρ : ∀ u, (u = v3ACut n p ∨ u = v3ACut n p - 1) →
      v3RhoHat n k (v3ACut n p) (v3TwoLayerMCap n p) u (v3q p) ≤ Real.exp (3 * v3L n) := by
    intro u hu
    have h1 := (v3RhoHat_le_of_insertion R.hL36 R.hp0 R.hp1 R.hH_lo24 R.hH_hi R.hL_n R.hk1
      R.hk_band hu).2
    set ρ := v3RhoHat n k (v3ACut n p) (v3TwoLayerMCap n p) u (v3q p)
    have hρ0 : 0 ≤ ρ := v3RhoHat_nonneg _ _ _ _ _ _
    have hloc := v3ACut_location_bounds (le_trans (by norm_num) S.L_big) R.hp0 R.hp1 S.logL_le_H
      (by linarith only [S.H_le, S.L_pos]) R.hL_n
    have hmu : 1 / Real.log (v3L n) ≤ v3Mu n p u := by
      rcases hu with h | h
      · rw [h]; exact hloc.2.1.1
      · rw [h]
        have h2 := hloc.2.2.1.1
        have h3 : 1 ≤ (1 / 2 : ℝ) * ((n : ℝ) / v3S0 n p) := by
          have hs0 : 0 < v3S0 n p := lt_of_lt_of_le (by
            have := S.L_pos
            have : 0 < v3H p := lt_of_lt_of_le (by norm_num) S.H_big
            positivity) S.s0_lo
          have h4 : 2 * v3S0 n p ≤ (n : ℝ) := by
            have h5 : v3S0 n p ≤ (v3L n) ^ 2 := by
              nlinarith only [mul_le_mul_of_nonneg_right S.H_le S.L_pos.le, S.s0_hi]
            have h6 : (v3L n) ^ 3 ≤ (n : ℝ) :=
              (pow_le_pow_right₀ (by linarith only [hL100]) (by norm_num)).trans S.n_ge
            nlinarith only [h5, h6, hL100, sq_nonneg (v3L n)]
          have h7 : 2 ≤ (n : ℝ) / v3S0 n p := by rw [le_div_iff₀ hs0]; exact h4
          linarith only [h7]
        have h8 : 0 ≤ v3Mu n p (v3ACut n p) := v3Mu_nonneg _ _ (by linarith only [R.hp1])
        have h9 := mul_le_mul_of_nonneg_right h3 h8
        linarith only [hloc.2.1.1, h2, h9]
    have hlog0 : 0 ≤ Real.log (1 + ρ) := Real.log_nonneg (by linarith only [hρ0])
    -- pass through the bound of `ρ̂_u` by `ρ_u`
    have h2 := (v3RhoHat_le_of_insertion R.hL36 R.hp0 R.hp1 R.hH_lo24 R.hH_hi R.hL_n R.hk1
      R.hk_band hu).1
    refine h2.trans ?_
    obtain ⟨hb, hk_pos, -, -, -, hkn⟩ := R.k_facts
    have hAcast : ((v3ACut n p - 2 : ℕ) : ℝ) = (v3ACut n p : ℝ) - 2 := by
      rw [Nat.cast_sub (by have := S.a_ge; omega)]; norm_num
    have hins := (v3_twoLayer_insertion_identity (r := 0) (y := 0) R.hL6 R.hp0 R.hp1 R.hH_lo8
      R.hH_hi R.hL_n R.hk1 R.hk_band (Nat.zero_le _) (Nat.zero_le _) hu).2.2.1
    have hTn : v3TwoLayerT n p ≤ (n : ℝ) := by
      refine le_trans (le_mul_of_one_le_left S.T_nonneg ?_) S.T_hi
      exact one_le_pow₀ (by linarith only [hL100])
    have hu' : u ∈ ({v3ACut n p - 2, v3ACut n p - 1, v3ACut n p} : Finset ℕ) := by
      rcases hu with h | h <;> rw [h] <;> simp
    have hTu := hloc.2.2.2.2.1 u hu'
    have h3 := v3PiExtrap_asymp_TProxy R.hL6 R.hp0 R.hp1
      (max_le (le_trans (by norm_num) S.H_big) S.logL_le_H) R.hH_hi R.hL_n R.hk1 R.hk_band hu'
    have hH_pos : 0 < v3H p := lt_of_lt_of_le (by norm_num) S.H_big
    have h4 : (10 : ℝ) ^ 11 * (1 / Real.sqrt (v3H p) + (v3L n) ^ (-(1 / 3 : ℝ))) ≤ v3L n / 4 := by
      have h5 : (1 : ℝ) / Real.sqrt (v3H p) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr hH_pos)]
        exact Real.one_le_sqrt.mpr (le_trans (by norm_num) S.H_big)
      have h6 : (v3L n) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hL100]) (by norm_num)
      have h7 : (10 : ℝ) ^ 11 * 2 ≤ v3L n / 4 := by
        have := S.L_big
        have h8 : (10 : ℝ) ^ 110 / 4 ≤ v3L n / 4 := by linarith only [this]
        exact le_trans (by norm_num) h8
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add h5 h6) (by norm_num)) ?_
      linarith only [h7]
    have hs_pos : 0 < (n : ℝ) / (k : ℝ) := div_pos S.n_pos hk_pos
    have hνpos := (v3SaddleNu_spec (A₀ := v3ACut n p - 2) (by have := S.a_ge; omega) (v3q p) hs_pos
      (by rw [hAcast]
          have hH100 : (100 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
          linarith only [(abs_le.mp hb).2, S.a_lo, hH100])).1
    have hπpos : 0 < v3PiExtrap (v3ACut n p - 2) (v3q p) ((n : ℝ) / (k : ℝ)) u := by
      refine div_pos ?_ (tiltedZ_pos _ hνpos _)
      unfold tiltedWeight; positivity
    have hTu_pos : 0 < v3TProxy n p u := by
      unfold v3TProxy
      have : 0 < v3S0 n p := lt_of_lt_of_le (by have := S.L_pos; positivity) S.s0_lo
      have := S.n_pos
      positivity
    have h5 := (abs_le.mp (h3.trans h4)).2
    rw [Real.log_le_iff_le_exp (div_pos (mul_pos hk_pos hπpos) hTu_pos), div_le_iff₀ hTu_pos] at h5
    have hmu_pos : 0 < v3Mu n p u := lt_of_lt_of_le (one_div_pos.mpr S.logL_pos) hmu
    have h6 : (k : ℝ) * v3PiExtrap (v3ACut n p - 2) (v3q p) ((n : ℝ) / (k : ℝ)) u / v3Mu n p u
        ≤ Real.exp (v3L n / 4) * (Real.exp 12 * (n : ℝ)) * Real.log (v3L n) := by
      rw [div_le_iff₀ hmu_pos]
      have h7 : 1 ≤ Real.log (v3L n) * v3Mu n p u := by
        rw [div_le_iff₀ S.logL_pos] at hmu; linarith only [hmu]
      calc _ ≤ Real.exp (v3L n / 4) * v3TProxy n p u := h5
        _ ≤ Real.exp (v3L n / 4) * (Real.exp 12 * (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (hTu.2.trans ?_) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left hTn (Real.exp_pos _).le
        _ ≤ Real.exp (v3L n / 4) * (Real.exp 12 * (n : ℝ)) * (Real.log (v3L n) * v3Mu n p u) :=
            le_mul_of_one_le_right (by have := S.n_pos; positivity) h7
        _ = _ := by ring
    have hlogexp : Real.log (v3L n) ≤ Real.exp (v3L n / 4) := by
      have := Real.add_one_le_exp (v3L n / 4)
      linarith only [this, S.logL_le_L, S.L_pos]
    have h8 : (v3L n) ^ 8 * Real.exp (-v3H p) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) S.expH
      exact pow_le_pow_right₀ (by linarith only [hL100]) (by norm_num)
    calc _ ≤ Real.exp (v3L n / 4) * (Real.exp 12 * (n : ℝ)) * Real.log (v3L n) * Real.exp 1 :=
          mul_le_mul h6 (Real.exp_le_exp.mpr h8) (Real.exp_pos _).le
            (by have := S.n_pos; have := S.logL_pos; positivity)
      _ ≤ Real.exp (v3L n / 4) * (Real.exp 12 * Real.exp (v3L n)) * Real.exp (v3L n / 4)
            * Real.exp 1 := by
          rw [← S.n_eq]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hlogexp (by have := S.n_pos; positivity)
      _ = Real.exp (v3L n / 4 + (12 + v3L n) + v3L n / 4 + 1) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hL100])
  have h0 : Real.exp (v3SInt (v3ACut n p - 2) (v3q p) n k) = v3W n k p ∅ := by
    unfold v3W matchingWeight matchingVerts; simp
  intro 𝒮 h𝒮
  induction 𝒮 using Finset.induction_on with
  | empty => rw [h0]; simp
  | @insert W 𝒯 hW ih =>
    obtain ⟨hsub, hdisj, hcard⟩ := Finset.mem_filter.mp h𝒮
    have hsub' := Finset.mem_powerset.mp hsub
    have h𝒯 : 𝒯 ∈ v3M n p := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        ((Finset.subset_insert _ _).trans hsub'), ?_, ?_⟩
      · exact hdisj.subset (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
      · exact (Finset.card_le_card (Finset.subset_insert _ _)).trans hcard
    have hih := ih h𝒯
    have hWl := hsub' (Finset.mem_insert_self W 𝒯)
    have hWcard : W.card = v3ACut n p ∨ W.card = v3ACut n p - 1 := by
      rcases Finset.mem_union.mp hWl with h | h
      · exact Or.inl (Finset.mem_powersetCard.mp h).2
      · exact Or.inr (Finset.mem_powersetCard.mp h).2
    rw [Finset.card_insert_of_notMem hW] at hcard ⊢
    -- one insertion
    have hstep : v3W n k p (insert W 𝒯)
        ≤ v3RhoHat n k (v3ACut n p) (v3TwoLayerMCap n p) W.card (v3q p) * v3W n k p 𝒯 := by
      obtain ⟨hc𝒯, hv𝒯⟩ := matching_card_facts h𝒯
      have hverts : (matchingVerts (insert W 𝒯)).card = (matchingVerts 𝒯).card + W.card := by
        unfold matchingVerts
        rw [Finset.biUnion_insert, Finset.card_union_of_disjoint, add_comm]
        · rfl
        · rw [Finset.disjoint_biUnion_right]
          intro U hU
          exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hU)) (fun h => hW (h ▸ hU))
      set y := (matchingVerts 𝒯).card
      have hmem : ((𝒯.card, y) : ℕ × ℕ) ∈ ((Finset.range (v3TwoLayerMCap n p))
          ×ˢ (Finset.range (v3ACut n p * v3TwoLayerMCap n p + 1))).filter
          (fun ry => ry.2 ≤ v3ACut n p * ry.1) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr ?_⟩, hv𝒯⟩
        exact Nat.lt_succ_of_le (hv𝒯.trans (Nat.mul_le_mul_left _ hc𝒯))
      have hle : Real.exp (v3SInt (v3ACut n p - 2) (v3q p) (n - (y + W.card)) (k - (𝒯.card + 1))
          - v3SInt (v3ACut n p - 2) (v3q p) (n - y) (k - 𝒯.card))
          ≤ v3RhoHat n k (v3ACut n p) (v3TwoLayerMCap n p) W.card (v3q p) := by
        unfold v3RhoHat
        rw [dite_eq_left ⟨_, hmem⟩]
        exact Finset.le_sup' (f := fun ry : ℕ × ℕ =>
          Real.exp (v3SInt (v3ACut n p - 2) (v3q p) (n - (ry.2 + W.card)) (k - (ry.1 + 1))
            - v3SInt (v3ACut n p - 2) (v3q p) (n - ry.2) (k - ry.1))) hmem
      have heq : v3W n k p (insert W 𝒯)
          = Real.exp (v3SInt (v3ACut n p - 2) (v3q p) (n - (y + W.card)) (k - (𝒯.card + 1))
            - v3SInt (v3ACut n p - 2) (v3q p) (n - y) (k - 𝒯.card)) * v3W n k p 𝒯 := by
        unfold v3W matchingWeight
        rw [hverts, Finset.card_insert_of_notMem hW, ← Real.exp_add]
        congr 1; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hle (matchingWeight_pos _ _ _ _ _).le
    calc v3W n k p (insert W 𝒯)
        ≤ Real.exp (3 * v3L n) * (Real.exp (3 * v3L n * (𝒯.card : ℝ))
            * Real.exp (v3SInt (v3ACut n p - 2) (v3q p) n k)) :=
          hstep.trans (mul_le_mul (hρ _ hWcard) hih (matchingWeight_pos _ _ _ _ _).le
            (Real.exp_pos _).le)
      _ = _ := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- Logarithmic price of the labels created by deleting the pairs of `E`. -/
noncomputable def v3Cost (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) (E : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ W ∈ (twoLayerLabels n (v3ACut n p)).filter
      (fun W => (indepEdges W ∩ G.edgeFinset).Nonempty ∧ indepEdges W ∩ G.edgeFinset ⊆ E),
    Real.log (1 + v3RhoHat n k (v3ACut n p) (v3TwoLayerMCap n p) W.card (v3q p))

theorem v3_logRho_nonneg (n k : ℕ) (p : ℝ) (u : ℕ) :
    0 ≤ Real.log (1 + v3RhoHat n k (v3ACut n p) (v3TwoLayerMCap n p) u (v3q p)) :=
  Real.log_nonneg (by linarith only [v3RhoHat_nonneg n k (v3ACut n p) (v3TwoLayerMCap n p) u (v3q p)])

/-- Deleting `E` multiplies `ℜ⁺` by at most `e^{cost}`. -/
theorem v3RP_del_le (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) (E : Finset (Sym2 (Fin n))) :
    v3RP n k p (v3Del G E) ≤ Real.exp (v3Cost n k p G E) * v3RP n k p G := by
  have h := v3RkPlus_sdiff_le_prod_rhoHat n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p)
    (C := v3Floor n p) (Real.exp_pos _).le G E
  refine h.trans (le_of_eq ?_)
  unfold v3Cost v3RP
  rw [Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun W _ => ?_
  rw [Real.exp_log]
  linarith only [v3RhoHat_nonneg n k (v3ACut n p) (v3TwoLayerMCap n p) W.card (v3q p)]

/-- Averaged over `f ∈ HC_𝒮`, the cost is at most the planting envelope. -/
theorem v3_avg_cost {n k : ℕ} {p : ℝ} (R : V3Reg n k p) {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ v3M n p) (G : SimpleGraph (Fin n)) :
    ∑ f ∈ v3HC n k p 𝒮, v3Cost n k p G (coloringEdges f)
      ≤ ((v3HC n k p 𝒮).card : ℝ) * plantingEnv n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p)
          (upperEnvelopeHist n k p) G := by
  have S := R.base.sizes
  have hpos : 0 < (v3HC n k p 𝒮).card := (v3HC_weight_le R h𝒮).1
  have hposR : (0 : ℝ) < ((v3HC n k p 𝒮).card : ℝ) := by exact_mod_cast hpos
  have hs := v3Hist_spec R h𝒮
  have henv0 : ∀ i, 0 ≤ upperEnvelopeHist n k p i := fun i => (Nat.cast_nonneg _).trans (hs.env i)
  have ha_n : v3ACut n p + v3ACut n p * v3TwoLayerMCap n p ≤ n := by
    have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
    have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
    have hm1 : (1 : ℝ) ≤ (v3TwoLayerMCap n p : ℝ) := (one_le_pow₀ hL1).trans S.m_lo
    have h1 : (v3ACut n p : ℝ) + (v3ACut n p : ℝ) * (v3TwoLayerMCap n p : ℝ) ≤ (n : ℝ) := by
      refine le_trans ?_ S.m_hi
      have h2 : (v3ACut n p : ℝ) * 1 ≤ (v3ACut n p : ℝ) * (v3TwoLayerMCap n p : ℝ) :=
        mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg _)
      have h3 : (v3ACut n p : ℝ) * (v3TwoLayerMCap n p : ℝ)
          ≤ 2 * (v3L n) ^ 2 * (v3TwoLayerMCap n p : ℝ) :=
        mul_le_mul_of_nonneg_right S.a_leL2 (Nat.cast_nonneg _)
      have h4 : 4 * (v3L n) ^ 2 * (v3TwoLayerMCap n p : ℝ)
          ≤ (v3L n) ^ 100 * (v3TwoLayerMCap n p : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        calc 4 * (v3L n) ^ 2 ≤ v3L n * (v3L n) ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith only [hL100]) (sq_nonneg _)
          _ = (v3L n) ^ 3 := by ring
          _ ≤ _ := pow_le_pow_right₀ hL1 (by norm_num)
      linarith only [h2, h3, h4]
    exact_mod_cast h1
  have hswap : ∑ f ∈ v3HC n k p 𝒮, v3Cost n k p G (coloringEdges f)
      = ∑ W ∈ twoLayerLabels n (v3ACut n p), if (indepEdges W ∩ G.edgeFinset).Nonempty then
          Real.log (1 + v3RhoHat n k (v3ACut n p) (v3TwoLayerMCap n p) W.card (v3q p))
            * (((v3HC n k p 𝒮).filter
              fun f => indepEdges W ∩ G.edgeFinset ⊆ coloringEdges f).card : ℝ) else 0 := by
    unfold v3Cost
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    by_cases h : (indepEdges W ∩ G.edgeFinset).Nonempty
    · rw [ite_eq_left h, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases h2 : indepEdges W ∩ G.edgeFinset ⊆ coloringEdges f <;> simp [h, h2]
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun f _ => ite_eq_right fun h2 => h h2.1
  rw [hswap]
  unfold plantingEnv
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun W hW => ?_
  have hWa : W.card ≤ v3ACut n p := by
    rcases Finset.mem_union.mp hW with h | h
    · exact (Finset.mem_powersetCard.mp h).2.le
    · rw [(Finset.mem_powersetCard.mp h).2]; omega
  by_cases h : (indepEdges W ∩ G.edgeFinset).Nonempty
  · rw [ite_eq_left h, ite_eq_left h]
    have hfr := planting_cond_fraction_le h𝒮 (l := k - 𝒮.card)
      (supp := Finset.Icc (v3TwoLayerILo n k p) (v3ACut n p - 2)) (m := v3Hist n k p 𝒮)
      (fun t ht => (Finset.mem_Icc.mp ht).2) hs.env henv0 G W (by omega) hpos
    have h1 := (div_le_iff₀ hposR).mp hfr
    have h2 := mul_le_mul_of_nonneg_left h1 (v3_logRho_nonneg n k p W.card)
    refine h2.trans (le_of_eq ?_)
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Lower tail of the number of edges inside a fixed set of pairs. -/
theorem gnpProb_inter_lower_tail {n : ℕ} {r t : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) (ht : 0 ≤ t)
    {E : Finset (Sym2 (Fin n))} (hE : E ⊆ edgePairs n) (hpos : 0 < E.card) :
    gnpExp n r (fun G => if ((G.edgeFinset ∩ E).card : ℝ) ≤ (E.card : ℝ) * r - t then (1 : ℝ) else 0)
      ≤ Real.exp (-(t ^ 2) / (2 * (E.card : ℝ) * r)) := by
  have h := gnpExp_of_inter_eq n r hE
    (fun T => if (T.card : ℝ) ≤ (E.card : ℝ) * r - t then (1 : ℝ) else 0)
  rw [h]
  exact powersetProb_card_lower_subgaussian E h0 h1 ht hpos

/-- `p₁ ≤ 3 p` and `p ≥ 1 / L`. -/
theorem v3_p1_le {n k : ℕ} {p r : ℝ} (R : V3Reg n k p) (hr0 : 0 < r) (hr1 : r < 1)
    (hq : |v3q r - v3q p| ≤ (v3L n) ^ 3 / (n : ℝ)) : r ≤ 3 * p ∧ 1 / v3L n ≤ p := by
  have S := R.base.sizes
  have hL_pos := S.L_pos
  have hH_pos : 0 < v3H p := lt_of_lt_of_le (by norm_num) S.H_big
  have hp : 1 / v3L n ≤ p := by
    have h1 := v3q_le_p_add_sq R.hp0.le R.hp1
    rw [S.q_eq] at h1
    have h2 : 1 / v3H p ≤ 2 * p := by nlinarith only [h1, R.hp0, R.hp1]
    have h3 : 2 / v3L n ≤ 1 / v3H p := by
      rw [div_le_div_iff₀ hL_pos hH_pos]; linarith only [S.H_le]
    have h4 : 2 / v3L n = 2 * (1 / v3L n) := by ring
    linarith only [h2, h3, h4]
  refine ⟨?_, hp⟩
  have h1 := abs_sub_le_abs_v3q_sub hr0.le hr1 R.hp0.le (by linarith only [R.hp1] : p < 1)
  have h2 : (v3L n) ^ 3 / (n : ℝ) ≤ 1 / v3L n := by
    rw [div_le_div_iff₀ S.n_pos hL_pos, one_mul]
    calc (v3L n) ^ 3 * v3L n = (v3L n) ^ 4 := by ring
      _ ≤ _ := (pow_le_pow_right₀ (le_trans (by norm_num) S.L_big) (by norm_num)).trans S.n_ge
  linarith only [(abs_le.mp (h1.trans hq)).2, h2, hp, R.hp0]

/-- After deleting the pairs of a residual partition, the graph is typical unless the total edge
count is high or the deleted edge count is low. -/
theorem v3_typical_after_forcing {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p) (hf : V3Frozen n p p')
    {𝒮 : Finset (Finset (Fin n))} (h𝒮 : 𝒮 ∈ v3M n p) :
    let r := v3PT p' (v3Theta n k p p')
    let d := Real.log (v3L n) * Real.sqrt (p * (n.choose 2 : ℝ))
    r * (n.choose 2 : ℝ) - (v3HF n k p 𝒮 : ℝ) * r + 3 * d ≤ v3Cap n p p' ∧
    (n : ℝ) / (48 * (v3L n) ^ 2) ≤ d ^ 2 / (2 * (v3HF n k p 𝒮 : ℝ) * r) ∧ 0 < d := by
  intro r d
  have S := R.base.sizes
  have T := v3_tilt_facts R hf
  have X := v3_tilt_exp R hf
  obtain ⟨hlogL, hlog100⟩ := v3_logL_small R.base
  have hL_pos := S.L_pos
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  have hn := S.n_pos
  have hdens := v3_tilted_density R hf (i := 1) zero_le_one (by norm_num)
  rw [one_mul] at hdens
  obtain ⟨hlam, hr0, hr1, hq1, hq1c⟩ := hdens
  obtain ⟨hr3, hpL⟩ := v3_p1_le R hr0 hr1 hq1c
  have hN_pos : 0 < (n.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) T.N_lo
  have hpN : 0 < p * (n.choose 2 : ℝ) := mul_pos R.hp0 hN_pos
  have hd_pos : 0 < d := mul_pos S.logL_pos (Real.sqrt_pos.mpr hpN)
  have hempty : (∅ : Finset (Finset (Fin n))) ∈ v3M n p := empty_mem_matchingsIn _ _
  obtain ⟨⟨hF1, hF2⟩, hF3⟩ := v3HF_bounds R h𝒮 hempty
  set F𝒮 := (v3HF n k p 𝒮 : ℝ) with hF𝒮
  have hs0_pos : 0 < v3S0 n p := lt_of_lt_of_le (by
    have : 0 < v3H p := lt_of_lt_of_le (by norm_num) S.H_big
    positivity) S.s0_lo
  have hF𝒮_pos : 0 < F𝒮 := lt_of_lt_of_le (by positivity) hF1
  have hsL : v3S0 n p ≤ (v3L n) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right S.H_le hL_pos.le, S.s0_hi]
  -- `d ≥ n / (2 L)`
  have hd_lo : (n : ℝ) / (2 * v3L n) ≤ d := by
    have h1 : (n : ℝ) / (2 * v3L n) ≤ Real.sqrt (p * (n.choose 2 : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h2 : (1 / v3L n) * ((n : ℝ) ^ 2 / 4) ≤ p * (n.choose 2 : ℝ) :=
        mul_le_mul hpL T.N_lo (by positivity) R.hp0.le
      refine le_trans ?_ h2
      have h3 : ((n : ℝ) / (2 * v3L n)) ^ 2 = (1 / v3L n) * ((n : ℝ) ^ 2 / 4) * (1 / v3L n) := by
        field_simp; ring
      rw [h3]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one hL_pos]; exact hL1
    refine h1.trans ?_
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith only [hlog100])
  refine ⟨?_, ?_, hd_pos⟩
  · -- `r N ≤ p' N + p' F + 600 L⁴`
    have hr_pos : 0 < 1 - p' := by linarith only [T.p'_le]
    have hl := v3_log_lam T.p'_pos.le (by linarith only [T.p'_le]) T.θ_pos.le
      (by linarith only [X.θ_small, T.θ_pos])
    set θ := v3Theta n k p p'
    set l1 := Real.log (v3Lam p' θ)
    have hrle : r ≤ p' + (1 - p') * l1 := by
      have h1 : 1 - r = (1 - p') * Real.exp (-l1) := by
        have h2 : 1 - r = (1 - p') / v3Lam p' θ := by
          change 1 - v3PT p' θ = _
          unfold v3PT
          rw [eq_div_iff hlam.ne', sub_mul, div_mul_cancel₀ _ hlam.ne', one_mul]
          unfold v3Lam; ring
        rw [h2, Real.exp_neg, Real.exp_log hlam]; rfl
      have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-l1)) hr_pos.le
      linarith only [h1, h3]
    have hl1' : l1 ≤ p' * θ + 2 * θ ^ 2 := by
      have h1 := (abs_le.mp hl.1).2
      have h2 : p' * (1 - p') * θ ^ 2 / 2 ≤ θ ^ 2 / 2 := by
        have : p' * (1 - p') ≤ 1 := by nlinarith only [T.p'_pos, hr_pos, T.p'_le]
        have := mul_le_mul_of_nonneg_right this (sq_nonneg θ)
        linarith only [this]
      have h3 : 11 * θ ^ 3 ≤ 11 / 8 * θ ^ 2 := by
        have h4 : θ ≤ 1 / 8 := by linarith only [X.θ_small]
        have := mul_le_mul_of_nonneg_right h4 (sq_nonneg θ)
        have h5 : θ ^ 3 = θ * θ ^ 2 := by ring
        rw [h5]; linarith only [this]
      linarith only [h1, h2, h3, sq_nonneg θ]
    have hNθ2 : (n.choose 2 : ℝ) * (2 * θ ^ 2) ≤ 100 * (v3L n) ^ 4 := by
      have h1 : θ ^ 2 ≤ (10 * (v3L n) ^ 2 / (n : ℝ)) ^ 2 := pow_le_pow_left₀ T.θ_pos.le T.θ_hi 2
      calc (n.choose 2 : ℝ) * (2 * θ ^ 2)
          ≤ (n : ℝ) ^ 2 / 2 * (2 * (10 * (v3L n) ^ 2 / (n : ℝ)) ^ 2) :=
            mul_le_mul T.N_hi (by linarith only [h1]) (by positivity) (by positivity)
        _ = 100 * (v3L n) ^ 4 := by field_simp; ring
    have hrN : r * (n.choose 2 : ℝ) ≤ p' * (n.choose 2 : ℝ) + p' * v3FE n k p
        + 100 * (v3L n) ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_right hrle hN_pos.le
      have h2 := mul_le_mul_of_nonneg_left hl1' (mul_pos hN_pos hr_pos).le
      have h3 : (n.choose 2 : ℝ) * (1 - p') * (p' * θ) = p' * v3FE n k p := by rw [T.F_eq]; ring
      have h4 : (n.choose 2 : ℝ) * (1 - p') * (2 * θ ^ 2) ≤ (n.choose 2 : ℝ) * (2 * θ ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_of_le_one_right hN_pos.le (by linarith only [T.p'_pos])
      linarith only [h1, h2, h3, h4, hNθ2]
    have hrp' : p' ≤ r := by
      change p' ≤ v3PT p' θ
      unfold v3PT
      rw [le_div_iff₀ hlam]
      unfold v3Lam
      have h1 : 1 ≤ Real.exp θ := Real.one_le_exp T.θ_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos T.p'_pos hr_pos).le
      linarith only [h2]
    have hFS : p' * v3FE n k p - F𝒮 * r ≤ 2 * (v3L n) ^ 16 * (v3TwoLayerMCap n p : ℝ)
        + 2 * (v3L n) ^ 10 := by
      have h1 := mul_le_mul_of_nonneg_left hrp' hF𝒮_pos.le
      have hF3' : |F𝒮 - v3FE n k p| ≤ 2 * (v3L n) ^ 16 * (v3TwoLayerMCap n p : ℝ)
          + 2 * (v3L n) ^ 10 := hF3
      have h2 : v3FE n k p - F𝒮 ≤ _ :=
        le_trans (by linarith only [neg_abs_le (F𝒮 - v3FE n k p)]) hF3'
      have h3 : 0 ≤ 2 * (v3L n) ^ 16 * (v3TwoLayerMCap n p : ℝ) + 2 * (v3L n) ^ 10 := by positivity
      have h4 := mul_le_mul_of_nonneg_left h2 T.p'_pos.le
      have h5 := mul_le_mul_of_nonneg_right (show p' ≤ 1 by linarith only [T.p'_le]) h3
      linarith only [h1, h4, h5]
    have hsmall : 2 * (v3L n) ^ 16 * (v3TwoLayerMCap n p : ℝ) + 2 * (v3L n) ^ 10
        + 100 * (v3L n) ^ 4 ≤ d := by
      refine le_trans ?_ hd_lo
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ S.m_hi
      set M := (v3TwoLayerMCap n p : ℝ)
      have hM1 : 1 ≤ M := (one_le_pow₀ hL1).trans S.m_lo
      have h1 : (v3L n) ^ 10 * 1 ≤ (v3L n) ^ 16 * M :=
        mul_le_mul (pow_le_pow_right₀ hL1 (by norm_num)) hM1 zero_le_one (by positivity)
      have h2 : (v3L n) ^ 4 * 1 ≤ (v3L n) ^ 16 * M :=
        mul_le_mul (pow_le_pow_right₀ hL1 (by norm_num)) hM1 zero_le_one (by positivity)
      calc (2 * (v3L n) ^ 16 * M + 2 * (v3L n) ^ 10 + 100 * (v3L n) ^ 4) * (2 * v3L n)
          ≤ (104 * ((v3L n) ^ 16 * M)) * (2 * v3L n) :=
            mul_le_mul_of_nonneg_right (by linarith only [h1, h2]) (by positivity)
        _ = 208 * (v3L n) ^ 17 * M := by ring
        _ ≤ (v3L n) ^ 100 * M := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hM1])
            calc 208 * (v3L n) ^ 17 ≤ v3L n * (v3L n) ^ 17 :=
                  mul_le_mul_of_nonneg_right (le_trans (by norm_num) S.L_big) (by positivity)
              _ = (v3L n) ^ 18 := by ring
              _ ≤ _ := pow_le_pow_right₀ hL1 (by norm_num)
    have hcap : v3Cap n p p' = p' * (n.choose 2 : ℝ) + 4 * d := by unfold v3Cap; ring
    rw [hcap]
    linarith only [hrN, hFS, hsmall]
  · have h1 : d ^ 2 = Real.log (v3L n) ^ 2 * (p * (n.choose 2 : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt hpN.le]
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 2 * F𝒮 * r ≤ 2 * ((n : ℝ) * (v3L n) ^ 2) * (3 * p) :=
      mul_le_mul (by linarith only [hF2, mul_le_mul_of_nonneg_left hsL hn.le]) hr3 hr0.le
        (by positivity)
    have h3 : (1 : ℝ) ≤ Real.log (v3L n) ^ 2 := one_le_pow₀ (by linarith only [hlog100])
    have h4 : p * ((n : ℝ) ^ 2 / 4) ≤ Real.log (v3L n) ^ 2 * (p * (n.choose 2 : ℝ)) :=
      (mul_le_mul_of_nonneg_left T.N_lo R.hp0.le).trans (le_mul_of_one_le_left hpN.le h3)
    calc (n : ℝ) * (2 * F𝒮 * r) ≤ (n : ℝ) * (2 * ((n : ℝ) * (v3L n) ^ 2) * (3 * p)) :=
          mul_le_mul_of_nonneg_left h2 hn.le
      _ = p * ((n : ℝ) ^ 2 / 4) * (24 * (v3L n) ^ 2) := by ring
      _ ≤ Real.log (v3L n) ^ 2 * (p * (n.choose 2 : ℝ)) * (48 * (v3L n) ^ 2) := by
          refine mul_le_mul h4 ?_ (by positivity) (by have := R.hp0; positivity)
          linarith only [sq_nonneg (v3L n)]

/-- `ℜ_k / ℜ⁺ = min(1, e^{-J₀ - h} ℜ_k)`. -/
noncomputable def v3U (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  v3Rk n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G / v3RP n k p G

theorem v3U_nonneg (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : 0 ≤ v3U n k p G :=
  div_nonneg (v3Rk_pos _ _ _ _ _ _).le (v3RP_pos _ _ _ _).le

theorem v3U_le_one (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : v3U n k p G ≤ 1 :=
  (div_le_one (v3RP_pos _ _ _ _)).mpr (v3Rk_le_RP _ _ _ _)

theorem v3U_eq_sum (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) :
    v3U n k p G = ∑ 𝒮 ∈ v3M n p, v3W n k p 𝒮 * (v3Ind (matchingEdges 𝒮) G / v3RP n k p G) := by
  unfold v3U
  rw [v3Rk_eq_sum_ind, Finset.sum_div]
  exact Finset.sum_congr rfl fun 𝒮 _ => by ring

/-- The union bound over matchings is negligible against the edge-count tail. -/
theorem v3_count_small {n k : ℕ} {p : ℝ} (R : V3Reg n k p) :
    ((v3M n p).card : ℝ) * Real.exp (3 * v3L n * (v3TwoLayerMCap n p : ℝ))
      * Real.exp (-((n : ℝ) / (48 * (v3L n) ^ 2))) ≤ 1 / (2 * v3L n) := by
  have S := R.base.sizes
  have hL_pos := S.L_pos
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  have hn := S.n_pos
  set a := v3ACut n p
  set m := v3TwoLayerMCap n p
  have hn1 : 1 ≤ n := by exact_mod_cast hn
  have hlab : ((twoLayerLabels n a).card : ℝ) + 1 ≤ Real.exp (2 + (a : ℝ) * v3L n) := by
    have h1 : (twoLayerLabels n a).card ≤ n ^ a + n ^ a := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact Nat.choose_le_pow _ _
      · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hn1 (Nat.sub_le _ _))
    have h2 : ((twoLayerLabels n a).card : ℝ) ≤ 2 * (n : ℝ) ^ a := by
      have : ((twoLayerLabels n a).card : ℝ) ≤ ((n ^ a + n ^ a : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this; linarith only [this]
    have h3 : (n : ℝ) ^ a = Real.exp ((a : ℝ) * v3L n) := by
      rw [Real.exp_natCast_mul, ← S.n_eq]
    have h4 : 1 ≤ (n : ℝ) ^ a := one_le_pow₀ (by exact_mod_cast hn1)
    have h5 : (3 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
    rw [Real.exp_add, ← h3]
    have h6 := mul_le_mul_of_nonneg_right h5 (by linarith only [h4] : 0 ≤ (n : ℝ) ^ a)
    linarith only [h2, h4, h6]
  have hM : ((v3M n p).card : ℝ) ≤ Real.exp ((m : ℝ) * (2 + (a : ℝ) * v3L n)) := by
    have h1 : ((v3M n p).card : ℝ) ≤ (((twoLayerLabels n a).card + 1) ^ m : ℕ) := by
      exact_mod_cast card_matchingsIn_le (m := m) (twoLayerLabels n a)
    refine h1.trans ?_
    rw [Real.exp_natCast_mul]
    push_cast
    exact pow_le_pow_left₀ (by positivity) hlab m
  calc _ ≤ Real.exp ((m : ℝ) * (2 + (a : ℝ) * v3L n)) * Real.exp (3 * v3L n * (m : ℝ))
        * Real.exp (-((n : ℝ) / (48 * (v3L n) ^ 2))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = Real.exp (-((n : ℝ) / (48 * (v3L n) ^ 2)
          - (m : ℝ) * (2 + (a : ℝ) * v3L n + 3 * v3L n))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(2 * v3L n)) := by
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        have h1 : 2 + (a : ℝ) * v3L n + 3 * v3L n ≤ 3 * (v3L n) ^ 3 := by
          have h2 := mul_le_mul_of_nonneg_right S.a_leL2 hL_pos.le
          have h3 : (v3L n) ^ 3 = v3L n * v3L n * v3L n := by ring
          have h4 : 100 * v3L n ≤ v3L n * v3L n := mul_le_mul_of_nonneg_right hL100 hL_pos.le
          have h5 := mul_le_mul_of_nonneg_right h4 hL_pos.le
          nlinarith only [h2, h3, h4, h5, hL100]
        have h6 : (m : ℝ) * (2 + (a : ℝ) * v3L n + 3 * v3L n) ≤ (n : ℝ) / (96 * (v3L n) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          refine le_trans ?_ S.m_hi
          calc _ ≤ (m : ℝ) * (3 * (v3L n) ^ 3) * (96 * (v3L n) ^ 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
                  (by positivity)
            _ = 288 * (v3L n) ^ 5 * (m : ℝ) := by ring
            _ ≤ (v3L n) ^ 100 * (m : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
                calc 288 * (v3L n) ^ 5 ≤ v3L n * (v3L n) ^ 5 :=
                      mul_le_mul_of_nonneg_right (le_trans (by norm_num) S.L_big) (by positivity)
                  _ = (v3L n) ^ 6 := by ring
                  _ ≤ _ := pow_le_pow_right₀ hL1 (by norm_num)
        have h7 : 2 * v3L n ≤ (n : ℝ) / (96 * (v3L n) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          refine le_trans ?_ S.n_ge
          calc 2 * v3L n * (96 * (v3L n) ^ 2) = 192 * (v3L n) ^ 3 := by ring
            _ ≤ v3L n * (v3L n) ^ 3 :=
              mul_le_mul_of_nonneg_right (le_trans (by norm_num) S.L_big) (by positivity)
            _ = (v3L n) ^ 4 := by ring
            _ ≤ _ := pow_le_pow_right₀ hL1 (by norm_num)
        have h8 : (n : ℝ) / (48 * (v3L n) ^ 2) = 2 * ((n : ℝ) / (96 * (v3L n) ^ 2)) := by
          field_simp; norm_num
        linarith only [h6, h7, h8]
    _ ≤ 1 / (2 * v3L n) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by positivity)
          (by linarith only [Real.add_one_le_exp (2 * v3L n)])

/-- Upper tail of the edge count at the tilted density. -/
theorem v3_big_le {n k : ℕ} {p r : ℝ} (R : V3Reg n k p) (hr0 : 0 < r) (hr1 : r < 1)
    (hq : |v3q r - v3q p| ≤ (v3L n) ^ 3 / (n : ℝ)) :
    gnpExp n r (fun G => if r * (n.choose 2 : ℝ)
        + 2 * (Real.log (v3L n) * Real.sqrt (p * (n.choose 2 : ℝ))) ≤ (G.edgeFinset.card : ℝ)
      then (1 : ℝ) else 0) ≤ 1 / Real.log (v3L n) := by
  have S := R.base.sizes
  obtain ⟨hlogL, hlog100⟩ := v3_logL_small R.base
  obtain ⟨hr3, hpL⟩ := v3_p1_le R hr0 hr1 hq
  have hn := S.n_pos
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) := by
      have h1 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
      have h2 : v3L n ≤ (v3L n) ^ 200 := le_self_pow₀ (by linarith only [h1]) (by norm_num)
      linarith only [h1, h2, S.n_ge]
    exact_mod_cast this
  have hN : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn2
  have hpN : 0 < p * (n.choose 2 : ℝ) := mul_pos R.hp0 hN
  set d := Real.log (v3L n) * Real.sqrt (p * (n.choose 2 : ℝ)) with hd
  have hd_pos : 0 < d := mul_pos S.logL_pos (Real.sqrt_pos.mpr hpN)
  rw [← gnpProb_eq_exp_indicator r (fun G : SimpleGraph (Fin n) =>
    r * (n.choose 2 : ℝ) + 2 * d ≤ (G.edgeFinset.card : ℝ))]
  refine (gnpProb_mono hr0.le hr1.le (E₂ := fun G =>
    2 * d ≤ |(G.edgeFinset.card : ℝ) - r * (n.choose 2 : ℝ)|) (fun G h =>
      le_trans (by linarith only [h]) (le_abs_self _))).trans ?_
  refine (gnpProb_edgeCard_dev_chebyshev hr0.le hr1.le (by linarith only [hd_pos])).trans ?_
  rw [div_le_div_iff₀ (by positivity) S.logL_pos, one_mul, mul_pow, hd, mul_pow, Real.sq_sqrt hpN.le]
  have h1 : r * (1 - r) * (n.choose 2 : ℝ) ≤ 3 * (p * (n.choose 2 : ℝ)) := by
    have h2 : r * (1 - r) ≤ 3 * p := by nlinarith only [hr3, hr0]
    have := mul_le_mul_of_nonneg_right h2 hN.le
    linarith only [this]
  have h2 := mul_le_mul_of_nonneg_right h1 S.logL_pos.le
  have h3 := mul_le_mul_of_nonneg_left hlog100 (mul_pos hpN S.logL_pos).le
  have h4 : 0 < p * (n.choose 2 : ℝ) * Real.log (v3L n) := mul_pos hpN S.logL_pos
  linarith only [h2, h3, h4]

/-- The planting envelope is negligible at the tilted density. -/
theorem v3_env_le {n k : ℕ} {p r : ℝ} (R : V3Reg n k p) (hr0 : 0 < r) (hr1 : r < 1)
    (hq : |v3q r - v3q p| ≤ (v3L n) ^ 3 / (n : ℝ)) :
    gnpExp n r (plantingEnv n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p)
      (upperEnvelopeHist n k p)) ≤ 1 / v3L n := by
  have S := R.base.sizes
  have hL_pos := S.L_pos
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  have hn := S.n_pos
  have hreg := (exists_twoLayerHist_all R.hL36 R.hp0 R.hp1 R.hH_lo24 R.hH_hi R.hL_n R.hk1
    R.hk_band).2.2.2.1
  have hq' : |v3q r - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ) :=
    hq.trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) hn.le)
  refine (v3_twoLayer_planting_bound R.hL36 R.hp0 R.hp1 hr0 hr1 R.hH_lo24 R.hH_hi R.hL_n R.hk1
    R.hk_band hq' (by positivity) (pow_le_pow_right₀ hL1 (by norm_num)) hreg).trans ?_
  rw [div_le_div_iff₀ hn hL_pos, one_mul]
  refine le_trans ?_ S.T_hi
  have hexp12 : 32 * Real.exp 12 ≤ v3L n := by
    have h2 : Real.exp 12 = (Real.exp 1) ^ 12 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h2]
    calc 32 * (Real.exp 1) ^ 12 ≤ 32 * 3 ^ 12 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 12)
          (by norm_num)
      _ ≤ 10 ^ 110 := by norm_num
      _ ≤ v3L n := S.L_big
  calc 32 * Real.exp 12 * (v3L n) ^ 20 * v3TwoLayerT n p * v3L n
      = (32 * Real.exp 12) * ((v3L n) ^ 21 * v3TwoLayerT n p) := by ring
    _ ≤ v3L n * ((v3L n) ^ 21 * v3TwoLayerT n p) :=
        mul_le_mul_of_nonneg_right hexp12 (mul_nonneg (by positivity) S.T_nonneg)
    _ = (v3L n) ^ 22 * v3TwoLayerT n p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) S.T_nonneg

/-- Pointwise effect of forcing one residual partition. -/
theorem v3_forced_pointwise {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p) (hf : V3Frozen n p p')
    {𝒮 : Finset (Finset (Fin n))} (h𝒮 : 𝒮 ∈ v3M n p)
    {f : Fin (k - 𝒮.card) → Finset (Fin n)} (hfm : f ∈ v3HC n k p 𝒮) (G : SimpleGraph (Fin n)) :
    let r := v3PT p' (v3Theta n k p p')
    let d := Real.log (v3L n) * Real.sqrt (p * (n.choose 2 : ℝ))
    v3Ind (matchingEdges 𝒮) G / v3RP n k p G * (1 - v3Cost n k p G (coloringEdges f)
        - (if r * (n.choose 2 : ℝ) + 2 * d ≤ (G.edgeFinset.card : ℝ) then (1 : ℝ) else 0))
      - Real.exp (-v3SInt (v3ACut n p - 2) (v3q p) n k)
        * (if ((G.edgeFinset ∩ coloringEdges f).card : ℝ)
            ≤ ((coloringEdges f).card : ℝ) * r - d then (1 : ℝ) else 0)
      ≤ v3Typ n p p' (v3Del G (coloringEdges f))
        * (v3Ind (matchingEdges 𝒮) (v3Del G (coloringEdges f))
          / v3RP n k p (v3Del G (coloringEdges f))) := by
  intro r d
  obtain ⟨hE, hEcard, hEdisj⟩ := v3HC_facts R h𝒮 hfm
  obtain ⟨hcap, -, hd⟩ := v3_typical_after_forcing R hf h𝒮
  set E := coloringEdges f
  rw [v3Ind_del hEdisj]
  set I := v3Ind (matchingEdges 𝒮) G
  have hI0 : 0 ≤ I := v3Ind_nonneg _ _
  have hI1 : I ≤ 1 := v3Ind_le_one _ _
  set RP := v3RP n k p G with hRP
  set RP' := v3RP n k p (v3Del G E)
  have hRPpos : 0 < RP := v3RP_pos _ _ _ _
  have hRP'pos : 0 < RP' := v3RP_pos _ _ _ _
  have hRPle : RP ≤ RP' := v3RP_anti k p (v3Del_le G E)
  have hcost := v3RP_del_le n k p G E
  set c := v3Cost n k p G E
  -- `1 / RP' ≥ (1 - c) / RP`
  have h1 : (1 - c) / RP ≤ 1 / RP' := by
    rw [div_le_div_iff₀ hRPpos hRP'pos, one_mul]
    have h2 : 1 - c ≤ Real.exp (-c) := by linarith only [Real.add_one_le_exp (-c)]
    calc (1 - c) * RP' ≤ Real.exp (-c) * RP' := mul_le_mul_of_nonneg_right h2 hRP'pos.le
      _ ≤ Real.exp (-c) * (Real.exp c * RP) := mul_le_mul_of_nonneg_left hcost (Real.exp_pos _).le
      _ = RP := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have h1' : I / RP * (1 - c) ≤ I / RP' := by
    have := mul_le_mul_of_nonneg_left h1 hI0
    calc I / RP * (1 - c) = I * ((1 - c) / RP) := by ring
      _ ≤ I * (1 / RP') := this
      _ = I / RP' := by ring
  have hIR0 : 0 ≤ I / RP := div_nonneg hI0 hRPpos.le
  have hIRw : I / RP ≤ Real.exp (-v3SInt (v3ACut n p - 2) (v3q p) n k) := by
    rw [div_le_iff₀ hRPpos]
    have h2 : Real.exp (v3SInt (v3ACut n p - 2) (v3q p) n k) ≤ RP :=
      (exp_v3SInt_le_v3Rk _ _ _ _ _ _).trans (v3Rk_le_RP _ _ _ _)
    calc I ≤ 1 := hI1
      _ = Real.exp (-v3SInt (v3ACut n p - 2) (v3q p) n k)
            * Real.exp (v3SInt (v3ACut n p - 2) (v3q p) n k) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hwpos := (Real.exp_pos (-v3SInt (v3ACut n p - 2) (v3q p) n k)).le
  by_cases hbig : r * (n.choose 2 : ℝ) + 2 * d ≤ (G.edgeFinset.card : ℝ)
  · rw [ite_eq_left hbig]
    have h2 : 0 ≤ v3Typ n p p' (v3Del G E) * (I / RP') :=
      mul_nonneg (v3Typ_nonneg _ _ _ _) (div_nonneg hI0 hRP'pos.le)
    have h3 : 0 ≤ (if ((G.edgeFinset ∩ E).card : ℝ) ≤ (E.card : ℝ) * r - d then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have hc0 : 0 ≤ c := Finset.sum_nonneg fun W _ => v3_logRho_nonneg n k p W.card
    have h4 := mul_nonneg hIR0 hc0
    have h5 := mul_nonneg hwpos h3
    linarith only [h2, h4, h5]
  · rw [ite_eq_right hbig]
    by_cases hlow : ((G.edgeFinset ∩ E).card : ℝ) ≤ (E.card : ℝ) * r - d
    · rw [ite_eq_left hlow]
      have h2 : 0 ≤ v3Typ n p p' (v3Del G E) * (I / RP') :=
        mul_nonneg (v3Typ_nonneg _ _ _ _) (div_nonneg hI0 hRP'pos.le)
      have hc0 : 0 ≤ c := Finset.sum_nonneg fun W _ => v3_logRho_nonneg n k p W.card
      have h4 := mul_nonneg hIR0 hc0
      linarith only [h2, h4, hIRw]
    · rw [ite_eq_right hlow]
      have htyp : v3Typ n p p' (v3Del G E) = 1 := by
        unfold v3Typ
        refine ite_eq_left ?_
        rw [v3Del_edgeFinset]
        have h2 : (G.edgeFinset \ E).card + (G.edgeFinset ∩ E).card = G.edgeFinset.card :=
          Finset.card_sdiff_add_card_inter _ _
        have h3 : ((G.edgeFinset \ E).card : ℝ) + ((G.edgeFinset ∩ E).card : ℝ)
            = (G.edgeFinset.card : ℝ) := by exact_mod_cast h2
        rw [hEcard] at hlow
        have h4 := not_le.mp hbig
        have h5 := not_le.mp hlow
        linarith only [h3, h4, h5, hcap]
      rw [htyp, one_mul]
      linarith only [h1']

/-- Normalization `Λ = λ₁^N e^{-(q₁ - q) F}`. -/
noncomputable def v3Lambda (n k : ℕ) (p p' : ℝ) : ℝ :=
  v3Lam p' (v3Theta n k p p') ^ (n.choose 2)
    * Real.exp (-(v3q (v3PT p' (v3Theta n k p p')) - v3q p) * v3FE n k p)

/-- Per-partition weight after forcing at a density `r` near `p`. -/
theorem v3_forced_weight {n k : ℕ} {p r : ℝ} (R : V3Reg n k p) (hr1 : r < 1)
    (hq : |v3q r - v3q p| ≤ (v3L n) ^ 3 / (n : ℝ)) {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ v3M n p) :
    ∃ c : ℝ, 1 - 1 / (50 * v3L n) ≤ c ∧ c ≤ 1 + 1 / (50 * v3L n) ∧
      ((v3HC n k p 𝒮).card : ℝ) * (v3GW n k p 𝒮 * (1 - r) ^ (v3HF n k p 𝒮))
        = v3W n k p 𝒮 * (Real.exp (-(v3q r - v3q p) * v3FE n k p) * c) := by
  have S := R.base.sizes
  have hL1 : (1 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hx := v3HF_shift R hq h𝒮
  set x := (v3q r - v3q p) * ((v3HF n k p 𝒮 : ℝ) - v3FE n k p)
  refine ⟨Real.exp (-x), ?_, ?_, ?_⟩
  · have := (abs_le.mp hx).2
    have h2 : 1 / (50 * v3L n) = 2 * (1 / (100 * v3L n)) := by field_simp; norm_num
    have h3 : 0 < 1 / (100 * v3L n) := by have := S.L_pos; positivity
    linarith only [Real.add_one_le_exp (-x), this, h2, h3]
  · have hxs : |-x| ≤ 1 / 2 := by
      rw [abs_neg]
      refine hx.trans ?_
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hL1])
    have h1 := (abs_le.mp (abs_exp_sub_one_le_two hxs)).2
    rw [abs_neg] at h1
    have h2 : 1 / (50 * v3L n) = 2 * (1 / (100 * v3L n)) := by field_simp; norm_num
    linarith only [h1, hx, h2]
  · have hr : 0 < 1 - r := by linarith only [hr1]
    have e1 : (1 - r) ^ (v3HF n k p 𝒮) = Real.exp ((v3HF n k p 𝒮 : ℝ) * -v3q r) := by
      rw [Real.exp_natCast_mul]; congr 1
      unfold v3q; rw [neg_neg, Real.exp_log hr]
    rw [← mul_assoc, v3GW_sum R h𝒮, e1, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring

/-- **First moment (eq:v3-w2-moments, first part).** -/
theorem v3_first_moment {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p) (hf : V3Frozen n p p') :
    v3Lambda n k p p' * (gnpExp n p (fun G => v3U n k p G ^ 1) - 9 / Real.log (v3L n))
      ≤ gnpExp n p' (v3Y n k p p') := by
  have S := R.base.sizes
  have T := v3_tilt_facts R hf
  have hL_pos := S.L_pos
  have hL1 : (1 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hp1 : p' < 1 := by linarith only [T.p'_le]
  have hdens := v3_tilted_density R hf (i := 1) zero_le_one (by norm_num)
  rw [one_mul] at hdens
  obtain ⟨hlam, hr0, hr1, hq1, hq1c⟩ := hdens
  set θ := v3Theta n k p p' with hθ
  set r := v3PT p' θ with hr
  set d := Real.log (v3L n) * Real.sqrt (p * (n.choose 2 : ℝ)) with hd
  set A := Real.exp (-(v3q r - v3q p) * v3FE n k p) with hA
  have hA0 : 0 < A := Real.exp_pos _
  set w0 := Real.exp (-v3SInt (v3ACut n p - 2) (v3q p) n k) with hw0
  have hw00 : 0 < w0 := Real.exp_pos _
  set Big : SimpleGraph (Fin n) → ℝ := fun G =>
    if r * (n.choose 2 : ℝ) + 2 * d ≤ (G.edgeFinset.card : ℝ) then (1 : ℝ) else 0 with hBig
  set env := plantingEnv n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) (upperEnvelopeHist n k p)
  set δ := Real.exp (-((n : ℝ) / (48 * (v3L n) ^ 2))) with hδ
  have hempty : (∅ : Finset (Finset (Fin n))) ∈ v3M n p := empty_mem_matchingsIn _ _
  have henv0 : ∀ G, 0 ≤ env G := fun G => plantingEnv_nonneg _ _ _ _ _
    (fun i => (Nat.cast_nonneg _).trans ((v3Hist_spec R hempty).env i)) G
  have hBig0 : ∀ G, 0 ≤ Big G := fun G => by rw [hBig]; dsimp only; split_ifs <;> norm_num
  -- step (a): tilt
  have ht := (gnpExp_exp_mul_edgeCard n T.p'_pos hp1 θ
    (fun G => v3Typ n p p' G * (v3Xsum n k p G / v3RP n k p G))).2.2.2.2
  have hY : gnpExp n p' (v3Y n k p p')
      = v3Lam p' θ ^ (n.choose 2)
        * gnpExp n r (fun G => v3Typ n p p' G * (v3Xsum n k p G / v3RP n k p G)) := by
    refine Eq.trans ?_ ht
    congr 1; funext G; unfold v3Y; ring
  -- step (b): expand
  have hexpand : gnpExp n r (fun G => v3Typ n p p' G * (v3Xsum n k p G / v3RP n k p G))
      = ∑ 𝒮 ∈ v3M n p, ∑ f ∈ v3HC n k p 𝒮, v3GW n k p 𝒮 * ((1 - r) ^ (v3HF n k p 𝒮)
          * gnpExp n r (fun G => v3Typ n p p' (v3Del G (coloringEdges f))
            * (v3Ind (matchingEdges 𝒮) (v3Del G (coloringEdges f))
              / v3RP n k p (v3Del G (coloringEdges f))))) := by
    have h1 : (fun G : SimpleGraph (Fin n) => v3Typ n p p' G * (v3Xsum n k p G / v3RP n k p G))
        = fun G => ∑ 𝒮 ∈ v3M n p, ∑ f ∈ v3HC n k p 𝒮, v3GW n k p 𝒮
          * (v3Ind (coloringEdges f) G
            * (v3Typ n p p' G * (v3Ind (matchingEdges 𝒮) G / v3RP n k p G))) := by
      funext G
      unfold v3Xsum
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun 𝒮 _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [h1, gnpExp_finset_sum]
    refine Finset.sum_congr rfl fun 𝒮 h𝒮 => ?_
    rw [gnpExp_finset_sum]
    refine Finset.sum_congr rfl fun f hfm => ?_
    obtain ⟨hE, hEcard, -⟩ := v3HC_facts R h𝒮 hfm
    rw [gnpExp_mul_const, gnpExp_force hr0.le hr1.le hE (fun G => v3Typ n p p' G
      * (v3Ind (matchingEdges 𝒮) G / v3RP n k p G)), hEcard]
  -- step (c)-(e): lower bound for each matching
  have hterm : ∀ 𝒮 ∈ v3M n p,
      gnpExp n r (fun G => A * (v3W n k p 𝒮 * (v3Ind (matchingEdges 𝒮) G / v3RP n k p G)
          * (1 - 1 / (50 * v3L n)) - 2 * (v3W n k p 𝒮
            * (v3Ind (matchingEdges 𝒮) G / v3RP n k p G)) * (Big G + env G)))
        - 2 * A * (Real.exp (3 * v3L n * (v3TwoLayerMCap n p : ℝ)) * δ)
      ≤ ∑ f ∈ v3HC n k p 𝒮, v3GW n k p 𝒮 * ((1 - r) ^ (v3HF n k p 𝒮)
          * gnpExp n r (fun G => v3Typ n p p' (v3Del G (coloringEdges f))
            * (v3Ind (matchingEdges 𝒮) (v3Del G (coloringEdges f))
              / v3RP n k p (v3Del G (coloringEdges f))))) := by
    intro 𝒮 h𝒮
    obtain ⟨c, hc1, hc2, hc3⟩ := v3_forced_weight R hr1 hq1c h𝒮
    set b := v3GW n k p 𝒮 * (1 - r) ^ (v3HF n k p 𝒮) with hb
    have hb0 : 0 ≤ b := mul_nonneg (v3GW_nonneg _ _ _ _) (pow_nonneg (by linarith only [hr1]) _)
    set I : SimpleGraph (Fin n) → ℝ := fun G => v3Ind (matchingEdges 𝒮) G / v3RP n k p G with hI
    have hI0 : ∀ G, 0 ≤ I G := fun G => div_nonneg (v3Ind_nonneg _ _) (v3RP_pos _ _ _ _).le
    have hinvL : 1 / (50 * v3L n) ≤ 1 / 50 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hL1])
    have hcc : c ≤ 2 := by linarith only [hc2, hinvL]
    have hc0 : 0 ≤ c := by linarith only [hc1, hinvL]
    have hWpos := (matchingWeight_pos n k (v3ACut n p) (v3q p) 𝒮).le
    have hlowf : ∀ f ∈ v3HC n k p 𝒮, gnpExp n r (fun G =>
        if ((G.edgeFinset ∩ coloringEdges f).card : ℝ) ≤ ((coloringEdges f).card : ℝ) * r - d
          then (1 : ℝ) else 0) ≤ δ := by
      intro f hfm
      obtain ⟨hE, hEcard, -⟩ := v3HC_facts R h𝒮 hfm
      obtain ⟨-, hdev, hdpos⟩ := v3_typical_after_forcing R hf h𝒮
      have hFpos : 0 < (coloringEdges f).card := by
        rw [hEcard]
        have h1 := (v3HF_bounds R h𝒮 h𝒮).1.1
        have h2 : 0 < v3S0 n p := lt_of_lt_of_le (by
          have : 0 < v3H p := lt_of_lt_of_le (by norm_num) S.H_big
          positivity) S.s0_lo
        have h3 : (0 : ℝ) < (v3HF n k p 𝒮 : ℝ) := lt_of_lt_of_le (by
          have := S.n_pos; positivity) h1
        exact_mod_cast h3
      refine (gnpProb_inter_lower_tail hr0 hr1.le hdpos.le hE hFpos).trans ?_
      rw [hδ, Real.exp_le_exp, hEcard, neg_div]
      exact neg_le_neg hdev
    -- sum the pointwise bounds
    have hpt : ∀ f ∈ v3HC n k p 𝒮,
        gnpExp n r (fun G => I G * (1 - v3Cost n k p G (coloringEdges f) - Big G)) - w0 * δ
        ≤ gnpExp n r (fun G => v3Typ n p p' (v3Del G (coloringEdges f))
            * (v3Ind (matchingEdges 𝒮) (v3Del G (coloringEdges f))
              / v3RP n k p (v3Del G (coloringEdges f)))) := by
      intro f hfm
      have h1 := gnpExp_mono hr0.le hr1.le (fun G => v3_forced_pointwise R hf h𝒮 hfm G)
      refine le_trans ?_ h1
      have h2 := mul_le_mul_of_nonneg_left (hlowf f hfm) hw00.le
      have h3 : gnpExp n r (fun G => I G * (1 - v3Cost n k p G (coloringEdges f) - Big G))
          = gnpExp n r (fun G => I G * (1 - v3Cost n k p G (coloringEdges f) - Big G)
            - w0 * (if ((G.edgeFinset ∩ coloringEdges f).card : ℝ)
              ≤ ((coloringEdges f).card : ℝ) * r - d then (1 : ℝ) else 0))
          + w0 * gnpExp n r (fun G => if ((G.edgeFinset ∩ coloringEdges f).card : ℝ)
              ≤ ((coloringEdges f).card : ℝ) * r - d then (1 : ℝ) else 0) := by
        rw [← gnpExp_mul_const, ← gnpExp_add]
        congr 1; funext G; ring
      rw [h3]
      exact le_of_eq_of_le (by ring) (add_le_of_nonpos_right (sub_nonpos.mpr h2))
    have hsum : ∑ f ∈ v3HC n k p 𝒮, b * (gnpExp n r (fun G => I G
          * (1 - v3Cost n k p G (coloringEdges f) - Big G)) - w0 * δ)
        ≤ ∑ f ∈ v3HC n k p 𝒮, v3GW n k p 𝒮 * ((1 - r) ^ (v3HF n k p 𝒮)
          * gnpExp n r (fun G => v3Typ n p p' (v3Del G (coloringEdges f))
            * (v3Ind (matchingEdges 𝒮) (v3Del G (coloringEdges f))
              / v3RP n k p (v3Del G (coloringEdges f))))) := by
      refine Finset.sum_le_sum fun f hfm => ?_
      rw [← mul_assoc, ← hb]
      exact mul_le_mul_of_nonneg_left (hpt f hfm) hb0
    refine le_trans ?_ hsum
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← gnpExp_finset_sum]
    set M := ((v3HC n k p 𝒮).card : ℝ) with hM
    have hbM : b * M = v3W n k p 𝒮 * (A * c) := by rw [mul_comm]; exact hc3
    -- main part
    have hmain : gnpExp n r (fun G => A * (v3W n k p 𝒮 * I G * (1 - 1 / (50 * v3L n))
          - 2 * (v3W n k p 𝒮 * I G) * (Big G + env G)))
        ≤ b * gnpExp n r (fun G => ∑ f ∈ v3HC n k p 𝒮, I G
          * (1 - v3Cost n k p G (coloringEdges f) - Big G)) := by
      rw [← gnpExp_mul_const]
      refine gnpExp_mono hr0.le hr1.le fun G => ?_
      have h1 : ∑ f ∈ v3HC n k p 𝒮, I G * (1 - v3Cost n k p G (coloringEdges f) - Big G)
          = I G * (M * (1 - Big G) - ∑ f ∈ v3HC n k p 𝒮, v3Cost n k p G (coloringEdges f)) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul]
        ring
      rw [h1]
      have h2 := v3_avg_cost R h𝒮 G
      have h3 : I G * (M * (1 - Big G - env G))
          ≤ I G * (M * (1 - Big G) - ∑ f ∈ v3HC n k p 𝒮, v3Cost n k p G (coloringEdges f)) :=
        mul_le_mul_of_nonneg_left (by linarith only [h2]) (hI0 G)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hb0)
      have h4 : b * (I G * (M * (1 - Big G - env G)))
          = A * ((v3W n k p 𝒮 * I G) * c * (1 - Big G - env G)) := by
        calc _ = (b * M) * (I G * (1 - Big G - env G)) := by ring
          _ = _ := by rw [hbM]; ring
      rw [h4]
      refine mul_le_mul_of_nonneg_left ?_ hA0.le
      have h5 : 0 ≤ v3W n k p 𝒮 * I G := mul_nonneg hWpos (hI0 G)
      have h6 := mul_le_mul_of_nonneg_left hc1 h5
      have h7 := mul_le_mul_of_nonneg_left hcc h5
      have h8 := mul_le_mul_of_nonneg_right h7 (add_nonneg (hBig0 G) (henv0 G))
      linarith only [h6, h8]
    -- low part
    have hlow : b * (M * (w0 * δ)) ≤ 2 * A * (Real.exp (3 * v3L n
        * (v3TwoLayerMCap n p : ℝ)) * δ) := by
      have h1 : v3W n k p 𝒮 * w0 ≤ Real.exp (3 * v3L n * (v3TwoLayerMCap n p : ℝ)) := by
        have h2 := mul_le_mul_of_nonneg_right (v3W_le R 𝒮 h𝒮) hw00.le
        refine h2.trans ?_
        rw [mul_assoc, hw0, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact_mod_cast (matching_card_facts h𝒮).1
      calc b * (M * (w0 * δ)) = A * c * (v3W n k p 𝒮 * w0) * δ := by
            calc _ = (b * M) * (w0 * δ) := by ring
              _ = _ := by rw [hbM]; ring
        _ ≤ A * 2 * Real.exp (3 * v3L n * (v3TwoLayerMCap n p : ℝ)) * δ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hcc hA0.le) h1
              (mul_nonneg hWpos hw00.le) (by positivity)
        _ = _ := by ring
    rw [mul_sub]
    linarith only [hmain, hlow]
  have hsumS := Finset.sum_le_sum hterm
  rw [← hexpand, Finset.sum_sub_distrib, ← gnpExp_finset_sum, Finset.sum_const, nsmul_eq_mul] at hsumS
  -- lower bound for the main expectation
  have hpoint : ∀ G : SimpleGraph (Fin n),
      A * (v3U n k p G + (-(1 / (50 * v3L n)) + -2 * (Big G + env G)))
      ≤ ∑ 𝒮 ∈ v3M n p, A * (v3W n k p 𝒮 * (v3Ind (matchingEdges 𝒮) G / v3RP n k p G)
          * (1 - 1 / (50 * v3L n)) - 2 * (v3W n k p 𝒮
            * (v3Ind (matchingEdges 𝒮) G / v3RP n k p G)) * (Big G + env G)) := by
    intro G
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, ← v3U_eq_sum]
    refine mul_le_mul_of_nonneg_left ?_ hA0.le
    have h1 := v3U_le_one n k p G
    have h2 := v3U_nonneg n k p G
    have h3 := mul_le_mul_of_nonneg_right h1 (add_nonneg (hBig0 G) (henv0 G))
    have h4 : 0 ≤ 1 / (50 * v3L n) := by positivity
    have h5 := mul_le_mul_of_nonneg_right h1 h4
    linarith only [h3, h5]
  have hE := gnpExp_mono hr0.le hr1.le hpoint
  rw [gnpExp_mul_const, gnpExp_add, gnpExp_add, gnpExp_const, gnpExp_mul_const, gnpExp_add] at hE
  have hBigE := v3_big_le R hr0 hr1 hq1c
  have henvE := v3_env_le R hr0 hr1 hq1c
  have hcoup := (abs_le.mp (v3_ratio_coupling (C := v3Floor n p) R hr0 hr1 R.hp0
    (by linarith only [R.hp1]) hq1c (by rw [sub_self, abs_zero]; have := S.n_pos; positivity)
    (Real.exp_pos _) 1 (Or.inl rfl))).1
  have hU1 : gnpExp n r (fun G => (v3Rk n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G
      / v3RkPlus n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) (v3Floor n p) G) ^ 1)
      = gnpExp n r (v3U n k p) := by
    congr 1; funext G; rw [pow_one]; rfl
  rw [hU1] at hcoup
  have hcnt := v3_count_small R
  have hlogL := S.logL_pos
  have hinv : 1 / v3L n ≤ 1 / Real.log (v3L n) :=
    one_div_le_one_div_of_le hlogL (by linarith only [S.logL_le_L, hlogL])
  have h50 : 1 / (50 * v3L n) ≤ 1 / v3L n :=
    one_div_le_one_div_of_le hL_pos (by linarith only [hL_pos])
  have h2L : 1 / (2 * v3L n) = 1 / v3L n / 2 := by rw [div_div, mul_comm]
  have hfin : A * (gnpExp n p (fun G => v3U n k p G ^ 1) - 9 / Real.log (v3L n))
      ≤ gnpExp n r (fun G => v3Typ n p p' G * (v3Xsum n k p G / v3RP n k p G)) := by
    have hcoup2 : gnpExp n p (fun G => v3U n k p G ^ 1) - 1 / v3L n ≤ gnpExp n r (v3U n k p) := by
      have h1 : gnpExp n p (fun G => v3U n k p G ^ 1)
          = gnpExp n p (fun G => (v3Rk n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G
            / v3RkPlus n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) (v3Floor n p) G) ^ 1) := rfl
      rw [h1]; linarith only [hcoup]
    have h9 : 9 / Real.log (v3L n) = 9 * (1 / Real.log (v3L n)) := by ring
    have h10 : 0 < 1 / v3L n := one_div_pos.mpr hL_pos
    have hmul : A * (gnpExp n p (fun G => v3U n k p G ^ 1) - 9 / Real.log (v3L n))
        ≤ A * (gnpExp n r (v3U n k p) + (-(1 / (50 * v3L n))
          + -2 * (gnpExp n r Big + gnpExp n r env)) - 2 * (1 / (2 * v3L n))) := by
      refine mul_le_mul_of_nonneg_left ?_ hA0.le
      rw [h9, h2L]
      linarith only [hcoup2, hBigE, henvE, hinv, h50, h10]
    have hcntA : ((v3M n p).card : ℝ) * (2 * A * (Real.exp (3 * v3L n
        * (v3TwoLayerMCap n p : ℝ)) * δ)) ≤ 2 * A * (1 / (2 * v3L n)) := by
      have := mul_le_mul_of_nonneg_left hcnt (by positivity : 0 ≤ 2 * A)
      linarith only [this]
    linarith only [hmul, hE, hsumS, hcntA]
  rw [hY]
  unfold v3Lambda
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hfin (pow_nonneg hlam.le _)

/-! ### Part 4: Second moment -/

/-- Indicator of nearly equal pairs. -/
noncomputable def v3Nu (n k : ℕ) (𝒮₁ : Finset (Finset (Fin n)))
    (f₁ : Fin (k - 𝒮₁.card) → Finset (Fin n)) (𝒮₂ : Finset (Finset (Fin n)))
    (f₂ : Fin (k - 𝒮₂.card) → Finset (Fin n)) : ℝ :=
  if isNearPair ((n : ℝ) / (k : ℝ)) (Real.exp (-100)) 𝒮₁ f₁ 𝒮₂ f₂ then 1 else 0

theorem v3Nu_mem {n k : ℕ} (𝒮₁ : Finset (Finset (Fin n)))
    (f₁ : Fin (k - 𝒮₁.card) → Finset (Fin n)) (𝒮₂ : Finset (Finset (Fin n)))
    (f₂ : Fin (k - 𝒮₂.card) → Finset (Fin n)) :
    0 ≤ v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂ ∧ 0 ≤ 1 - v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂ := by
  unfold v3Nu; split_ifs <;> norm_num

/-- Product of the four indicators of a pair of partitions. -/
noncomputable def v3I4 {n k : ℕ} (𝒮₁ : Finset (Finset (Fin n)))
    (f₁ : Fin (k - 𝒮₁.card) → Finset (Fin n)) (𝒮₂ : Finset (Finset (Fin n)))
    (f₂ : Fin (k - 𝒮₂.card) → Finset (Fin n)) (G : SimpleGraph (Fin n)) : ℝ :=
  (v3Ind (matchingEdges 𝒮₁) G * v3Ind (coloringEdges f₁) G)
    * (v3Ind (matchingEdges 𝒮₂) G * v3Ind (coloringEdges f₂) G)

theorem v3I4_nonneg {n k : ℕ} (𝒮₁ : Finset (Finset (Fin n)))
    (f₁ : Fin (k - 𝒮₁.card) → Finset (Fin n)) (𝒮₂ : Finset (Finset (Fin n)))
    (f₂ : Fin (k - 𝒮₂.card) → Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    0 ≤ v3I4 𝒮₁ f₁ 𝒮₂ f₂ G :=
  mul_nonneg (mul_nonneg (v3Ind_nonneg _ _) (v3Ind_nonneg _ _))
    (mul_nonneg (v3Ind_nonneg _ _) (v3Ind_nonneg _ _))

/-- Weighted sum over pairs of partitions with a pair weight `ω`. -/
noncomputable def v3Pair (n k : ℕ) (p : ℝ)
    (ω : ∀ 𝒮₁ : Finset (Finset (Fin n)), (Fin (k - 𝒮₁.card) → Finset (Fin n)) →
      ∀ 𝒮₂ : Finset (Finset (Fin n)), (Fin (k - 𝒮₂.card) → Finset (Fin n)) → ℝ) : ℝ :=
  ∑ 𝒮₁ ∈ v3M n p, ∑ f₁ ∈ v3HC n k p 𝒮₁, ∑ 𝒮₂ ∈ v3M n p, ∑ f₂ ∈ v3HC n k p 𝒮₂,
    v3GW n k p 𝒮₁ * v3GW n k p 𝒮₂ * ω 𝒮₁ f₁ 𝒮₂ f₂

/-- `X² = X_far + X_near`. -/
theorem v3Xsum_sq (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) :
    v3Xsum n k p G ^ 2
      = v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ => (1 - v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂) * v3I4 𝒮₁ f₁ 𝒮₂ f₂ G)
        + v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ => v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂ * v3I4 𝒮₁ f₁ 𝒮₂ f₂ G) := by
  unfold v3Pair
  simp_rw [← Finset.sum_add_distrib]
  rw [sq]
  conv_lhs => unfold v3Xsum
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun 𝒮₁ _ => Finset.sum_congr rfl fun f₁ _ =>
    Finset.sum_congr rfl fun 𝒮₂ _ => Finset.sum_congr rfl fun f₂ _ => ?_
  unfold v3I4
  ring

/-- Expectation of a pair sum. -/
theorem gnpExp_v3Pair (n k : ℕ) (p r : ℝ)
    (ω : ∀ 𝒮₁ : Finset (Finset (Fin n)), (Fin (k - 𝒮₁.card) → Finset (Fin n)) →
      ∀ 𝒮₂ : Finset (Finset (Fin n)), (Fin (k - 𝒮₂.card) → Finset (Fin n)) →
      SimpleGraph (Fin n) → ℝ) :
    gnpExp n r (fun G => v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ => ω 𝒮₁ f₁ 𝒮₂ f₂ G))
      = v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ => gnpExp n r (ω 𝒮₁ f₁ 𝒮₂ f₂)) := by
  unfold v3Pair
  rw [gnpExp_finset_sum]
  refine Finset.sum_congr rfl fun 𝒮₁ _ => ?_
  rw [gnpExp_finset_sum]
  refine Finset.sum_congr rfl fun f₁ _ => ?_
  rw [gnpExp_finset_sum]
  refine Finset.sum_congr rfl fun 𝒮₂ _ => ?_
  rw [gnpExp_finset_sum]
  refine Finset.sum_congr rfl fun f₂ _ => ?_
  rw [gnpExp_mul_const]

theorem v3Pair_mono {n k : ℕ} {p : ℝ}
    {ω ω' : ∀ 𝒮₁ : Finset (Finset (Fin n)), (Fin (k - 𝒮₁.card) → Finset (Fin n)) →
      ∀ 𝒮₂ : Finset (Finset (Fin n)), (Fin (k - 𝒮₂.card) → Finset (Fin n)) → ℝ}
    (h : ∀ 𝒮₁ ∈ v3M n p, ∀ f₁ ∈ v3HC n k p 𝒮₁, ∀ 𝒮₂ ∈ v3M n p, ∀ f₂ ∈ v3HC n k p 𝒮₂,
      ω 𝒮₁ f₁ 𝒮₂ f₂ ≤ ω' 𝒮₁ f₁ 𝒮₂ f₂) : v3Pair n k p ω ≤ v3Pair n k p ω' :=
  Finset.sum_le_sum fun 𝒮₁ h1 => Finset.sum_le_sum fun f₁ h2 => Finset.sum_le_sum fun 𝒮₂ h3 =>
    Finset.sum_le_sum fun f₂ h4 => mul_le_mul_of_nonneg_left (h 𝒮₁ h1 f₁ h2 𝒮₂ h3 f₂ h4)
      (mul_nonneg (v3GW_nonneg _ _ _ _) (v3GW_nonneg _ _ _ _))

/-- Forcing a far pair under density `r`. -/
theorem v3_far_force {n k : ℕ} {p r : ℝ} (R : V3Reg n k p) (hr0 : 0 < r) (hr1 : r < 1)
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n))} (h₁ : 𝒮₁ ∈ v3M n p) (h₂ : 𝒮₂ ∈ v3M n p)
    {f₁ : Fin (k - 𝒮₁.card) → Finset (Fin n)} (hf₁ : f₁ ∈ v3HC n k p 𝒮₁)
    {f₂ : Fin (k - 𝒮₂.card) → Finset (Fin n)} (hf₂ : f₂ ∈ v3HC n k p 𝒮₂) :
    gnpExp n r (fun G => v3I4 𝒮₁ f₁ 𝒮₂ f₂ G / v3RP n k p G ^ 2)
      ≤ (1 - r) ^ (v3HF n k p 𝒮₁) * (1 - r) ^ (v3HF n k p 𝒮₂)
        * Real.exp (v3q r * ((commonNonLabelPairs 𝒮₁ f₁ 𝒮₂ f₂).card : ℝ))
        * gnpExp n r (fun G => v3Ind (matchingEdges 𝒮₁) G * v3Ind (matchingEdges 𝒮₂) G
            / v3RP n k p G ^ 2) := by
  obtain ⟨hE1, hc1, hd1⟩ := v3HC_facts R h₁ hf₁
  obtain ⟨hE2, hc2, hd2⟩ := v3HC_facts R h₂ hf₂
  set E := (coloringEdges f₁ ∪ coloringEdges f₂) \ (matchingEdges 𝒮₁ ∪ matchingEdges 𝒮₂) with hE
  have hEsub : E ⊆ edgePairs n := Finset.sdiff_subset.trans (Finset.union_subset hE1 hE2)
  have hdis1 : Disjoint E (matchingEdges 𝒮₁) :=
    Finset.disjoint_of_subset_right Finset.subset_union_left Finset.sdiff_disjoint
  have hdis2 : Disjoint E (matchingEdges 𝒮₂) :=
    Finset.disjoint_of_subset_right Finset.subset_union_right Finset.sdiff_disjoint
  have hcard := forcedEdges_union_sdiff_card hd1 hd2
  rw [← hE, hc1, hc2] at hcard
  have hr : 0 < 1 - r := by linarith only [hr1]
  have hstep1 : gnpExp n r (fun G => v3I4 𝒮₁ f₁ 𝒮₂ f₂ G / v3RP n k p G ^ 2)
      ≤ gnpExp n r (fun G => v3Ind E G * (v3Ind (matchingEdges 𝒮₁) G
          * v3Ind (matchingEdges 𝒮₂) G / v3RP n k p G ^ 2)) := by
    refine gnpExp_mono hr0.le hr1.le fun G => ?_
    have hRP := pow_pos (v3RP_pos n k p G) 2
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hRP.le
    have h1 : v3Ind (coloringEdges f₁) G * v3Ind (coloringEdges f₂) G ≤ v3Ind E G := by
      rw [v3Ind_mul]; exact v3Ind_anti Finset.sdiff_subset G
    have h2 : 0 ≤ v3Ind (matchingEdges 𝒮₁) G * v3Ind (matchingEdges 𝒮₂) G :=
      mul_nonneg (v3Ind_nonneg _ _) (v3Ind_nonneg _ _)
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    unfold v3I4
    linarith only [h3]
  refine hstep1.trans ((gnpExp_force_le hr0.le hr1.le hEsub (Ψ := fun G =>
    v3Ind (matchingEdges 𝒮₁) G * v3Ind (matchingEdges 𝒮₂) G / v3RP n k p G ^ 2) ?_).trans ?_)
  · intro G
    rw [v3Ind_del hdis1, v3Ind_del hdis2]
    refine div_le_div_of_nonneg_left (mul_nonneg (v3Ind_nonneg _ _) (v3Ind_nonneg _ _))
      (pow_pos (v3RP_pos n k p G) 2) ?_
    exact pow_le_pow_left₀ (v3RP_pos n k p G).le (v3RP_anti k p (v3Del_le G E)) 2
  · refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (gnpExp_nonneg hr0.le hr1.le fun G =>
      div_nonneg (mul_nonneg (v3Ind_nonneg _ _) (v3Ind_nonneg _ _)) (sq_nonneg _))
    have e1 : ∀ j : ℕ, (1 - r) ^ j = Real.exp ((j : ℝ) * -v3q r) := by
      intro j
      rw [Real.exp_natCast_mul]; congr 1
      unfold v3q; rw [neg_neg, Real.exp_log hr]
    rw [e1, e1, e1, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have h4 : (E.card : ℝ) + ((commonNonLabelPairs 𝒮₁ f₁ 𝒮₂ f₂).card : ℝ)
        = (v3HF n k p 𝒮₁ : ℝ) + (v3HF n k p 𝒮₂ : ℝ) := by exact_mod_cast hcard
    have h5 : (E.card : ℝ) = (v3HF n k p 𝒮₁ : ℝ) + (v3HF n k p 𝒮₂ : ℝ)
        - ((commonNonLabelPairs 𝒮₁ f₁ 𝒮₂ f₂).card : ℝ) := by linarith only [h4]
    rw [h5]; ring

/-- Forcing a near pair under a single tilt. -/
theorem v3_near_force {n k : ℕ} {p r : ℝ} (R : V3Reg n k p) (hr0 : 0 < r) (hr1 : r < 1)
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n))} (h₁ : 𝒮₁ ∈ v3M n p) (h₂ : 𝒮₂ ∈ v3M n p)
    {f₁ : Fin (k - 𝒮₁.card) → Finset (Fin n)} (hf₁ : f₁ ∈ v3HC n k p 𝒮₁)
    {f₂ : Fin (k - 𝒮₂.card) → Finset (Fin n)} (hf₂ : f₂ ∈ v3HC n k p 𝒮₂) :
    gnpExp n r (fun G => v3I4 𝒮₁ f₁ 𝒮₂ f₂ G / v3RP n k p G)
      ≤ (1 - r) ^ (v3HF n k p 𝒮₁)
        * Real.exp (-v3q r * (((matchingEdges 𝒮₂ ∪ coloringEdges f₂)
            \ (matchingEdges 𝒮₁ ∪ coloringEdges f₁)).card : ℝ))
        * gnpExp n r (fun G => v3Ind (matchingEdges 𝒮₁) G / v3RP n k p G) := by
  obtain ⟨hE1, hc1, hd1⟩ := v3HC_facts R h₁ hf₁
  obtain ⟨hE2, -, -⟩ := v3HC_facts R h₂ hf₂
  set New := (matchingEdges 𝒮₂ ∪ coloringEdges f₂) \ (matchingEdges 𝒮₁ ∪ coloringEdges f₁) with hNew
  set E := coloringEdges f₁ ∪ New with hE
  have hEsub : E ⊆ edgePairs n := Finset.union_subset hE1
    (Finset.sdiff_subset.trans (Finset.union_subset (matchingEdges_subset_edgePairs _) hE2))
  have hdisN : Disjoint New (matchingEdges 𝒮₁ ∪ coloringEdges f₁) := Finset.sdiff_disjoint
  have hdis1 : Disjoint E (matchingEdges 𝒮₁) :=
    Finset.disjoint_union_left.mpr ⟨hd1,
      Finset.disjoint_of_subset_right Finset.subset_union_left hdisN⟩
  have hcard : E.card = v3HF n k p 𝒮₁ + New.card := by
    rw [hE, Finset.card_union_of_disjoint, hc1]
    exact (Finset.disjoint_of_subset_right Finset.subset_union_right hdisN).symm
  have hr : 0 < 1 - r := by linarith only [hr1]
  have hstep1 : gnpExp n r (fun G => v3I4 𝒮₁ f₁ 𝒮₂ f₂ G / v3RP n k p G)
      ≤ gnpExp n r (fun G => v3Ind E G * (v3Ind (matchingEdges 𝒮₁) G / v3RP n k p G)) := by
    refine gnpExp_mono hr0.le hr1.le fun G => ?_
    have hRP := v3RP_pos n k p G
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hRP.le
    have h1 : v3Ind (coloringEdges f₁) G
        * (v3Ind (matchingEdges 𝒮₂) G * v3Ind (coloringEdges f₂) G) ≤ v3Ind E G := by
      rw [v3Ind_mul, v3Ind_mul]
      exact v3Ind_anti (Finset.union_subset_union_right Finset.sdiff_subset) G
    have h3 := mul_le_mul_of_nonneg_right h1 (v3Ind_nonneg (matchingEdges 𝒮₁) G)
    unfold v3I4
    linarith only [h3]
  refine hstep1.trans ((gnpExp_force_le hr0.le hr1.le hEsub (Ψ := fun G =>
    v3Ind (matchingEdges 𝒮₁) G / v3RP n k p G) ?_).trans ?_)
  · intro G
    rw [v3Ind_del hdis1]
    exact div_le_div_of_nonneg_left (v3Ind_nonneg _ _) (v3RP_pos n k p G)
      (v3RP_anti k p (v3Del_le G E))
  · refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (gnpExp_nonneg hr0.le hr1.le fun G =>
      div_nonneg (v3Ind_nonneg _ _) (v3RP_pos _ _ _ _).le)
    rw [hcard, pow_add]
    congr 1
    have h1 : (1 - r) = Real.exp (-v3q r) := by unfold v3q; rw [neg_neg, Real.exp_log hr]
    rw [h1, ← Real.exp_natCast_mul]
    congr 1; ring

/-- Contribution of the pairs that are not nearly equal. -/
theorem v3_far_part {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p) (hf : V3Frozen n p p') :
    gnpExp n p' (fun G => Real.exp (2 * v3Theta n k p p' * (G.edgeFinset.card : ℝ))
        * (v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ => (1 - v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂) * v3I4 𝒮₁ f₁ 𝒮₂ f₂ G)
          / v3RP n k p G ^ 2))
      ≤ v3Lambda n k p p' ^ 2 * (gnpExp n p (fun G => v3U n k p G ^ 2) + 20 / v3L n) := by
  have S := R.base.sizes
  have T := v3_tilt_facts R hf
  have X := v3_tilt_exp R hf
  have hL_pos := S.L_pos
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  have hn := S.n_pos
  have hp1 : p' < 1 := by linarith only [T.p'_le]
  have hdens1 := v3_tilted_density R hf (i := 1) zero_le_one (by norm_num)
  rw [one_mul] at hdens1
  obtain ⟨hlam1, -, -, hq1, -⟩ := hdens1
  obtain ⟨hlam, hr0, hr1, hq2, hq2c⟩ := v3_tilted_density R hf (i := 2) (by norm_num) le_rfl
  set θ := v3Theta n k p p' with hθ
  set r := v3PT p' (2 * θ) with hr
  set F := v3FE n k p with hF
  set A := Real.exp (-(v3q r - v3q p) * F) with hA
  have hA0 : 0 < A := Real.exp_pos _
  have hr1' : 0 < 1 - r := by linarith only [hr1]
  have hq2' : |v3q r - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ) :=
    hq2c.trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) hn.le)
  set z := Real.exp (v3q r) - 1 with hz
  have hz0 : 0 ≤ z := by
    rw [hz]
    linarith only [Real.one_le_exp (v3q_pos hr0 hr1).le]
  have hz2 : z ≤ 2 := by
    have h1 : Real.exp (v3q r) = 1 / (1 - r) := by
      unfold v3q; rw [Real.exp_neg, Real.exp_log hr1', one_div]
    have h2 := (v3Mu_close (j := 0) R.base hr1 hq2c (by push_cast; positivity)).2
    rw [hz, h1]
    have h3 : 1 / (1 - r) ≤ 3 := by rw [div_le_iff₀ hr1']; linarith only [h2]
    linarith only [h3]
  set Q := 2 * z * F * F / (n : ℝ) ^ 2 with hQ
  -- the exponent of a pair of matchings
  have hexpQ : ∀ 𝒮₁ ∈ v3M n p, ∀ 𝒮₂ ∈ v3M n p,
      2 * z * (v3HF n k p 𝒮₁ : ℝ) * (v3HF n k p 𝒮₂ : ℝ) / (n : ℝ) ^ 2 ≤ Q + 1 / v3L n := by
    intro 𝒮₁ h1 𝒮₂ h2
    have hempty : (∅ : Finset (Finset (Fin n))) ∈ v3M n p := empty_mem_matchingsIn _ _
    have b1 := v3HF_bounds R h1 hempty
    have b2 := v3HF_bounds R h2 hempty
    have hFb := T.F_hi
    set F1 := (v3HF n k p 𝒮₁ : ℝ)
    set F2 := (v3HF n k p 𝒮₂ : ℝ)
    set M := (v3TwoLayerMCap n p : ℝ)
    set e := 2 * (v3L n) ^ 16 * M + 2 * (v3L n) ^ 10 with he
    have c1 : F1 - F ≤ e := (le_abs_self _).trans b1.2
    have c2 : F2 - F ≤ e := (le_abs_self _).trans b2.2
    have hsL : v3S0 n p ≤ (v3L n) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right S.H_le hL_pos.le, S.s0_hi]
    have hnL : (n : ℝ) * v3S0 n p ≤ (n : ℝ) * (v3L n) ^ 2 := mul_le_mul_of_nonneg_left hsL hn.le
    have hF10 : 0 ≤ F1 := Nat.cast_nonneg _
    have hF0 : 0 ≤ F := Nat.cast_nonneg _
    have he0 : 0 ≤ e := by positivity
    have hM1 : 1 ≤ M := (one_le_pow₀ hL1).trans S.m_lo
    have he4 : e ≤ 4 * (v3L n) ^ 16 * M := by
      have h3 : (v3L n) ^ 10 * 1 ≤ (v3L n) ^ 16 * M :=
        mul_le_mul (pow_le_pow_right₀ hL1 (by norm_num)) hM1 zero_le_one (by positivity)
      linarith only [h3, he]
    have hprod : F1 * F2 ≤ F * F + 2 * ((n : ℝ) * (v3L n) ^ 2) * e := by
      have d1 : F1 * F2 ≤ F1 * (F + e) := mul_le_mul_of_nonneg_left (by linarith only [c2]) hF10
      have d2 : F1 * F ≤ (F + e) * F := mul_le_mul_of_nonneg_right (by linarith only [c1]) hF0
      have d3 : F1 * e ≤ (n : ℝ) * (v3L n) ^ 2 * e :=
        mul_le_mul_of_nonneg_right (b1.1.2.trans hnL) he0
      have d4 : e * F ≤ e * ((n : ℝ) * (v3L n) ^ 2) :=
        mul_le_mul_of_nonneg_left (hFb.trans hnL) he0
      linarith only [d1, d2, d3, d4]
    have h3 : 2 * z * F1 * F2 / (n : ℝ) ^ 2
        ≤ Q + 2 * z * (2 * ((n : ℝ) * (v3L n) ^ 2) * e) / (n : ℝ) ^ 2 := by
      rw [hQ, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have := mul_le_mul_of_nonneg_left hprod (by linarith only [hz0] : 0 ≤ 2 * z)
      linarith only [this]
    refine h3.trans (add_le_add_right ?_ Q)
    rw [div_le_div_iff₀ (by positivity) hL_pos, one_mul]
    have h4 : 2 * z * (2 * ((n : ℝ) * (v3L n) ^ 2) * e) * v3L n
        ≤ 4 * (2 * ((n : ℝ) * (v3L n) ^ 2) * (4 * (v3L n) ^ 16 * M)) * v3L n := by
      refine mul_le_mul_of_nonneg_right ?_ hL_pos.le
      exact mul_le_mul (by linarith only [hz2])
        (mul_le_mul_of_nonneg_left he4 (by positivity)) (by positivity) (by norm_num)
    refine h4.trans ?_
    calc _ = (n : ℝ) * (32 * (v3L n) ^ 19 * M) := by ring
      _ ≤ (n : ℝ) * ((v3L n) ^ 100 * M) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
            (by linarith only [hM1])) hn.le
          calc 32 * (v3L n) ^ 19 ≤ v3L n * (v3L n) ^ 19 :=
                mul_le_mul_of_nonneg_right (by linarith only [hL100]) (by positivity)
            _ = (v3L n) ^ 20 := by ring
            _ ≤ _ := pow_le_pow_right₀ hL1 (by norm_num)
      _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left S.m_hi hn.le
      _ = _ := by ring
  set K := (1 + 1 / v3L n) * Real.exp (Q + 1 / v3L n) with hK
  have hK0 : 0 < K := by positivity
  set c0 := 1 + 1 / (50 * v3L n) with hc0
  -- expectation under the double tilt
  have hE : gnpExp n r (fun G => v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ =>
        (1 - v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂) * v3I4 𝒮₁ f₁ 𝒮₂ f₂ G) / v3RP n k p G ^ 2)
      ≤ K * (A * c0) ^ 2 * gnpExp n r (fun G => v3U n k p G ^ 2) := by
    have h1 : (fun G : SimpleGraph (Fin n) => v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ =>
        (1 - v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂) * v3I4 𝒮₁ f₁ 𝒮₂ f₂ G) / v3RP n k p G ^ 2)
        = fun G => v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ =>
          (1 - v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂) * (v3I4 𝒮₁ f₁ 𝒮₂ f₂ G / v3RP n k p G ^ 2)) := by
      funext G
      unfold v3Pair
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun 𝒮₁ _ => Finset.sum_congr rfl fun f₁ _ =>
        Finset.sum_congr rfl fun 𝒮₂ _ => Finset.sum_congr rfl fun f₂ _ => ?_
      ring
    rw [h1, gnpExp_v3Pair]
    set J : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ := fun 𝒮₁ 𝒮₂ =>
      gnpExp n r (fun G => v3Ind (matchingEdges 𝒮₁) G * v3Ind (matchingEdges 𝒮₂) G
        / v3RP n k p G ^ 2) with hJ
    have hJ0 : ∀ 𝒮₁ 𝒮₂, 0 ≤ J 𝒮₁ 𝒮₂ := fun 𝒮₁ 𝒮₂ => gnpExp_nonneg hr0.le hr1.le fun G =>
      div_nonneg (mul_nonneg (v3Ind_nonneg _ _) (v3Ind_nonneg _ _)) (sq_nonneg _)
    refine (v3Pair_mono (ω' := fun 𝒮₁ f₁ 𝒮₂ f₂ => (if isNearPair ((n : ℝ) / (k : ℝ))
        (Real.exp (-100)) 𝒮₁ f₁ 𝒮₂ f₂ then 0
        else Real.exp (v3q r * ((commonNonLabelPairs 𝒮₁ f₁ 𝒮₂ f₂).card : ℝ)))
        * ((1 - r) ^ (v3HF n k p 𝒮₁) * (1 - r) ^ (v3HF n k p 𝒮₂) * J 𝒮₁ 𝒮₂)) ?_).trans ?_
    · intro 𝒮₁ h1 f₁ hf1 𝒮₂ h2 f₂ hf2
      rw [gnpExp_mul_const]
      unfold v3Nu
      by_cases hnear : isNearPair ((n : ℝ) / (k : ℝ)) (Real.exp (-100)) 𝒮₁ f₁ 𝒮₂ f₂
      · rw [ite_eq_left hnear, ite_eq_left hnear, sub_self, zero_mul, zero_mul]
      · rw [ite_eq_right hnear, ite_eq_right hnear, sub_zero, one_mul]
        refine (v3_far_force R hr0 hr1 h1 h2 hf1 hf2).trans (le_of_eq ?_)
        rw [hJ]; ring
    · -- collect the sums
      have hswap : v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ => (if isNearPair ((n : ℝ) / (k : ℝ))
          (Real.exp (-100)) 𝒮₁ f₁ 𝒮₂ f₂ then 0
          else Real.exp (v3q r * ((commonNonLabelPairs 𝒮₁ f₁ 𝒮₂ f₂).card : ℝ)))
          * ((1 - r) ^ (v3HF n k p 𝒮₁) * (1 - r) ^ (v3HF n k p 𝒮₂) * J 𝒮₁ 𝒮₂))
          = ∑ 𝒮₁ ∈ v3M n p, ∑ 𝒮₂ ∈ v3M n p,
            ((v3GW n k p 𝒮₁ * (1 - r) ^ (v3HF n k p 𝒮₁))
              * (v3GW n k p 𝒮₂ * (1 - r) ^ (v3HF n k p 𝒮₂)) * J 𝒮₁ 𝒮₂)
            * ∑ f₁ ∈ v3HC n k p 𝒮₁, ∑ f₂ ∈ v3HC n k p 𝒮₂,
              (if isNearPair ((n : ℝ) / (k : ℝ)) (Real.exp (-100)) 𝒮₁ f₁ 𝒮₂ f₂ then 0
              else Real.exp (v3q r * ((commonNonLabelPairs 𝒮₁ f₁ 𝒮₂ f₂).card : ℝ))) := by
        unfold v3Pair
        refine Finset.sum_congr rfl fun 𝒮₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun 𝒮₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f₂ _ => ?_
        ring
      rw [hswap]
      have hterm : ∀ 𝒮₁ ∈ v3M n p, ∀ 𝒮₂ ∈ v3M n p,
          ((v3GW n k p 𝒮₁ * (1 - r) ^ (v3HF n k p 𝒮₁))
              * (v3GW n k p 𝒮₂ * (1 - r) ^ (v3HF n k p 𝒮₂)) * J 𝒮₁ 𝒮₂)
            * ∑ f₁ ∈ v3HC n k p 𝒮₁, ∑ f₂ ∈ v3HC n k p 𝒮₂,
              (if isNearPair ((n : ℝ) / (k : ℝ)) (Real.exp (-100)) 𝒮₁ f₁ 𝒮₂ f₂ then 0
              else Real.exp (v3q r * ((commonNonLabelPairs 𝒮₁ f₁ 𝒮₂ f₂).card : ℝ)))
          ≤ K * (A * c0) ^ 2 * (v3W n k p 𝒮₁ * v3W n k p 𝒮₂ * J 𝒮₁ 𝒮₂) := by
        intro 𝒮₁ h1 𝒮₂ h2
        obtain ⟨c1, c1lo, c1hi, c1eq⟩ := v3_forced_weight R hr1 hq2c h1
        obtain ⟨c2, c2lo, c2hi, c2eq⟩ := v3_forced_weight R hr1 hq2c h2
        have hfar := v3_twoLayer_nonNear_pairs_le R hq2' h1 h2
        set b1 := v3GW n k p 𝒮₁ * (1 - r) ^ (v3HF n k p 𝒮₁)
        set b2 := v3GW n k p 𝒮₂ * (1 - r) ^ (v3HF n k p 𝒮₂)
        have hb1 : 0 ≤ b1 := mul_nonneg (v3GW_nonneg _ _ _ _) (pow_nonneg hr1'.le _)
        have hb2 : 0 ≤ b2 := mul_nonneg (v3GW_nonneg _ _ _ _) (pow_nonneg hr1'.le _)
        have hw1 := (matchingWeight_pos n k (v3ACut n p) (v3q p) 𝒮₁).le
        have hw2 := (matchingWeight_pos n k (v3ACut n p) (v3q p) 𝒮₂).le
        have hexp := Real.exp_le_exp.mpr (hexpQ 𝒮₁ h1 𝒮₂ h2)
        set M1 := ((v3HC n k p 𝒮₁).card : ℝ)
        set M2 := ((v3HC n k p 𝒮₂).card : ℝ)
        have hM1 : 0 ≤ M1 := Nat.cast_nonneg _
        have hM2 : 0 ≤ M2 := Nat.cast_nonneg _
        have h3 : (1 + 1 / v3L n) * Real.exp (2 * z * (v3HF n k p 𝒮₁ : ℝ) * (v3HF n k p 𝒮₂ : ℝ)
            / (n : ℝ) ^ 2) * M1 * M2 ≤ K * M1 * M2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hM1) hM2
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
        have h4 := mul_le_mul_of_nonneg_left (hfar.trans h3)
          (mul_nonneg (mul_nonneg hb1 hb2) (hJ0 𝒮₁ 𝒮₂))
        refine h4.trans ?_
        have hinv : 0 ≤ 1 / (50 * v3L n) := by positivity
        have hinv1 : 1 / (50 * v3L n) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith only [hL1]
        have hc10 : 0 ≤ c1 := by linarith only [c1lo, hinv1]
        have hc20 : 0 ≤ c2 := by linarith only [c2lo, hinv1]
        calc b1 * b2 * J 𝒮₁ 𝒮₂ * (K * M1 * M2)
            = K * ((M1 * b1) * (M2 * b2)) * J 𝒮₁ 𝒮₂ := by ring
          _ = K * (A ^ 2 * (c1 * c2)) * (v3W n k p 𝒮₁ * v3W n k p 𝒮₂ * J 𝒮₁ 𝒮₂) := by
              rw [c1eq, c2eq]; ring
          _ ≤ K * (A ^ 2 * (c0 * c0)) * (v3W n k p 𝒮₁ * v3W n k p 𝒮₂ * J 𝒮₁ 𝒮₂) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hw1 hw2) (hJ0 _ _))
              refine mul_le_mul_of_nonneg_left ?_ hK0.le
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              exact mul_le_mul c1hi c2hi hc20 (by linarith only [hc0, hinv])
          _ = _ := by ring
      refine (Finset.sum_le_sum fun 𝒮₁ h1 => Finset.sum_le_sum fun 𝒮₂ h2 =>
        hterm 𝒮₁ h1 𝒮₂ h2).trans (le_of_eq ?_)
      have hU2 : gnpExp n r (fun G => v3U n k p G ^ 2)
          = ∑ 𝒮₁ ∈ v3M n p, ∑ 𝒮₂ ∈ v3M n p, v3W n k p 𝒮₁ * v3W n k p 𝒮₂ * J 𝒮₁ 𝒮₂ := by
        have h2 : (fun G : SimpleGraph (Fin n) => v3U n k p G ^ 2)
            = fun G => ∑ 𝒮₁ ∈ v3M n p, ∑ 𝒮₂ ∈ v3M n p, v3W n k p 𝒮₁ * v3W n k p 𝒮₂
              * (v3Ind (matchingEdges 𝒮₁) G * v3Ind (matchingEdges 𝒮₂) G
                / v3RP n k p G ^ 2) := by
          funext G
          rw [sq, v3U_eq_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun 𝒮₁ _ => Finset.sum_congr rfl fun 𝒮₂ _ => ?_
          rw [sq]
          have := (v3RP_pos n k p G).ne'
          field_simp
        rw [h2, gnpExp_finset_sum]
        refine Finset.sum_congr rfl fun 𝒮₁ _ => ?_
        rw [gnpExp_finset_sum]
        exact Finset.sum_congr rfl fun 𝒮₂ _ => gnpExp_mul_const _ _ _
      rw [hU2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun 𝒮₁ _ => ?_
      rw [Finset.mul_sum]
  -- assemble
  have ht := (gnpExp_exp_mul_edgeCard n T.p'_pos hp1 (2 * θ) (fun G =>
    v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ => (1 - v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂) * v3I4 𝒮₁ f₁ 𝒮₂ f₂ G)
      / v3RP n k p G ^ 2)).2.2.2.2
  rw [ht]
  change v3Lam p' (2 * θ) ^ (n.choose 2) * gnpExp n r _ ≤ _
  set U2r := gnpExp n r (fun G => v3U n k p G ^ 2) with hU2r
  set U2 := gnpExp n p (fun G => v3U n k p G ^ 2) with hU2
  have hUr0 : 0 ≤ U2r := gnpExp_nonneg hr0.le hr1.le fun G => sq_nonneg _
  have hU21 : U2 ≤ 1 := by
    have h1 := gnpExp_mono (n := n) R.hp0.le (by linarith only [R.hp1] : p ≤ 1)
      (f := fun G => v3U n k p G ^ 2) (g := fun _ => (1 : ℝ)) (fun G =>
        pow_le_one₀ (v3U_nonneg n k p G) (v3U_le_one n k p G))
    rwa [gnpExp_const] at h1
  have hcoup := (abs_le.mp (v3_ratio_coupling (C := v3Floor n p) R hr0 hr1 R.hp0
    (by linarith only [R.hp1]) hq2c (by rw [sub_self, abs_zero]; positivity)
    (Real.exp_pos _) 2 (Or.inr rfl))).2
  have hcoup' : U2r ≤ U2 + 1 / v3L n := by
    have h1 : U2r - U2 ≤ 1 / v3L n := hcoup
    linarith only [h1]
  -- the quadratic cancellation
  have hlamexp : ∀ x : ℝ, 0 < v3Lam p' x → v3Lam p' x ^ (n.choose 2)
      = Real.exp ((n.choose 2 : ℝ) * Real.log (v3Lam p' x)) := by
    intro x hx; rw [Real.exp_natCast_mul, Real.exp_log hx]
  have hcancel : v3Lam p' (2 * θ) ^ (n.choose 2) * (A ^ 2 * Real.exp Q)
      ≤ v3Lambda n k p p' ^ 2 * Real.exp (1 / v3L n) := by
    unfold v3Lambda
    rw [hlamexp _ hlam, hlamexp _ hlam1, hA, ← Real.exp_add, ← Real.exp_nsmul, ← Real.exp_nsmul,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, nsmul_eq_mul, nsmul_eq_mul]
    have h1 := X.quad
    rw [hq1, hq2]
    push_cast
    linarith only [h1]
  have hinv0 : 0 < 1 / v3L n := one_div_pos.mpr hL_pos
  have hinv100 : 1 / v3L n ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hL100
  have he2 : Real.exp (2 / v3L n) ≤ 1 + 3 * (1 / v3L n) := by
    have h1 := (abs_le.mp (abs_exp_sub_lin_le (u := 2 / v3L n) (by
      have : 2 / v3L n = 2 * (1 / v3L n) := by ring
      linarith only [this, hinv100]))).2
    have h2 : 2 / v3L n = 2 * (1 / v3L n) := by ring
    rw [h2] at h1 ⊢
    nlinarith only [h1, hinv0, hinv100]
  have hconst : (1 + 1 / v3L n) * c0 ^ 2 * Real.exp (2 / v3L n) ≤ 1 + 6 * (1 / v3L n) := by
    have h1 : c0 = 1 + 1 / v3L n / 50 := by rw [hc0, div_div, mul_comm]
    set x := 1 / v3L n
    rw [h1]
    have h2 : (1 + x) * (1 + x / 50) ^ 2 ≤ 1 + 2 * x := by
      have h3 : x * x ≤ 1 / 100 * x := mul_le_mul_of_nonneg_right hinv100 hinv0.le
      have h4 : x * x * x ≤ 1 / 100 * x * x :=
        mul_le_mul_of_nonneg_right h3 hinv0.le
      have h5 : (1 + x) * (1 + x / 50) ^ 2
          = 1 + x + x / 25 + (1 / 25 + 1 / 2500) * (x * x) + 1 / 2500 * (x * x * x) := by ring
      rw [h5]
      linarith only [h3, h4, hinv0]
    calc (1 + x) * (1 + x / 50) ^ 2 * Real.exp (2 / v3L n) ≤ (1 + 2 * x) * (1 + 3 * x) :=
          mul_le_mul h2 he2 (Real.exp_pos _).le (by linarith only [hinv0])
      _ ≤ _ := by nlinarith only [hinv0, hinv100]
  have hΛ0 : 0 ≤ v3Lambda n k p p' ^ 2 := sq_nonneg _
  have hKe : K * (A * c0) ^ 2 = (A ^ 2 * Real.exp Q)
      * ((1 + 1 / v3L n) * c0 ^ 2 * Real.exp (1 / v3L n)) := by
    rw [hK, Real.exp_add]; ring
  have hc0pos : 0 < c0 := by rw [hc0]; positivity
  calc v3Lam p' (2 * θ) ^ (n.choose 2) * gnpExp n r _
      ≤ v3Lam p' (2 * θ) ^ (n.choose 2) * (K * (A * c0) ^ 2 * U2r) :=
        mul_le_mul_of_nonneg_left hE (pow_nonneg hlam.le _)
    _ = (v3Lam p' (2 * θ) ^ (n.choose 2) * (A ^ 2 * Real.exp Q))
          * ((1 + 1 / v3L n) * c0 ^ 2 * Real.exp (1 / v3L n) * U2r) := by rw [hKe]; ring
    _ ≤ (v3Lambda n k p p' ^ 2 * Real.exp (1 / v3L n))
          * ((1 + 1 / v3L n) * c0 ^ 2 * Real.exp (1 / v3L n) * U2r) :=
        mul_le_mul_of_nonneg_right hcancel (by positivity)
    _ = v3Lambda n k p p' ^ 2 * ((1 + 1 / v3L n) * c0 ^ 2 * Real.exp (2 / v3L n) * U2r) := by
        have : Real.exp (2 / v3L n) = Real.exp (1 / v3L n) * Real.exp (1 / v3L n) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this]; ring
    _ ≤ v3Lambda n k p p' ^ 2 * (U2 + 20 / v3L n) := by
        refine mul_le_mul_of_nonneg_left ?_ hΛ0
        have h1 := mul_le_mul_of_nonneg_right hconst hUr0
        have h20 : 20 / v3L n = 20 * (1 / v3L n) := by ring
        rw [h20]
        nlinarith only [h1, hcoup', hU21, hinv0, hinv100, hUr0]

/-- Contribution of the nearly equal pairs, using one tilt and the edge cap. -/
theorem v3_near_part {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p) (hf : V3Frozen n p p') :
    gnpExp n p' (fun G => v3Typ n p p' G
        * (Real.exp (2 * v3Theta n k p p' * (G.edgeFinset.card : ℝ))
        * (v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ => v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂ * v3I4 𝒮₁ f₁ 𝒮₂ f₂ G)
          / v3RP n k p G ^ 2)))
      ≤ v3Lambda n k p p' ^ 2 * (1 / v3L n) := by
  have B := R.base
  have S := B.sizes
  have T := v3_tilt_facts R hf
  have X := v3_tilt_exp R hf
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩ := v3_gap_facts B
  have hL_pos := S.L_pos
  have hL100 : (100 : ℝ) ≤ v3L n := le_trans (by norm_num) S.L_big
  have hL1 : (1 : ℝ) ≤ v3L n := by linarith only [hL100]
  have hn := S.n_pos
  have hp1 : p' < 1 := by linarith only [T.p'_le]
  have hdens1 := v3_tilted_density R hf (i := 1) zero_le_one (by norm_num)
  rw [one_mul] at hdens1
  obtain ⟨hlam, hr0, hr1, hq1, hq1c⟩ := hdens1
  set θ := v3Theta n k p p' with hθ
  set r := v3PT p' θ with hr
  set F := v3FE n k p with hF
  set A := Real.exp (-(v3q r - v3q p) * F) with hA
  have hA0 : 0 < A := Real.exp_pos _
  have hr1' : 0 < 1 - r := by linarith only [hr1]
  have hq1' : |v3q r - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ) :=
    hq1c.trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) hn.le)
  set h := v3Gap n p
  set J0 := v3J0 n p
  set Xn : SimpleGraph (Fin n) → ℝ := fun G =>
    v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ => v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂ * v3I4 𝒮₁ f₁ 𝒮₂ f₂ G) with hXn
  have hXn0 : ∀ G, 0 ≤ Xn G := fun G => Finset.sum_nonneg fun 𝒮₁ _ => Finset.sum_nonneg fun f₁ _ =>
    Finset.sum_nonneg fun 𝒮₂ _ => Finset.sum_nonneg fun f₂ _ =>
      mul_nonneg (mul_nonneg (v3GW_nonneg _ _ _ _) (v3GW_nonneg _ _ _ _))
        (mul_nonneg (v3Nu_mem _ _ _ _).1 (v3I4_nonneg _ _ _ _ _))
  set cap := Real.exp (θ * v3Cap n p p' - (J0 + h)) with hcap
  -- one factor of the likelihood is bounded on the typical event
  have hpt : ∀ G : SimpleGraph (Fin n), v3Typ n p p' G
      * (Real.exp (2 * θ * (G.edgeFinset.card : ℝ)) * (Xn G / v3RP n k p G ^ 2))
      ≤ cap * (Real.exp (θ * (G.edgeFinset.card : ℝ)) * (Xn G / v3RP n k p G)) := by
    intro G
    have hRP := v3RP_pos n k p G
    have hrhs : 0 ≤ Real.exp (θ * (G.edgeFinset.card : ℝ)) * (Xn G / v3RP n k p G) :=
      mul_nonneg (Real.exp_pos _).le (div_nonneg (hXn0 G) hRP.le)
    unfold v3Typ
    by_cases he : (G.edgeFinset.card : ℝ) ≤ v3Cap n p p'
    · rw [ite_eq_left he, one_mul]
      have h1 : Real.exp (θ * (G.edgeFinset.card : ℝ)) / v3RP n k p G ≤ cap := by
        rw [div_le_iff₀ hRP]
        have h2 : cap * v3Floor n p ≤ cap * v3RP n k p G :=
          mul_le_mul_of_nonneg_left (v3Floor_le_RP n k p G) (Real.exp_pos _).le
        refine le_trans ?_ h2
        unfold v3Floor
        rw [hcap, ← Real.exp_add, Real.exp_le_exp]
        have := mul_le_mul_of_nonneg_left he T.θ_pos.le
        linarith only [this]
      calc _ = (Real.exp (θ * (G.edgeFinset.card : ℝ)) / v3RP n k p G)
            * (Real.exp (θ * (G.edgeFinset.card : ℝ)) * (Xn G / v3RP n k p G)) := by
            have : Real.exp (2 * θ * (G.edgeFinset.card : ℝ))
                = Real.exp (θ * (G.edgeFinset.card : ℝ)) * Real.exp (θ * (G.edgeFinset.card : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [this, sq]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hrhs
    · rw [ite_eq_right he, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le hrhs
  have hstep := gnpExp_mono (n := n) T.p'_pos.le hp1.le hpt
  refine hstep.trans ?_
  rw [gnpExp_mul_const]
  have ht := (gnpExp_exp_mul_edgeCard n T.p'_pos hp1 θ (fun G => Xn G / v3RP n k p G)).2.2.2.2
  rw [ht]
  change cap * (v3Lam p' θ ^ (n.choose 2) * gnpExp n r _) ≤ _
  -- the near sum under one tilt
  set C := Real.exp (60 * v3L n * Real.sqrt (v3H p * v3L n)) with hC
  set Z := Real.exp (46 * ((n : ℝ) / (k : ℝ))) with hZ
  have hE : gnpExp n r (fun G => Xn G / v3RP n k p G) ≤ 2 * A * (C * Z) := by
    have h1 : (fun G : SimpleGraph (Fin n) => Xn G / v3RP n k p G)
        = fun G => v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ =>
          v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂ * (v3I4 𝒮₁ f₁ 𝒮₂ f₂ G / v3RP n k p G)) := by
      funext G
      rw [hXn]; unfold v3Pair
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun 𝒮₁ _ => Finset.sum_congr rfl fun f₁ _ =>
        Finset.sum_congr rfl fun 𝒮₂ _ => Finset.sum_congr rfl fun f₂ _ => ?_
      ring
    rw [h1, gnpExp_v3Pair]
    set I1 : Finset (Finset (Fin n)) → ℝ := fun 𝒮₁ =>
      gnpExp n r (fun G => v3Ind (matchingEdges 𝒮₁) G / v3RP n k p G) with hI1
    have hI10 : ∀ 𝒮₁, 0 ≤ I1 𝒮₁ := fun 𝒮₁ => gnpExp_nonneg hr0.le hr1.le fun G =>
      div_nonneg (v3Ind_nonneg _ _) (v3RP_pos _ _ _ _).le
    have hinner : ∀ 𝒮₁ ∈ v3M n p, ∀ f₁ ∈ v3HC n k p 𝒮₁,
        ∑ 𝒮₂ ∈ v3M n p, ∑ f₂ ∈ v3HC n k p 𝒮₂, v3GW n k p 𝒮₁ * v3GW n k p 𝒮₂
          * gnpExp n r (fun G => v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂ * (v3I4 𝒮₁ f₁ 𝒮₂ f₂ G / v3RP n k p G))
        ≤ (v3GW n k p 𝒮₁ * (1 - r) ^ (v3HF n k p 𝒮₁)) * I1 𝒮₁ * (C * Z) := by
      intro 𝒮₁ h1 f₁ hf1
      have hnear := v3_twoLayer_near_pairs_le R hq1' h1 hf1
      set b1 := v3GW n k p 𝒮₁ * (1 - r) ^ (v3HF n k p 𝒮₁) with hb1
      have hb10 : 0 ≤ b1 := mul_nonneg (v3GW_nonneg _ _ _ _) (pow_nonneg hr1'.le _)
      have hbound : ∀ 𝒮₂ ∈ v3M n p, ∑ f₂ ∈ v3HC n k p 𝒮₂, v3GW n k p 𝒮₁ * v3GW n k p 𝒮₂
          * gnpExp n r (fun G => v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂ * (v3I4 𝒮₁ f₁ 𝒮₂ f₂ G / v3RP n k p G))
          ≤ b1 * I1 𝒮₁ * C * ((1 / ((k - 𝒮₂.card).factorial : ℝ)) * ∑ f₂ ∈ v3HC n k p 𝒮₂,
            (if isNearPair ((n : ℝ) / (k : ℝ)) (Real.exp (-100)) 𝒮₁ f₁ 𝒮₂ f₂ then
              Real.exp (-v3q r * (((matchingEdges 𝒮₂ ∪ coloringEdges f₂)
                \ (matchingEdges 𝒮₁ ∪ coloringEdges f₁)).card : ℝ)) else 0)) := by
        intro 𝒮₂ h2
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun f₂ hf2 => ?_
        have hg2 : v3GW n k p 𝒮₂ ≤ C * (1 / ((k - 𝒮₂.card).factorial : ℝ)) := by
          obtain ⟨hpos, hle⟩ := v3HC_weight_le R h2
          have hposR : (0 : ℝ) < ((v3HC n k p 𝒮₂).card : ℝ) := by exact_mod_cast hpos
          unfold v3GW
          rw [div_le_iff₀ hposR]
          have h3 := mul_le_mul_of_nonneg_right hle (Real.exp_pos (v3q p * (v3HF n k p 𝒮₂ : ℝ))).le
          refine h3.trans (le_of_eq ?_)
          have h4 : Real.exp (-v3q p * (v3HF n k p 𝒮₂ : ℝ)) * Real.exp (v3q p * (v3HF n k p 𝒮₂ : ℝ))
              = 1 := by
            rw [← Real.exp_add]
            have : -v3q p * (v3HF n k p 𝒮₂ : ℝ) + v3q p * (v3HF n k p 𝒮₂ : ℝ) = 0 := by ring
            rw [this, Real.exp_zero]
          calc _ = C * (((v3HC n k p 𝒮₂).card : ℝ) / ((k - 𝒮₂.card).factorial : ℝ))
                * (Real.exp (-v3q p * (v3HF n k p 𝒮₂ : ℝ))
                  * Real.exp (v3q p * (v3HF n k p 𝒮₂ : ℝ))) := by ring
            _ = _ := by rw [h4]; ring
        rw [gnpExp_mul_const]
        unfold v3Nu
        by_cases hnr : isNearPair ((n : ℝ) / (k : ℝ)) (Real.exp (-100)) 𝒮₁ f₁ 𝒮₂ f₂
        · rw [ite_eq_left hnr, ite_eq_left hnr, one_mul]
          have hforce := v3_near_force R hr0 hr1 h1 h2 hf1 hf2
          set ex := Real.exp (-v3q r * (((matchingEdges 𝒮₂ ∪ coloringEdges f₂)
                \ (matchingEdges 𝒮₁ ∪ coloringEdges f₁)).card : ℝ))
          have hex : 0 < ex := Real.exp_pos _
          calc _ ≤ v3GW n k p 𝒮₁ * v3GW n k p 𝒮₂
                * ((1 - r) ^ (v3HF n k p 𝒮₁) * ex * I1 𝒮₁) :=
                mul_le_mul_of_nonneg_left hforce
                  (mul_nonneg (v3GW_nonneg _ _ _ _) (v3GW_nonneg _ _ _ _))
            _ = v3GW n k p 𝒮₂ * (b1 * I1 𝒮₁ * ex) := by rw [hb1]; ring
            _ ≤ C * (1 / ((k - 𝒮₂.card).factorial : ℝ)) * (b1 * I1 𝒮₁ * ex) :=
                mul_le_mul_of_nonneg_right hg2 (mul_nonneg (mul_nonneg hb10 (hI10 _)) hex.le)
            _ = _ := by ring
        · rw [ite_eq_right hnr, ite_eq_right hnr, zero_mul, mul_zero, mul_zero, mul_zero]
      refine (Finset.sum_le_sum hbound).trans ?_
      rw [← Finset.mul_sum]
      calc _ ≤ b1 * I1 𝒮₁ * C * Z := mul_le_mul_of_nonneg_left hnear
            (mul_nonneg (mul_nonneg hb10 (hI10 _)) (Real.exp_pos _).le)
        _ = _ := by ring
    unfold v3Pair
    refine (Finset.sum_le_sum fun 𝒮₁ h1 => Finset.sum_le_sum fun f₁ hf1 =>
      hinner 𝒮₁ h1 f₁ hf1).trans ?_
    have hsum : ∀ 𝒮₁ ∈ v3M n p, ∑ _f₁ ∈ v3HC n k p 𝒮₁,
        (v3GW n k p 𝒮₁ * (1 - r) ^ (v3HF n k p 𝒮₁)) * I1 𝒮₁ * (C * Z)
        ≤ (2 * A * (C * Z)) * (v3W n k p 𝒮₁ * I1 𝒮₁) := by
      intro 𝒮₁ h1
      obtain ⟨c, hc1, hc2, hc3⟩ := v3_forced_weight R hr1 hq1c h1
      rw [Finset.sum_const, nsmul_eq_mul]
      have hw := (matchingWeight_pos n k (v3ACut n p) (v3q p) 𝒮₁).le
      have hinv1 : 1 / (50 * v3L n) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hL1]
      have hc : c ≤ 2 := by linarith only [hc2, hinv1]
      have hCZ : 0 ≤ C * Z := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      calc _ = (((v3HC n k p 𝒮₁).card : ℝ) * (v3GW n k p 𝒮₁ * (1 - r) ^ (v3HF n k p 𝒮₁)))
            * I1 𝒮₁ * (C * Z) := by ring
        _ = c * (A * (C * Z) * (v3W n k p 𝒮₁ * I1 𝒮₁)) := by rw [hc3]; ring
        _ ≤ 2 * (A * (C * Z) * (v3W n k p 𝒮₁ * I1 𝒮₁)) := by
            refine mul_le_mul_of_nonneg_right hc ?_
            exact mul_nonneg (mul_nonneg hA0.le hCZ) (mul_nonneg hw (hI10 _))
        _ = _ := by ring
    refine (Finset.sum_le_sum hsum).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_of_le_one_right (mul_nonneg (by linarith only [hA0])
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) ?_
    have hU : ∑ 𝒮₁ ∈ v3M n p, v3W n k p 𝒮₁ * I1 𝒮₁ = gnpExp n r (v3U n k p) := by
      have h2 : v3U n k p = fun G : SimpleGraph (Fin n) => ∑ 𝒮 ∈ v3M n p, v3W n k p 𝒮
          * (v3Ind (matchingEdges 𝒮) G / v3RP n k p G) := funext fun G => v3U_eq_sum n k p G
      rw [h2, gnpExp_finset_sum]
      exact Finset.sum_congr rfl fun 𝒮₁ _ => (gnpExp_mul_const _ _ _).symm
    rw [hU]
    have h3 := gnpExp_mono (n := n) hr0.le hr1.le (f := v3U n k p) (g := fun _ => (1 : ℝ))
      (v3U_le_one n k p)
    rwa [gnpExp_const] at h3
  -- size of `Λ`
  have hΛ : v3Lambda n k p p' = v3Lam p' θ ^ (n.choose 2) * A := rfl
  have hΛlo : Real.exp (θ * (p' * (n.choose 2 : ℝ)) - J0 - 4 * (h / 100)) ≤ v3Lambda n k p p' := by
    rw [hΛ, show v3Lam p' θ ^ (n.choose 2) = Real.exp ((n.choose 2 : ℝ) * Real.log (v3Lam p' θ)) by
      rw [Real.exp_natCast_mul, Real.exp_log hlam], hA, ← Real.exp_add, Real.exp_le_exp, hq1]
    have h1 := (abs_le.mp X.lin).1
    have h2 := (abs_le.mp X.force).2
    have hF0 : 0 ≤ F := Nat.cast_nonneg _
    have h3 : (v3q p' - v3q p) * F ≤ h / 100 :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hF0).trans X.frozen
    have h4 : 0 ≤ h := le_trans (by positivity) hg5
    linarith only [h1, h2, h3, h4]
  have hsmall : 2 * cap * (C * Z) ≤ v3Lambda n k p p' * (1 / v3L n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hΛlo (one_div_pos.mpr hL_pos).le)
    have h1 : Real.exp (-(2 * v3L n)) ≤ 1 / v3L n / 2 := by
      rw [div_div, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith only [Real.add_one_le_exp (2 * v3L n)])
    have hs : (n : ℝ) / (k : ℝ) ≤ 3 * (v3H p * v3L n) := by
      have h2 := (abs_le.mp R.k_facts.1).2
      have hH1 : (1 : ℝ) ≤ v3H p := le_trans (by norm_num) S.H_big
      have h3 : (1 : ℝ) ≤ v3H p * v3L n := by nlinarith only [hH1, hL1]
      linarith only [h2, S.s0_hi, h3]
    have hedge : θ * v3Cap n p p' ≤ θ * (p' * (n.choose 2 : ℝ)) + h / 1000 := by
      have h2 := T.edge
      have h3 : θ * v3Cap n p p' = θ * (p' * (n.choose 2 : ℝ))
          + 4 * Real.log (v3L n) * Real.sqrt (p * (n.choose 2 : ℝ)) * θ := by
        unfold v3Cap; ring
      rw [h3]
      linarith only [h2, hg6]
    have h4 : 0 ≤ h := le_trans (by positivity) hg5
    have h5 : cap * (C * Z) ≤ Real.exp (θ * (p' * (n.choose 2 : ℝ)) - J0 - 4 * (h / 100))
        * Real.exp (-(2 * v3L n)) := by
      rw [hcap, hC, hZ, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hedge, hs, hg3, hg4, hg5, h4]
    have h6 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos
      (θ * (p' * (n.choose 2 : ℝ)) - J0 - 4 * (h / 100))).le
    linarith only [h5, h6]
  have hΛ0 : 0 ≤ v3Lambda n k p p' := by
    rw [hΛ]; exact mul_nonneg (pow_nonneg hlam.le _) hA0.le
  calc cap * (v3Lam p' θ ^ (n.choose 2) * gnpExp n r _)
      ≤ cap * (v3Lam p' θ ^ (n.choose 2) * (2 * A * (C * Z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (pow_nonneg hlam.le _))
          (Real.exp_pos _).le
    _ = v3Lambda n k p p' * (2 * cap * (C * Z)) := by rw [hΛ]; ring
    _ ≤ v3Lambda n k p p' * (v3Lambda n k p p' * (1 / v3L n)) :=
        mul_le_mul_of_nonneg_left hsmall hΛ0
    _ = _ := by ring

/-- **Second moment (eq:v3-w2-moments, second part).** -/
theorem v3_second_moment {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p) (hf : V3Frozen n p p') :
    gnpExp n p' (fun G => v3Y n k p p' G ^ 2)
      ≤ v3Lambda n k p p' ^ 2 * (gnpExp n p (fun G => v3U n k p G ^ 2) + 21 / v3L n) := by
  have T := v3_tilt_facts R hf
  have hp1 : p' < 1 := by linarith only [T.p'_le]
  have hfar := v3_far_part R hf
  have hnear := v3_near_part R hf
  have hpt : ∀ G : SimpleGraph (Fin n), v3Y n k p p' G ^ 2
      ≤ Real.exp (2 * v3Theta n k p p' * (G.edgeFinset.card : ℝ))
        * (v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ => (1 - v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂) * v3I4 𝒮₁ f₁ 𝒮₂ f₂ G)
          / v3RP n k p G ^ 2)
      + v3Typ n p p' G * (Real.exp (2 * v3Theta n k p p' * (G.edgeFinset.card : ℝ))
        * (v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ => v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂ * v3I4 𝒮₁ f₁ 𝒮₂ f₂ G)
          / v3RP n k p G ^ 2)) := by
    intro G
    set P1 := v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ => (1 - v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂) * v3I4 𝒮₁ f₁ 𝒮₂ f₂ G)
      with hP1
    set P2 := v3Pair n k p (fun 𝒮₁ f₁ 𝒮₂ f₂ => v3Nu n k 𝒮₁ f₁ 𝒮₂ f₂ * v3I4 𝒮₁ f₁ 𝒮₂ f₂ G)
    set e2 := Real.exp (2 * v3Theta n k p p' * (G.edgeFinset.card : ℝ)) with he2
    have hP10 : 0 ≤ P1 := Finset.sum_nonneg fun 𝒮₁ _ => Finset.sum_nonneg fun f₁ _ =>
      Finset.sum_nonneg fun 𝒮₂ _ => Finset.sum_nonneg fun f₂ _ =>
        mul_nonneg (mul_nonneg (v3GW_nonneg _ _ _ _) (v3GW_nonneg _ _ _ _))
          (mul_nonneg (v3Nu_mem _ _ _ _).2 (v3I4_nonneg _ _ _ _ _))
    have hsq : v3Y n k p p' G ^ 2 = v3Typ n p p' G ^ 2 * (e2 * ((P1 + P2) / v3RP n k p G ^ 2)) := by
      have h1 := v3Xsum_sq n k p G
      have h2 : Real.exp (v3Theta n k p p' * (G.edgeFinset.card : ℝ)) ^ 2 = e2 := by
        rw [he2, ← Real.exp_nsmul, nsmul_eq_mul]; congr 1; push_cast; ring
      unfold v3Y
      rw [mul_pow, mul_pow, div_pow, h1, h2]
    have hT : v3Typ n p p' G ^ 2 = v3Typ n p p' G := by
      unfold v3Typ; split_ifs <;> norm_num
    have hT1 : v3Typ n p p' G ≤ 1 := by unfold v3Typ; split_ifs <;> norm_num
    rw [hsq, hT]
    have h3 : 0 ≤ e2 * (P1 / v3RP n k p G ^ 2) :=
      mul_nonneg (Real.exp_pos _).le (div_nonneg hP10 (sq_nonneg _))
    have h4 := mul_le_mul_of_nonneg_right hT1 h3
    have h5 : v3Typ n p p' G * (e2 * ((P1 + P2) / v3RP n k p G ^ 2))
        = v3Typ n p p' G * (e2 * (P1 / v3RP n k p G ^ 2))
          + v3Typ n p p' G * (e2 * (P2 / v3RP n k p G ^ 2)) := by ring
    rw [h5]
    linarith only [h4]
  have h1 := gnpExp_mono (n := n) T.p'_pos.le hp1.le hpt
  rw [gnpExp_add] at h1
  have h2 : 21 / v3L n = 20 / v3L n + 1 / v3L n := by ring
  rw [h2]
  linarith only [h1, hfar, hnear]

/-- **Existence above the centre.** With `𝔮_i = E_p[min(1, e^{-J₀ - h} ℜ_k)^i]` and
`ε = 10 / log L`: if `ε ≤ 𝔮₁`, then `(𝔮₁ - ε)² ≤ (𝔮₂ + ε) P_{p'}(χ(G) ≤ k)`. -/
theorem v3_twoLayer_lower {n k : ℕ} {p p' : ℝ} (R : V3Reg n k p) (hf : V3Frozen n p p')
    (hq : 10 / Real.log (v3L n) ≤ gnpExp n p (fun G => v3U n k p G ^ 1)) :
    (gnpExp n p (fun G => v3U n k p G ^ 1) - 10 / Real.log (v3L n)) ^ 2
      ≤ (gnpExp n p (fun G => v3U n k p G ^ 2) + 10 / Real.log (v3L n))
        * gnpProb n p' (fun G => G.chromaticNumber ≤ (k : ℕ∞)) := by
  have S := R.base.sizes
  have T := v3_tilt_facts R hf
  obtain ⟨hlogL, hlog100⟩ := v3_logL_small R.base
  have hL_pos := S.L_pos
  have hp0 := T.p'_pos.le
  have hp1 : p' < 1 := by linarith only [T.p'_le]
  have h1 := v3_first_moment R hf
  have h2 := v3_second_moment R hf
  set q1 := gnpExp n p (fun G => v3U n k p G ^ 1)
  set q2 := gnpExp n p (fun G => v3U n k p G ^ 2)
  set Λ := v3Lambda n k p p'
  have hdens1 := v3_tilted_density R hf (i := 1) zero_le_one (by norm_num)
  rw [one_mul] at hdens1
  have hΛ : 0 < Λ := mul_pos (pow_pos hdens1.1 _) (Real.exp_pos _)
  set ε := 10 / Real.log (v3L n) with hε
  have hε0 : 0 < 1 / Real.log (v3L n) := one_div_pos.mpr S.logL_pos
  have hε9 : 9 / Real.log (v3L n) = 9 * (1 / Real.log (v3L n)) := by ring
  have hε10 : ε = 10 * (1 / Real.log (v3L n)) := by rw [hε]; ring
  have hE1 : Λ * (q1 - ε) ≤ gnpExp n p' (v3Y n k p p') :=
    (mul_le_mul_of_nonneg_left (by rw [hε9, hε10]; linarith only [hε0]) hΛ.le).trans h1
  have hE2 : gnpExp n p' (fun G => v3Y n k p p' G ^ 2) ≤ Λ ^ 2 * (q2 + ε) := by
    refine h2.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ q2) (sq_nonneg _))
    rw [hε, div_le_div_iff₀ hL_pos S.logL_pos]
    linarith only [hlogL, hlog100]
  set P := gnpProb n p' (fun G => G.chromaticNumber ≤ (k : ℕ∞)) with hP
  have hP0 : 0 ≤ P := gnpProb_nonneg hp0 hp1.le _
  have hY2 : 0 ≤ gnpExp n p' (fun G => v3Y n k p p' G ^ 2) :=
    gnpExp_nonneg hp0 hp1.le fun G => sq_nonneg _
  have hmain : gnpExp n p' (v3Y n k p p') ^ 2 ≤ gnpExp n p' (fun G => v3Y n k p p' G ^ 2) * P := by
    rcases hY2.eq_or_lt with h0 | hpos
    · -- degenerate case: `E[Y²] = 0`
      have h3 := gnpCov_sq_le_var_mul_var (n := n) hp0 hp1.le (v3Y n k p p') (fun _ => (1 : ℝ))
      have h4 : gnpExp n p' (v3Y n k p p') ^ 2 ≤ gnpExp n p' (fun G => v3Y n k p p' G ^ 2) := by
        have h5 := gnpVar_nonneg (n := n) hp0 hp1.le (v3Y n k p p')
        unfold gnpVar at h5
        rw [gnpCov_eq_exp_mul_sub] at h5
        have h6 : (fun G : SimpleGraph (Fin n) => v3Y n k p p' G * v3Y n k p p' G)
            = fun G => v3Y n k p p' G ^ 2 := funext fun G => (sq _).symm
        rw [h6] at h5
        linarith only [h5]
      rw [← h0, zero_mul]
      rw [← h0] at h4
      exact h4
    · have h3 := gnpExp_paley_zygmund (n := n) hp0 hp1.le (v3Y n k p p') (v3Y_nonneg n k p p') hpos
      have h4 : gnpProb n p' (fun G => 0 < v3Y n k p p' G) ≤ P :=
        gnpProb_mono hp0 hp1.le fun G hG => chromaticNumber_le_of_v3Y_pos R G hG
      rw [div_le_iff₀ hpos] at h3
      calc _ ≤ gnpProb n p' (fun G => 0 < v3Y n k p p' G)
            * gnpExp n p' (fun G => v3Y n k p p' G ^ 2) := h3
        _ ≤ P * gnpExp n p' (fun G => v3Y n k p p' G ^ 2) := mul_le_mul_of_nonneg_right h4 hpos.le
        _ = _ := mul_comm _ _
  have hlhs : (Λ * (q1 - ε)) ^ 2 ≤ gnpExp n p' (v3Y n k p p') ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hΛ.le (by linarith only [hq])) hE1 2
  have hfin : Λ ^ 2 * (q1 - ε) ^ 2 ≤ Λ ^ 2 * ((q2 + ε) * P) := by
    calc Λ ^ 2 * (q1 - ε) ^ 2 = (Λ * (q1 - ε)) ^ 2 := by ring
      _ ≤ _ := hlhs.trans hmain
      _ ≤ Λ ^ 2 * (q2 + ε) * P := mul_le_mul_of_nonneg_right hE2 hP0
      _ = _ := by ring
  exact le_of_mul_le_mul_left hfin (pow_pos hΛ 2)

end ChiGnpE2E
