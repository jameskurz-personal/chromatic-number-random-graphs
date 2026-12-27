module

public import ChiGnpE2E.V3LargeSupplyPairs
public import ChiGnpE2E.V3LargeSupplyPlanted
public import ChiGnpE2E.V3LargeSupplyHistogram
public import ChiGnpE2E.V3LargeSupplyCells
public import ChiGnpE2E.V3LargeSupplyNear

/-!
# Large-Supply Regime: Tilted Second Moment and the Upper Colouring Test

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

For the rounded profile `b` with `m` top classes, tilt every colouring by `e^{-t I_a}`, `t = m / μ`,
and retain the event `V ≥ z`.  Peeling the common top classes gives the series `∑ R^j e^{2tj} / j!`,
`R = m² / μ`, which the tilt cancels exactly up to `1 + o(1)`.  Hence
`E[W_z²] ≤ (1 - Φ(z) + o(1)) (E W)²` (`139B` (21)), and Cauchy–Schwarz yields `v3ls_upper_test`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped BigOperators Classical

/-- Exact factorisation of the pair ratio after removing `B₀` common pairs. -/
theorem v3ls_pairRatio_peel {N M F B₀ C : ℕ} (hC : B₀ + C ≤ F) (hF : 2 * F ≤ N)
    (hM : M + F ≤ N) :
    v3PairRatio N M F F (B₀ + C)
      = v3PairRatio (N - B₀) M (F - B₀) (F - B₀) C
        * ((N.choose M : ℝ) / ((N - B₀).choose M : ℝ)) := by
  unfold v3PairRatio
  have h1 : N - (F + F - (B₀ + C)) = N - B₀ - (F - B₀ + (F - B₀) - C) := by omega
  have h2 : N - B₀ - (F - B₀) = N - F := by omega
  have h3 : ((N - B₀).choose M : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : M ≤ N - B₀)).ne'
  rw [h1, h2]
  field_simp

/-! ### Colour classes as clique families -/

/-- The set of colour classes of `σ`. -/
noncomputable def v3LSColourClasses {n k : ℕ} (σ : Fin n → Fin k) : Finset (Finset (Fin n)) :=
  Finset.univ.image (colorClassFinset σ)

theorem v3ls_classes_disj {n k : ℕ} (σ : Fin n → Fin k) :
    (v3LSColourClasses σ : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro C hC D hD hne
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC)
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hD)
  have hij : i ≠ j := fun h => hne (by rw [h])
  simp only [Function.onFun, id]
  rw [Finset.disjoint_left]
  intro w h1 h2
  simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hij (h1.symm.trans h2)

theorem v3ls_familyEdges_classes {n k : ℕ} (σ : Fin n → Fin k) :
    familyEdges (v3LSColourClasses σ) = monoEdges σ := by
  unfold familyEdges v3LSColourClasses monoEdges
  rw [Finset.image_biUnion]

theorem v3ls_familyEdges_union {n k : ℕ} (σ τ : Fin n → Fin k) :
    familyEdges (v3LSColourClasses σ ∪ v3LSColourClasses τ) = monoEdges σ ∪ monoEdges τ := by
  rw [← v3ls_familyEdges_classes σ, ← v3ls_familyEdges_classes τ]
  unfold familyEdges; rw [Finset.union_biUnion]

theorem v3ls_pair_single {n k a : ℕ} {b : Fin k → ℕ} (hb : ∀ i, b i ≤ a) {σ : Fin n → Fin k}
    (hσ : σ ∈ (mapsWithProfile b : Finset (Fin n → Fin k))) :
    V3LSPair a (v3LSColourClasses σ) ∅ where
  disj₁ := v3ls_classes_disj σ
  disj₂ := by simp
  cap₁ := by
    intro C hC
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hC
    exact (mem_mapsWithProfile_iff.mp hσ i).le.trans (hb i)
  cap₂ := by simp
  inter := by simp

theorem v3ls_class_inter_card {n k : ℕ} (σ τ : Fin n → Fin k) (i j : Fin k) :
    (colorClassFinset σ i ∩ colorClassFinset τ j).card = overlapMatrix σ τ i j := by
  unfold overlapMatrix colorClassFinset
  congr 1; ext w; simp

theorem v3ls_pair_two {n k a : ℕ} {b : Fin k → ℕ} (hb : ∀ i, b i ≤ a) {σ τ : Fin n → Fin k}
    (hσ : σ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)))
    (hτ : τ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)))
    (hcell : ∀ i j, (i, j) ∉ v3LSTopCells a σ τ → overlapMatrix σ τ i j ≤ 2) :
    V3LSPair a (v3LSColourClasses σ) (v3LSColourClasses τ) where
  disj₁ := v3ls_classes_disj σ
  disj₂ := v3ls_classes_disj τ
  cap₁ := (v3ls_pair_single hb hσ).cap₁
  cap₂ := (v3ls_pair_single hb hτ).cap₁
  inter := by
    intro C hC D hD hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hD
    rw [v3ls_class_inter_card]
    refine hcell i j fun h => hne ?_
    rw [mem_v3LSTopCells] at h
    have h1 := v3ls_topCell_class_eq ((mem_mapsWithProfile_iff.mp hσ i).le.trans (hb i))
      ((mem_mapsWithProfile_iff.mp hτ j).le.trans (hb j)) h
    ext w; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and]; exact h1 w

/-- Top classes of `σ`. -/
noncomputable def v3LSTopClasses {n k : ℕ} (a : ℕ) (σ : Fin n → Fin k) : Finset (Finset (Fin n)) :=
  (v3LSColourClasses σ).filter (fun K => K.card = a)

theorem v3ls_classes_injOn {n k a : ℕ} (ha : 0 < a) {b : Fin k → ℕ} {σ : Fin n → Fin k}
    (hσ : σ ∈ (mapsWithProfile b : Finset (Fin n → Fin k))) {i j : Fin k} (hi : b i = a)
    (h : colorClassFinset σ i = colorClassFinset σ j) : i = j := by
  have h1 : 0 < (colorClassFinset σ i).card := by rw [mem_mapsWithProfile_iff.mp hσ, hi]; exact ha
  obtain ⟨w, hw⟩ := Finset.card_pos.mp h1
  have hw' := h ▸ hw
  simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
  exact hw.symm.trans hw'

theorem v3ls_topClasses_card {n k a : ℕ} (ha : 0 < a) {b : Fin k → ℕ} {σ : Fin n → Fin k}
    (hσ : σ ∈ (mapsWithProfile b : Finset (Fin n → Fin k))) :
    (v3LSTopClasses a σ).card = (Finset.univ.filter (fun i : Fin k => b i = a)).card := by
  have hσb := mem_mapsWithProfile_iff.mp hσ
  symm
  refine Finset.card_bij (fun i _ => colorClassFinset σ i) ?_ ?_ ?_
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
    rw [hσb]; exact (Finset.mem_filter.mp hi).2
  · intro i hi j _ h
    exact v3ls_classes_injOn ha hσ (Finset.mem_filter.mp hi).2 h
  · intro C hC
    obtain ⟨hC1, hC2⟩ := Finset.mem_filter.mp hC
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hC1
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hσb]; exact hC2⟩, rfl⟩

/-- Common top classes are counted by the top cells. -/
theorem v3ls_topClasses_inter {n k a : ℕ} (ha : 0 < a) {b : Fin k → ℕ} (hb : ∀ i, b i ≤ a)
    {σ τ : Fin n → Fin k}
    (hσ : σ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)))
    (hτ : τ ∈ (mapsWithProfile b : Finset (Fin n → Fin k))) :
    (v3LSTopClasses a σ ∩ v3LSTopClasses a τ).card = (v3LSTopCells a σ τ).card := by
  have hσb := mem_mapsWithProfile_iff.mp hσ
  have hτb := mem_mapsWithProfile_iff.mp hτ
  have hkey : ∀ i j, (i, j) ∈ v3LSTopCells a σ τ →
      colorClassFinset σ i = colorClassFinset τ j ∧ b i = a ∧ b j = a := by
    intro i j h
    rw [mem_v3LSTopCells] at h
    have h1 := v3ls_topCell_class_eq ((hσb i).le.trans (hb i)) ((hτb j).le.trans (hb j)) h
    have h2 : colorClassFinset σ i = colorClassFinset τ j := by
      ext w; simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and]; exact h1 w
    have h3 : (colorClassFinset σ i).card = a := by
      rw [← v3ls_class_inter_card, ← h2, Finset.inter_self] at h; exact h
    exact ⟨h2, by rw [← hσb]; exact h3, by rw [← hτb, ← h2]; exact h3⟩
  symm
  refine Finset.card_bij (fun x _ => colorClassFinset σ x.1) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hx
    obtain ⟨h1, h2, h3⟩ := hkey i j hx
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩,
      Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [hσb]; exact h2
    · simp only; rw [h1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    · simp only; rw [hσb]; exact h2
  · rintro ⟨i, j⟩ hx ⟨i', j'⟩ hx' h
    obtain ⟨h1, h2, h3⟩ := hkey i j hx
    obtain ⟨h1', h2', h3'⟩ := hkey i' j' hx'
    have e1 := v3ls_classes_injOn ha hσ h2 h
    have e2 := v3ls_classes_injOn ha hτ h3 (h1.symm.trans (h.trans h1'))
    rw [e1, e2]
  · intro C hC
    obtain ⟨hC1, hC2⟩ := Finset.mem_inter.mp hC
    obtain ⟨hC1a, hC1b⟩ := Finset.mem_filter.mp hC1
    obtain ⟨hC2a, -⟩ := Finset.mem_filter.mp hC2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hC1a
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hC2a
    refine ⟨(i, j), ?_, rfl⟩
    rw [mem_v3LSTopCells, ← v3ls_class_inter_card, hj, Finset.inter_self]; exact hC1b

theorem v3ls_top_union_card {n k a : ℕ} (ha : 0 < a) {b : Fin k → ℕ} (hb : ∀ i, b i ≤ a)
    {σ τ : Fin n → Fin k}
    (hσ : σ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)))
    (hτ : τ ∈ (mapsWithProfile b : Finset (Fin n → Fin k))) :
    (((v3LSColourClasses σ ∪ v3LSColourClasses τ).filter (fun K => K.card = a)).card : ℝ)
      = 2 * ((Finset.univ.filter (fun i : Fin k => b i = a)).card : ℝ)
        - ((v3LSTopCells a σ τ).card : ℝ) := by
  have h1 := Finset.card_union_add_card_inter (v3LSTopClasses a σ) (v3LSTopClasses a τ)
  rw [v3ls_topClasses_card ha hσ, v3ls_topClasses_card ha hτ, v3ls_topClasses_inter ha hb hσ hτ] at h1
  rw [Finset.filter_union]
  have h2 : (((v3LSTopClasses a σ ∪ v3LSTopClasses a τ).card + (v3LSTopCells a σ τ).card : ℕ) : ℝ)
      = (((Finset.univ.filter (fun i : Fin k => b i = a)).card
          + (Finset.univ.filter (fun i : Fin k => b i = a)).card : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  unfold v3LSTopClasses at h2
  linarith

/-! ### Avoidance probabilities -/

theorem v3ls_gnmProb_disjoint {n M : ℕ} {F : Finset (Sym2 (Fin n))} :
    gnmProb n M (fun G => Disjoint G.edgeFinset F)
      = fixedCardProb (edgePairs n) M (fun E => Disjoint E F) := by
  rw [← fixedCardProb_edgePairs_eq_gnmProb]
  refine fixedCardProb_congr _ _ fun T hT => ?_
  rw [edgeFinset_graphOfFinset (Finset.mem_powersetCard.mp hT).1]

theorem v3ls_card_mono {n k : ℕ} {b : Fin k → ℕ} {σ : Fin n → Fin k}
    (hσ : σ ∈ (mapsWithProfile b : Finset (Fin n → Fin k))) :
    (monoEdges σ).card = v3LSEdges b := by
  rw [card_monoEdges]; unfold v3LSEdges
  exact Finset.sum_congr rfl fun i _ => by rw [mem_mapsWithProfile_iff.mp hσ]

theorem v3ls_prob_single {n k M : ℕ} {b : Fin k → ℕ} {σ : Fin n → Fin k}
    (hσ : σ ∈ (mapsWithProfile b : Finset (Fin n → Fin k))) :
    gnmProb n M (fun G => Disjoint G.edgeFinset (monoEdges σ))
      = ((n.choose 2 - v3LSEdges b).choose M : ℝ) / ((n.choose 2).choose M : ℝ) := by
  rw [v3ls_gnmProb_disjoint, fixedCardProb_disjoint_eq _ _ (monoEdges_subset_edgePairs σ),
    card_edgePairs, v3ls_card_mono hσ]

theorem v3ls_prob_pair {n k M : ℕ} {b : Fin k → ℕ} {σ τ : Fin n → Fin k}
    (hσ : σ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)))
    (hτ : τ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)))
    (hpos : 0 < ((n.choose 2 - v3LSEdges b).choose M : ℝ) / ((n.choose 2).choose M : ℝ)) :
    gnmProb n M (fun G => Disjoint G.edgeFinset (monoEdges σ ∪ monoEdges τ))
      = v3PairRatio (n.choose 2) M (v3LSEdges b) (v3LSEdges b) (overlapBadEdges σ τ)
        * (((n.choose 2 - v3LSEdges b).choose M : ℝ) / ((n.choose 2).choose M : ℝ)) ^ 2 := by
  have h := v3PairRatio_eq_fixedCardProb (edgePairs n) (monoEdges σ) (monoEdges τ)
    (monoEdges_subset_edgePairs σ) (monoEdges_subset_edgePairs τ) M
  rw [← v3ls_gnmProb_disjoint, ← v3ls_gnmProb_disjoint, ← v3ls_gnmProb_disjoint,
    v3ls_prob_single hσ, v3ls_prob_single hτ, card_edgePairs, v3ls_card_mono hσ,
    v3ls_card_mono hτ, card_monoEdges_inter_eq_overlapBadEdges] at h
  rw [← h, sq, div_mul_cancel₀ _ (mul_pos hpos hpos).ne']

/-- Elementary size facts for a profile in the regime. -/
theorem v3ls_profile_sizes {n M k : ℕ} {p L₀ ε' : ℝ} {b : Fin k → ℕ} (hL₀ : (10 ^ 6 : ℝ) ≤ L₀)
    (h : V3LSHyp n p L₀) (hM : V3LSTyp n M p) (hP : V3LSProfile ε' n p k b) :
    2 * v3LSEdges b ≤ n.choose 2 ∧ M + v3LSEdges b ≤ n.choose 2 ∧ v3LSM2 n p ≤ v3ACut n p
      ∧ (v3LSEdges b : ℝ) ≤ 2 * n * (v3L n) ^ 2 ∧ 0 < v3ACut n p := by
  have hb := h.bounds hL₀
  obtain ⟨hn1, hL, hp0, hp5, hpl, hph, hμ, hμn⟩ := h.basic hL₀
  obtain ⟨hN1, hN2, hdev, h2M, hMN, hqM⟩ := v3ls_typ_density hL₀ h hM
  have hLpos : 0 < v3L n := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hF : (v3LSEdges b : ℝ) ≤ 2 * n * (v3L n) ^ 2 := by
    have h1 := (abs_le.mp hP.edges_close).2
    have h2 : (n : ℝ) * v3S0 n p ≤ n * (2 * (v3L n) ^ 2) :=
      mul_le_mul_of_nonneg_left hb.s0_range_hi hnpos.le
    have h3 : (1 : ℝ) ≤ (v3L n) ^ 2 := one_le_pow₀ (by linarith)
    have h4 : (n : ℝ) * 1 ≤ n * (v3L n) ^ 2 := mul_le_mul_of_nonneg_left h3 hnpos.le
    linarith
  have hnL : 100 * (v3L n) ^ 2 ≤ n := by
    have h1 := Real.sum_le_exp_of_nonneg hLpos.le 4
    rw [v3ls_exp_L hLpos] at h1
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1
    nlinarith only [h1, hL, sq_nonneg (v3L n), mul_nonneg (sq_nonneg (v3L n)) (sub_nonneg.mpr hL)]
  have h2F : 2 * v3LSEdges b ≤ n.choose 2 := by
    have : ((2 * v3LSEdges b : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by
      push_cast; nlinarith only [hF, hnL, hN1, hnpos]
    exact_mod_cast this
  refine ⟨h2F, by omega, ?_, hF, by have := hb.a_nat_lo; omega⟩
  refine Nat.ceil_le.mpr ?_
  have h1 := hb.a_lo
  have h2 := hb.H_lo
  have h3 : (0 : ℝ) ≤ v3S0 n p := le_trans (by positivity) hb.s0_range_lo
  have h4 : (10 : ℝ) ≤ v3L n / (401 / 100) := by rw [le_div_iff₀ (by norm_num)]; linarith
  linarith

/-- **Per-fibre pair sums.** The colourings `τ` whose common top cells with `σ` are exactly `G`
contribute at most `(1 + o(1)) μ^{-|G|}` when every other cell is light, and `o(1) μ^{-|G|}` when
some other cell is heavy and the pair is not near-equal. -/
theorem v3ls_fiber_sums {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n M k : ℕ) (p ε' : ℝ) (b : Fin k → ℕ),
      V3LSHyp n p L₀ → V3LSTyp n M p → |(k : ℝ) - v3ZCenter n p| ≤ (v3L n) ^ 60 →
      V3LSProfile ε' n p k b →
      ∀ σ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)), ∀ G : Finset (Fin k × Fin k),
        (∑ τ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)).filter (fun τ =>
              v3LSTopCells (v3ACut n p) σ τ = G ∧ ∀ i j, (i, j) ∉ G → overlapMatrix σ τ i j ≤ 2),
            v3PairRatio (n.choose 2) M (v3LSEdges b) (v3LSEdges b) (overlapBadEdges σ τ))
          ≤ Real.exp ε * ((v3LSMu n p) ^ G.card)⁻¹
              * ((mapsWithProfile b : Finset (Fin n → Fin k)).card : ℝ)
        ∧ (∑ τ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)).filter (fun τ =>
              v3LSTopCells (v3ACut n p) σ τ = G ∧ (¬ ∀ i j, (i, j) ∉ G → overlapMatrix σ τ i j ≤ 2)
                ∧ (v3LargeMass (v3LSM2 n p) σ τ : ℝ) ≤ (1 - Real.exp (-100)) * (n : ℝ)),
            v3PairRatio (n.choose 2) M (v3LSEdges b) (v3LSEdges b) (overlapBadEdges σ τ))
          ≤ ε * ((v3LSMu n p) ^ G.card)⁻¹
              * ((mapsWithProfile b : Finset (Fin n → Fin k)).card : ℝ) := by
  set ε₁ := min (ε / 4) 1
  have hε₁ : 0 < ε₁ := lt_min (by positivity) one_pos
  have hε₁4 : ε₁ ≤ ε / 4 := min_le_left _ _
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  obtain ⟨L₁, hL₁, H₁⟩ := v3ls_peel_coeff hε₁
  obtain ⟨L₂, hL₂, H₂⟩ := v3ls_residual_avg hε₁
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun n M k p ε' b h hM hk hP σ hσ G => ?_⟩
  have h1 := h.mono (le_max_left L₁ L₂)
  have h2 := h.mono (le_max_right L₁ L₂)
  obtain ⟨h2F, hMF, hm2, hFle, ha0⟩ := v3ls_profile_sizes hL₁ h1 hM hP
  have hμ : 0 < v3LSMu n p := (h1.basic hL₁).2.2.2.2.2.2.1
  set a := v3ACut n p
  set N := n.choose 2
  set F := v3LSEdges b
  set Ω : Finset (Fin n → Fin k) := mapsWithProfile b
  by_cases hex : ∃ τ₀ ∈ Ω, v3LSTopCells a σ τ₀ = G
  swap
  · constructor
    · rw [Finset.sum_eq_zero fun τ hτ => absurd
        ⟨τ, (Finset.mem_filter.mp hτ).1, (Finset.mem_filter.mp hτ).2.1⟩ hex]
      positivity
    · rw [Finset.sum_eq_zero fun τ hτ => absurd
        ⟨τ, (Finset.mem_filter.mp hτ).1, (Finset.mem_filter.mp hτ).2.1⟩ hex]
      positivity
  obtain ⟨τ₀, hτ₀, hG₀⟩ := hex
  obtain ⟨hJ₁, hJ₂, hc₁, hc₂, v, hv, ι, hι, hσ', hτ', hinj⟩ := v3ls_peel ha0 hP.le_cap hσ hτ₀ hG₀
  set J₁ := G.image Prod.fst
  set J₂ := G.image Prod.snd
  set σ' : Fin v → Fin k := fun x => σ (ι x)
  set τ' : Fin v → Fin k := fun x => τ₀ (ι x)
  set B := a.choose 2
  set j := G.card
  have hjtop : (j : ℝ) ≤ (v3LSTop n p b : ℝ) := by
    have : j ≤ v3LSTop n p b := by
      rw [← hc₁]; unfold v3LSTop
      exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ₁ i hi⟩
    exact_mod_cast this
  have hcoef := H₁ n M j v p h1 hM (hjtop.trans hP.top_le) hv
  have havg := H₂ n M k p ε' b h2 hM hk hP J₁ J₂ hJ₁ hJ₂ (hc₁.trans hc₂.symm) v
    (by rw [hc₁]; exact hv) σ' τ' hσ' (hτ' τ₀ hτ₀ hG₀).1
  simp only at havg
  rw [hc₁] at havg
  set b' : Fin k → ℕ := fun i => if i ∈ J₂ then 0 else b i
  have hτ'mem : τ' ∈ (mapsWithProfile b' : Finset (Fin v → Fin k)) :=
    mem_mapsWithProfile_iff.mpr (hτ' τ₀ hτ₀ hG₀).1
  set ρ := (N.choose M : ℝ) / ((N - j * B).choose M : ℝ)
  have hρ : 0 ≤ ρ := by positivity
  set Ω' : Finset (Fin v → Fin k) := mapsWithProfile b'
  -- cardinalities
  have hcard : (Ω'.card : ℝ) = (v.factorial : ℝ) * (a.factorial : ℝ) ^ j / (n.factorial : ℝ) * Ω.card := by
    have e1 : Ω.card * ∏ c, (b c).factorial = n.factorial := by
      have := card_maps_with_profile_mul_prod_factorial (n := n) b hP.sum_eq
      simpa only [Ω, mapsWithProfile] using this
    have hsum' : ∑ c, b' c = v := by
      have := sum_card_colorClassFinset τ'
      rw [← this]; exact Finset.sum_congr rfl fun i _ => ((hτ' τ₀ hτ₀ hG₀).1 i).symm
    have e2 : Ω'.card * ∏ c, (b' c).factorial = v.factorial := by
      have := card_maps_with_profile_mul_prod_factorial (n := v) b' hsum'
      simpa only [Ω', mapsWithProfile] using this
    have e3 : (∏ c, (b' c).factorial) * a.factorial ^ j = ∏ c, (b c).factorial := by
      have e4 : a.factorial ^ j = ∏ c, (if c ∈ J₂ then a.factorial else 1) := by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hc₂]
      rw [e4, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun c _ => ?_
      simp only [b']
      split_ifs with hc
      · rw [hJ₂ c hc]; simp
      · simp
    have hp0 : (0 : ℝ) < ∏ c, ((b' c).factorial : ℝ) := by positivity
    have e1' : (Ω.card : ℝ) * ((∏ c, ((b' c).factorial : ℝ)) * (a.factorial : ℝ) ^ j) = n.factorial := by
      rw [← e3] at e1; exact_mod_cast e1
    have e2' : (Ω'.card : ℝ) * ∏ c, ((b' c).factorial : ℝ) = v.factorial := by exact_mod_cast e2
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff hn, ← e2', ← e1']; ring
  -- the generic fibre bound
  have key : ∀ (Q : (Fin n → Fin k) → Prop) (Q' : (Fin v → Fin k) → Prop) (A : ℝ),
      (∀ τ ∈ Ω, v3LSTopCells a σ τ = G → Q τ → Q' (fun x => τ (ι x))) →
      (∑ π : Equiv.Perm (Fin v), if Q' (fun w => τ' (π w)) then
          v3PairRatio (N - j * B) M (F - j * B) (F - j * B) (overlapBadEdges σ' (fun w => τ' (π w)))
          else 0) / (v.factorial : ℝ) ≤ A →
      ∑ τ ∈ Ω.filter (fun τ => v3LSTopCells a σ τ = G ∧ Q τ),
          v3PairRatio N M F F (overlapBadEdges σ τ)
        ≤ Real.exp ε₁ * ((v3LSMu n p) ^ j)⁻¹ * (Ω.card : ℝ) * A := by
    intro Q Q' A hQ hA
    set Φ : (Fin v → Fin k) → ℝ := fun τ'' => if Q' τ'' then
      v3PairRatio (N - j * B) M (F - j * B) (F - j * B) (overlapBadEdges σ' τ'') else 0
    have hΦ : ∀ τ'', 0 ≤ Φ τ'' := fun τ'' => by
      simp only [Φ]; split_ifs; exacts [v3PairRatio_nonneg _ _ _ _ _, le_rfl]
    have hav := avg_mapsWithProfile_eq_avg_perm b' τ' hτ'mem Φ
    have hΩ'pos : (0 : ℝ) < (Ω'.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨τ', hτ'mem⟩
    have hsumΦ : ∑ τ'' ∈ Ω', Φ τ'' ≤ Ω'.card * A := by
      have : (∑ τ'' ∈ Ω', Φ τ'') / (Ω'.card : ℝ) ≤ A := hav.le.trans hA
      rw [div_le_iff₀ hΩ'pos] at this; linarith
    have hA0 : 0 ≤ A := le_trans (div_nonneg (Finset.sum_nonneg fun π _ => hΦ _) (Nat.cast_nonneg _)) hA
    calc ∑ τ ∈ Ω.filter (fun τ => v3LSTopCells a σ τ = G ∧ Q τ),
          v3PairRatio N M F F (overlapBadEdges σ τ)
        = ∑ τ ∈ Ω.filter (fun τ => v3LSTopCells a σ τ = G ∧ Q τ), ρ * Φ (fun x => τ (ι x)) := by
          refine Finset.sum_congr rfl fun τ hτ => ?_
          obtain ⟨hτ1, hτ2, hτ3⟩ := Finset.mem_filter.mp hτ
          obtain ⟨g1, g2, g3, g4⟩ := hτ' τ hτ1 hτ2
          have hbad := v3ls_badEdges_peel g2 g4
          have hle : overlapBadEdges σ τ ≤ F := by
            rw [← card_monoEdges_inter_eq_overlapBadEdges]
            exact (Finset.card_le_card Finset.inter_subset_left).trans (v3ls_card_mono hσ).le
          simp only [Φ]
          rw [ite_eq_left (hQ τ hτ1 hτ2 hτ3), hbad, v3ls_pairRatio_peel (hbad ▸ hle) h2F hMF, mul_comm]
      _ = ρ * ∑ τ ∈ Ω.filter (fun τ => v3LSTopCells a σ τ = G ∧ Q τ), Φ (fun x => τ (ι x)) := by
          rw [Finset.mul_sum]
      _ = ρ * ∑ τ'' ∈ (Ω.filter (fun τ => v3LSTopCells a σ τ = G ∧ Q τ)).image
            (fun τ x => τ (ι x)), Φ τ'' := by
          rw [Finset.sum_image]
          intro τ₁ ht1 τ₂ ht2 heq
          obtain ⟨x1, x2, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht1)
          obtain ⟨y1, y2, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht2)
          exact hinj τ₁ x1 τ₂ y1 x2 y2 heq
      _ ≤ ρ * ∑ τ'' ∈ Ω', Φ τ'' := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
            fun _ _ _ => hΦ _) hρ
          intro τ'' hτ''
          obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hτ''
          obtain ⟨x1, x2, -⟩ := Finset.mem_filter.mp hτ
          exact mem_mapsWithProfile_iff.mpr (hτ' τ x1 x2).1
      _ ≤ ρ * (Ω'.card * A) := mul_le_mul_of_nonneg_left hsumΦ hρ
      _ = ((v.factorial : ℝ) * (a.factorial : ℝ) ^ j / (n.factorial : ℝ) * ρ) * Ω.card * A := by
          rw [hcard]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef ?_) hA0
          exact Nat.cast_nonneg _
  have hC0 : 0 ≤ ((v3LSMu n p) ^ j)⁻¹ * (Ω.card : ℝ) := by positivity
  have K1 := key (fun τ => ∀ i j, (i, j) ∉ G → overlapMatrix σ τ i j ≤ 2)
    (fun τ'' => ∀ i j, overlapMatrix σ' τ'' i j ≤ 2) (1 + ε₁) (by
      intro τ hτ1 hτ2 hQ i j
      obtain ⟨g1, g2, g3, g4⟩ := hτ' τ hτ1 hτ2
      by_cases hij : (i, j) ∈ G
      · rw [g4 i j hij]; norm_num
      · have := hQ i j hij
        rw [g2 i j, ite_eq_right hij, zero_add] at this; exact this) (by convert havg.1)
  have K2 := key (fun τ => (¬ ∀ i j, (i, j) ∉ G → overlapMatrix σ τ i j ≤ 2)
        ∧ (v3LargeMass (v3LSM2 n p) σ τ : ℝ) ≤ (1 - Real.exp (-100)) * (n : ℝ))
      (fun τ'' => (¬ ∀ i j, overlapMatrix σ' τ'' i j ≤ 2)
        ∧ (∀ i j, overlapMatrix σ' τ'' i j ≠ a)
        ∧ (v3LargeMass (v3LSM2 n p) σ' τ'' : ℝ) ≤ (1 - Real.exp (-100)) * (v : ℝ)) ε₁ (by
      rintro τ hτ1 hτ2 ⟨hQ1, hQ2⟩
      obtain ⟨g1, g2, g3, g4⟩ := hτ' τ hτ1 hτ2
      refine ⟨fun hall => hQ1 fun i j hij => ?_, g3, ?_⟩
      · rw [g2 i j, ite_eq_right hij, zero_add]; exact hall i j
      · have e1 := v3ls_cellSum_peel (fun x => if v3LSM2 n p ≤ x then x else 0) (by simp) g2 g4
        simp only [ite_eq_left hm2] at e1
        have e2 : (v3LargeMass (v3LSM2 n p) σ τ : ℝ)
            = (j : ℝ) * a + (v3LargeMass (v3LSM2 n p) σ' (fun x => τ (ι x)) : ℝ) := by
          unfold v3LargeMass; exact_mod_cast e1
        have e3 : (n : ℝ) = v + (j : ℝ) * a := by exact_mod_cast hv.symm
        have e4 : 0 ≤ Real.exp (-100) * ((j : ℝ) * a) := by positivity
        rw [e2, e3] at hQ2
        linarith) (by convert havg.2)
  constructor
  · refine le_trans (le_of_eq (Finset.sum_congr (by ext τ; simp only [Finset.mem_filter])
      fun _ _ => rfl)) (K1.trans ?_)
    have e1 : Real.exp ε₁ * (1 + ε₁) ≤ Real.exp ε := by
      calc Real.exp ε₁ * (1 + ε₁) ≤ Real.exp ε₁ * Real.exp ε₁ := by
            gcongr; linarith [Real.add_one_le_exp ε₁]
        _ = Real.exp (ε₁ + ε₁) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    calc _ = (Real.exp ε₁ * (1 + ε₁)) * (((v3LSMu n p) ^ j)⁻¹ * (Ω.card : ℝ)) := by ring
      _ ≤ Real.exp ε * (((v3LSMu n p) ^ j)⁻¹ * (Ω.card : ℝ)) := by gcongr
      _ = _ := by ring
  · refine le_trans (le_of_eq (Finset.sum_congr (by ext τ; simp only [Finset.mem_filter])
      fun _ _ => rfl)) (K2.trans ?_)
    have e1 : Real.exp ε₁ * ε₁ ≤ ε := by
      have : Real.exp ε₁ ≤ 3 :=
        (Real.exp_le_exp.mpr hε₁1).trans (by linarith [Real.exp_one_lt_d9])
      nlinarith
    calc _ = (Real.exp ε₁ * ε₁) * (((v3LSMu n p) ^ j)⁻¹ * (Ω.card : ℝ)) := by ring
      _ ≤ ε * (((v3LSMu n p) ^ j)⁻¹ * (Ω.card : ℝ)) := by gcongr
      _ = _ := by ring

/-- Numerical facts about the tilt `t = m / μ` and `R = m² / μ`. -/
theorem v3ls_tilt_numbers {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n : ℕ) (p m : ℝ), V3LSHyp n p L₀ → 0 ≤ m →
      m ≤ 10 ^ 10 * Real.sqrt (n : ℝ) / ((v3L n) ^ 2 * Real.sqrt (v3L n)) →
      let μ := v3LSMu n p
      let t := m / μ
      let R := m ^ 2 / μ
      0 ≤ t ∧ t ≤ δ ∧ 0 ≤ R ∧ 4 * t * R ≤ δ ∧ 8 * R + 1 / δ ≤ (v3L n) ^ 60
        ∧ 2 * t ≤ (v3L n) ^ 59 / Real.sqrt n ∧ (v3L n) ^ 60 + 2 * R ≤ Real.sqrt μ / v3L n
        ∧ 1 / Real.sqrt μ ≤ δ ∧ 2 * m ≤ n := by
  obtain ⟨X₁, hX₁⟩ := v3ls_poly_le_exp (10 ^ 40) 100 (c := 1 / 2) (ε := min δ 1) (by norm_num)
    (lt_min hδ one_pos)
  refine ⟨max (max (10 ^ 6) X₁) (1 / δ), (le_max_left _ _).trans (le_max_left _ _),
    fun n p m h hm0 hm => ?_⟩
  have hL₀ : (10 ^ 6 : ℝ) ≤ max (max (10 ^ 6) X₁) (1 / δ) := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨hn1, hL, hp0, hp5, hpl, hph, hμ, hμn⟩ := h.basic hL₀
  have hLX : X₁ ≤ v3L n := ((le_max_right _ _).trans (le_max_left _ _)).trans h.L_ge
  have hLδ : 1 / δ ≤ v3L n := (le_max_right _ _).trans h.L_ge
  have hpoly := hX₁ _ hLX
  have hmu := h.mu_lo
  have hLpos : 0 < v3L n := by linarith
  have hs : Real.exp (1 / 2 * v3L n) = Real.sqrt n := by rw [v3ls_sqrt_n hLpos]; congr 1; ring
  rw [hs] at hpoly
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hnpos.le
  have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  change (n : ℝ) / (v3L n) ^ 50 < v3LSMu n p at hmu
  intro μ t R
  change _ < μ at hmu
  change 0 < μ at hμ
  generalize v3L n = L at *
  generalize Real.sqrt (n : ℝ) = s at *
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL
  have hsL1 : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; exact hL1
  have hL9 : (10 : ℝ) ^ 54 ≤ L ^ 9 := by
    calc (10 : ℝ) ^ 54 = (10 ^ 6) ^ 9 := by norm_num
      _ ≤ L ^ 9 := pow_le_pow_left₀ (by norm_num) hL 9
  have hms : m ≤ 10 ^ 10 * s := by
    refine hm.trans (div_le_self (by positivity) ?_)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) hsL1
  have hμ' : n < μ * L ^ 50 := (div_lt_iff₀ (by positivity)).mp hmu
  -- `t ≤ 10^10 L^50 / s`
  have ht0 : 0 ≤ t := by positivity
  have hts : t * s ≤ 10 ^ 10 * L ^ 50 := by
    have h1 : t * μ = m := div_mul_cancel₀ _ hμ.ne'
    have h2 : t * s * μ ≤ 10 ^ 10 * L ^ 50 * μ := by
      calc t * s * μ = m * s := by rw [← h1]; ring
        _ ≤ 10 ^ 10 * s * s := mul_le_mul_of_nonneg_right hms hspos.le
        _ = 10 ^ 10 * n := by rw [← hs2]; ring
        _ ≤ 10 ^ 10 * (μ * L ^ 50) := mul_le_mul_of_nonneg_left hμ'.le (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 hμ
  have hR0 : 0 ≤ R := by positivity
  have hRL : R ≤ 10 ^ 20 * L ^ 50 := by
    change m ^ 2 / μ ≤ _
    rw [div_le_iff₀ hμ]
    calc m ^ 2 ≤ (10 ^ 10 * s) ^ 2 := pow_le_pow_left₀ hm0 hms 2
      _ = 10 ^ 20 * n := by rw [mul_pow, hs2]; ring
      _ ≤ 10 ^ 20 * (μ * L ^ 50) := mul_le_mul_of_nonneg_left hμ'.le (by positivity)
      _ = _ := by ring
  have hmin1 : min δ 1 * s ≤ δ * s := mul_le_mul_of_nonneg_right (min_le_left _ _) hspos.le
  have hmin2 : min δ 1 * s ≤ s := by
    have := mul_le_mul_of_nonneg_right (min_le_right δ 1) hspos.le; linarith
  have hpow : ∀ a b : ℕ, a ≤ b → L ^ a ≤ L ^ b := fun a b hab => pow_le_pow_right₀ hL1 hab
  have hLp : ∀ a : ℕ, 0 < L ^ a := fun a => pow_pos hLpos a
  have hδs : 10 ^ 40 * L ^ 100 ≤ δ * s := hpoly.trans hmin1
  have hss : 10 ^ 40 * L ^ 100 ≤ s := hpoly.trans hmin2
  refine ⟨ht0, ?_, hR0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : t * s ≤ δ * s := hts.trans (le_trans (by
      have := hpow 50 100 (by norm_num); have := hLp 50; norm_num; linarith) hδs)
    exact le_of_mul_le_mul_right h1 hspos
  · have h1 : 4 * t * R * s ≤ δ * s := by
      calc 4 * t * R * s = 4 * (t * s) * R := by ring
        _ ≤ 4 * (10 ^ 10 * L ^ 50) * (10 ^ 20 * L ^ 50) := by gcongr
        _ = 4 * 10 ^ 30 * L ^ 100 := by ring
        _ ≤ 10 ^ 40 * L ^ 100 := mul_le_mul_of_nonneg_right (by norm_num) (hLp 100).le
        _ ≤ _ := hδs
    exact le_of_mul_le_mul_right h1 hspos
  · have h1 : L ^ 60 = L ^ 9 * L * L ^ 50 := by ring
    have h2 : L ≤ L * L ^ 50 := le_mul_of_one_le_right hLpos.le (one_le_pow₀ hL1)
    have h3 : 10 ^ 54 * (L * L ^ 50) ≤ L ^ 60 := by
      rw [h1, mul_assoc]; exact mul_le_mul_of_nonneg_right hL9 (by positivity)
    have h4 : L ^ 50 ≤ L * L ^ 50 := le_mul_of_one_le_left (hLp 50).le hL1
    have h5 : 0 < L * L ^ 50 := by positivity
    norm_num at h3 hRL
    linarith
  · rw [le_div_iff₀ hspos]
    have h1 : L ^ 59 = L ^ 9 * L ^ 50 := by ring
    have h3 : 10 ^ 54 * L ^ 50 ≤ L ^ 59 := by
      rw [h1]; exact mul_le_mul_of_nonneg_right hL9 (hLp 50).le
    have h5 := hLp 50
    norm_num at h3 hts
    linarith
  · have h0 : s / L ^ 25 ≤ Real.sqrt μ := by
      rw [Real.le_sqrt (by positivity) hμ.le, div_pow, hs2, ← pow_mul]; exact hmu.le
    rw [le_div_iff₀ hLpos]
    refine le_trans ?_ h0
    rw [le_div_iff₀ (hLp 25)]
    calc (L ^ 60 + 2 * R) * L * L ^ 25 ≤ (L ^ 60 + 2 * (10 ^ 20 * L ^ 50)) * L * L ^ 25 := by gcongr
      _ = L ^ 86 + 2 * 10 ^ 20 * L ^ 76 := by ring
      _ ≤ L ^ 100 + 2 * 10 ^ 20 * L ^ 100 :=
          add_le_add (hpow _ _ (by norm_num)) (mul_le_mul_of_nonneg_left (hpow _ _ (by norm_num)) (by norm_num))
      _ = (1 + 2 * 10 ^ 20) * L ^ 100 := by ring
      _ ≤ 10 ^ 40 * L ^ 100 := mul_le_mul_of_nonneg_right (by norm_num) (hLp 100).le
      _ ≤ s := hss
  · have h0 : s / L ^ 25 ≤ Real.sqrt μ := by
      rw [Real.le_sqrt (by positivity) hμ.le, div_pow, hs2, ← pow_mul]; exact hmu.le
    have h1 : 0 < Real.sqrt μ := lt_of_lt_of_le (by positivity) h0
    rw [div_le_iff₀ h1]
    have h2 : 1 ≤ δ * (s / L ^ 25) := by
      rw [mul_div_assoc', le_div_iff₀ (hLp 25), one_mul]
      refine le_trans ?_ hδs
      have := hpow 25 100 (by norm_num); have := hLp 100
      norm_num; linarith
    exact h2.trans (mul_le_mul_of_nonneg_left h0 hδ.le)
  · have h1 : 2 * 10 ^ 10 ≤ s := by
      refine le_trans ?_ hss
      have : (1 : ℝ) ≤ L ^ 100 := one_le_pow₀ hL1
      norm_num; linarith
    calc 2 * m ≤ 2 * 10 ^ 10 * s := by linarith
      _ ≤ s * s := mul_le_mul_of_nonneg_right h1 hspos.le
      _ = n := by rw [← hs2]; ring

/-- `∑_{G ⊆ S} x^{|G|} ≤ exp (|S| x)`. -/
theorem v3ls_powerset_pow_le {α : Type*} [DecidableEq α] (S : Finset α) {x : ℝ} (hx : 0 ≤ x) :
    ∑ G ∈ S.powerset, x ^ G.card ≤ Real.exp ((S.card : ℝ) * x) := by
  have h1 := Finset.sum_pow_mul_eq_add_pow x 1 S
  simp only [one_pow, mul_one] at h1
  rw [h1, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) _

/-- **Exact `e^{-R}` cancellation.** For fixed `σ`, weighting each pair by `e^{2 t j}` and by `Q + δ`
(light, at most `J` common classes) or `e^δ` (otherwise) the non-near pairs sum to at most
`e^R (Q + ε)` times the number of colourings. -/
theorem v3ls_weighted_pair_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ δ L₀ : ℝ, 0 < δ ∧ (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n M k : ℕ) (p ε' Q : ℝ) (b : Fin k → ℕ),
      V3LSHyp n p L₀ → V3LSTyp n M p → |(k : ℝ) - v3ZCenter n p| ≤ (v3L n) ^ 60 →
      V3LSProfile ε' n p k b → 0 ≤ Q → Q ≤ 1 →
      ∀ σ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)),
      let t := (v3LSTop n p b : ℝ) / v3LSMu n p
      let R := (v3LSTop n p b : ℝ) ^ 2 / v3LSMu n p
      ∑ τ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)).filter (fun τ =>
            ¬ (1 - Real.exp (-100)) * (n : ℝ) < (v3LargeMass (v3LSM2 n p) σ τ : ℝ)),
          v3PairRatio (n.choose 2) M (v3LSEdges b) (v3LSEdges b) (overlapBadEdges σ τ)
            * (Real.exp (2 * t * ((v3LSTopCells (v3ACut n p) σ τ).card : ℝ))
              * (if (∀ i j, (i, j) ∉ v3LSTopCells (v3ACut n p) σ τ → overlapMatrix σ τ i j ≤ 2)
                    ∧ ((v3LSTopCells (v3ACut n p) σ τ).card : ℝ) ≤ (v3L n) ^ 60
                  then Q + δ else Real.exp δ))
        ≤ Real.exp R * (Q + ε) * ((mapsWithProfile b : Finset (Fin n → Fin k)).card : ℝ) := by
  set δ := min (ε / 100) (1 / 100)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε / 100 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 100 := min_le_right _ _
  obtain ⟨L₁, hL₁, H₁⟩ := v3ls_fiber_sums hδ
  obtain ⟨L₂, hL₂, H₂⟩ := v3ls_tilt_numbers hδ
  refine ⟨δ, max L₁ L₂, hδ, hL₁.trans (le_max_left _ _), fun n M k p ε' Q b h hM hk hP hQ0 hQ1 σ hσ => ?_⟩
  have h1 := h.mono (le_max_left L₁ L₂)
  have h2 := h.mono (le_max_right L₁ L₂)
  have hμ : 0 < v3LSMu n p := (h1.basic hL₁).2.2.2.2.2.2.1
  obtain ⟨ht0, htδ, hR0, htR, hRJ, -, -, -, -⟩ := H₂ n p (v3LSTop n p b) h2 (Nat.cast_nonneg _) hP.top_le
  have hfib := H₁ n M k p ε' b h1 hM hk hP σ hσ
  intro t R
  change 0 ≤ t at ht0
  change t ≤ δ at htδ
  change 0 ≤ R at hR0
  change 4 * t * R ≤ δ at htR
  change 8 * R + 1 / δ ≤ _ at hRJ
  set J := (v3L n) ^ 60
  set μ := v3LSMu n p
  set a := v3ACut n p
  set Ω : Finset (Fin n → Fin k) := mapsWithProfile b
  set K : (Fin n → Fin k) → ℝ := fun τ =>
    v3PairRatio (n.choose 2) M (v3LSEdges b) (v3LSEdges b) (overlapBadEdges σ τ)
  have hK : ∀ τ, 0 ≤ K τ := fun τ => v3PairRatio_nonneg _ _ _ _ _
  set A : Finset (Fin k) := Finset.univ.filter (fun i => b i = a)
  have hAcard : ((A ×ˢ A).card : ℝ) = (v3LSTop n p b : ℝ) ^ 2 := by
    rw [Finset.card_product]; push_cast; rw [sq]; rfl
  set light : (Fin n → Fin k) → Finset (Fin k × Fin k) → Prop := fun τ G =>
    ∀ i j, (i, j) ∉ G → overlapMatrix σ τ i j ≤ 2
  set Ωn := Ω.filter (fun τ => ¬ (1 - Real.exp (-100)) * (n : ℝ) < (v3LargeMass (v3LSM2 n p) σ τ : ℝ))
  have hmaps : ∀ τ ∈ Ωn, v3LSTopCells a σ τ ∈ (A ×ˢ A).powerset := by
    intro τ hτ
    have hτΩ := (Finset.mem_filter.mp hτ).1
    obtain ⟨g1, g2, -⟩ := v3ls_peel (v3ls_profile_sizes hL₁ h1 hM hP).2.2.2.2 hP.le_cap hσ hτΩ rfl
    rw [Finset.mem_powerset]
    rintro ⟨i, j⟩ hij
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g1 i (Finset.mem_image.mpr ⟨_, hij, rfl⟩)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, g2 j (Finset.mem_image.mpr ⟨_, hij, rfl⟩)⟩⟩
  set y := Real.exp (2 * t) / μ
  have hy : 0 ≤ y := by positivity
  set N₀ := (Ω.card : ℝ)
  have hN₀ : 0 ≤ N₀ := Nat.cast_nonneg _
  set c₁ := (Q + δ) * Real.exp δ + Real.exp δ * δ
  set c₂ := Real.exp δ * Real.exp δ * Real.exp (-J)
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  -- one fibre
  have hone : ∀ G ∈ (A ×ˢ A).powerset,
      ∑ τ ∈ Ωn.filter (fun τ => v3LSTopCells a σ τ = G),
        K τ * (Real.exp (2 * t * ((v3LSTopCells a σ τ).card : ℝ))
          * (if light τ (v3LSTopCells a σ τ) ∧ ((v3LSTopCells a σ τ).card : ℝ) ≤ J
              then Q + δ else Real.exp δ))
      ≤ N₀ * (c₁ * y ^ G.card + c₂ * (Real.exp 1 * y) ^ G.card) := by
    intro G _
    obtain ⟨hf1, hf2⟩ := hfib G
    set j := (G.card : ℝ)
    set wt := Real.exp (2 * t * j)
    set wl := if j ≤ J then Q + δ else Real.exp δ
    have hwl0 : 0 ≤ wl := by simp only [wl]; split_ifs <;> positivity
    have hwl : wl ≤ (Q + δ) + Real.exp δ * (Real.exp (-J) * Real.exp j) := by
      simp only [wl]; split_ifs with hj
      · have : 0 ≤ Real.exp δ * (Real.exp (-J) * Real.exp j) := by positivity
        linarith
      · have e1 : 1 ≤ Real.exp (-J) * Real.exp j := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [not_le.mp hj])
        have e2 := mul_le_mul_of_nonneg_left e1 (Real.exp_pos δ).le
        linarith
    have hyj : wt * ((μ ^ G.card)⁻¹) = y ^ G.card := by
      simp only [y, wt, j]
      rw [div_pow, div_eq_mul_inv, ← Real.exp_natCast_mul]; congr 2; ring
    have hsplit : ∑ τ ∈ Ωn.filter (fun τ => v3LSTopCells a σ τ = G),
        K τ * (Real.exp (2 * t * ((v3LSTopCells a σ τ).card : ℝ))
          * (if light τ (v3LSTopCells a σ τ) ∧ ((v3LSTopCells a σ τ).card : ℝ) ≤ J
              then Q + δ else Real.exp δ))
        ≤ wt * wl * (∑ τ ∈ Ω.filter (fun τ => v3LSTopCells a σ τ = G ∧ light τ G), K τ)
          + wt * Real.exp δ * (∑ τ ∈ Ω.filter (fun τ => v3LSTopCells a σ τ = G ∧ (¬ light τ G)
              ∧ (v3LargeMass (v3LSM2 n p) σ τ : ℝ) ≤ (1 - Real.exp (-100)) * (n : ℝ)), K τ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Ωn.filter (fun τ => v3LSTopCells a σ τ = G))
        (fun τ => light τ G), Finset.mul_sum, Finset.mul_sum]
      refine add_le_add ?_ ?_
      · refine (Finset.sum_le_sum fun τ hτ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (fun τ hτ => ?_)
            fun τ _ _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le hwl0) (hK τ))
        · obtain ⟨hτ1, hτ2⟩ := Finset.mem_filter.mp hτ
          have hG := (Finset.mem_filter.mp hτ1).2
          rw [hG]
          have : (if light τ G ∧ (G.card : ℝ) ≤ J then Q + δ else Real.exp δ) = wl := by
            simp only [wl, j, hτ2, true_and]
          rw [this]; exact le_of_eq (by simp only [wt, j]; ring)
        · obtain ⟨hτ1, hτ2⟩ := Finset.mem_filter.mp hτ
          obtain ⟨hτ3, hG⟩ := Finset.mem_filter.mp hτ1
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ3).1, hG, hτ2⟩
      · refine (Finset.sum_le_sum fun τ hτ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (fun τ hτ => ?_)
            fun τ _ _ => mul_nonneg (by positivity) (hK τ))
        · obtain ⟨hτ1, hτ2⟩ := Finset.mem_filter.mp hτ
          have hG := (Finset.mem_filter.mp hτ1).2
          rw [hG]
          have : (if light τ G ∧ (G.card : ℝ) ≤ J then Q + δ else Real.exp δ) = Real.exp δ := by
            simp only [hτ2, false_and, ite_false]
          rw [this]; exact le_of_eq (by simp only [wt, j]; ring)
        · obtain ⟨hτ1, hτ2⟩ := Finset.mem_filter.mp hτ
          obtain ⟨hτ3, hG⟩ := Finset.mem_filter.mp hτ1
          obtain ⟨hτ4, hτ5⟩ := Finset.mem_filter.mp hτ3
          exact Finset.mem_filter.mpr ⟨hτ4, hG, hτ2, not_lt.mp hτ5⟩
    refine hsplit.trans ?_
    have hwt : 0 ≤ wt := (Real.exp_pos _).le
    have e1 : wt * wl * (∑ τ ∈ Ω.filter (fun τ => v3LSTopCells a σ τ = G ∧ light τ G), K τ)
        ≤ wt * wl * (Real.exp δ * (μ ^ G.card)⁻¹ * N₀) :=
      mul_le_mul_of_nonneg_left (le_trans (le_of_eq (Finset.sum_congr
        (by ext τ; simp only [Finset.mem_filter, light]) fun _ _ => rfl)) hf1) (mul_nonneg hwt hwl0)
    have e2 : wt * Real.exp δ * (∑ τ ∈ Ω.filter (fun τ => v3LSTopCells a σ τ = G ∧ (¬ light τ G)
              ∧ (v3LargeMass (v3LSM2 n p) σ τ : ℝ) ≤ (1 - Real.exp (-100)) * (n : ℝ)), K τ)
        ≤ wt * Real.exp δ * (δ * (μ ^ G.card)⁻¹ * N₀) :=
      mul_le_mul_of_nonneg_left (le_trans (le_of_eq (Finset.sum_congr
        (by ext τ; simp only [Finset.mem_filter, light]) fun _ _ => rfl)) hf2) (by positivity)
    refine (add_le_add e1 e2).trans ?_
    have e3 : (Real.exp 1 * y) ^ G.card = Real.exp j * y ^ G.card := by
      rw [mul_pow, ← Real.exp_natCast_mul, mul_one]
    have hyG : 0 ≤ y ^ G.card := pow_nonneg hy _
    rw [e3]
    calc wt * wl * (Real.exp δ * (μ ^ G.card)⁻¹ * N₀) + wt * Real.exp δ * (δ * (μ ^ G.card)⁻¹ * N₀)
        = N₀ * ((wl * Real.exp δ + Real.exp δ * δ) * (wt * (μ ^ G.card)⁻¹)) := by ring
      _ = N₀ * ((wl * Real.exp δ + Real.exp δ * δ) * y ^ G.card) := by rw [hyj]
      _ ≤ N₀ * ((((Q + δ) + Real.exp δ * (Real.exp (-J) * Real.exp j)) * Real.exp δ
            + Real.exp δ * δ) * y ^ G.card) := by gcongr
      _ = _ := by simp only [c₁, c₂]; ring
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.sum_le_sum hone).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have s1 := v3ls_powerset_pow_le (A ×ˢ A) hy
  have s2 := v3ls_powerset_pow_le (A ×ˢ A) (x := Real.exp 1 * y) (by positivity)
  rw [hAcard] at s1 s2
  have hm2y : (v3LSTop n p b : ℝ) ^ 2 * y = R * Real.exp (2 * t) := by
    simp only [y, R]; ring
  have he2t : Real.exp (2 * t) ≤ 1 + 4 * t := by
    have h1 := Real.exp_bound_div_one_sub_of_interval (x := 2 * t) (by linarith) (by linarith)
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hRe : R * Real.exp (2 * t) ≤ R + δ := by
    have := mul_le_mul_of_nonneg_left he2t hR0; linarith
  have t1 : c₁ * ∑ G ∈ (A ×ˢ A).powerset, y ^ G.card ≤ c₁ * (Real.exp R * Real.exp δ) := by
    refine mul_le_mul_of_nonneg_left (s1.trans ?_) hc₁
    rw [hm2y, ← Real.exp_add]; exact Real.exp_le_exp.mpr hRe
  have hexpδ : Real.exp δ ≤ 1 + 2 * δ := by
    have h1 := Real.exp_bound_div_one_sub_of_interval (x := δ) hδ.le (by linarith)
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have t2 : c₂ * ∑ G ∈ (A ×ˢ A).powerset, (Real.exp 1 * y) ^ G.card ≤ Real.exp R * (4 * δ) := by
    refine (mul_le_mul_of_nonneg_left s2 hc₂).trans ?_
    have e1 : (v3LSTop n p b : ℝ) ^ 2 * (Real.exp 1 * y) ≤ 4 * R := by
      have : (v3LSTop n p b : ℝ) ^ 2 * (Real.exp 1 * y)
          = Real.exp 1 * (R * Real.exp (2 * t)) := by rw [← hm2y]; ring
      rw [this]
      have e3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have e4 : R * Real.exp (2 * t) ≤ R * (4 / 3) :=
        mul_le_mul_of_nonneg_left (he2t.trans (by linarith)) hR0
      have e5 : 0 ≤ R * Real.exp (2 * t) := by positivity
      nlinarith
    have e2 : Real.exp (-J) * Real.exp ((v3LSTop n p b : ℝ) ^ 2 * (Real.exp 1 * y))
        ≤ Real.exp R * δ := by
      have f1 : Real.exp (-(1 / δ)) ≤ δ := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hδ, ← one_div]
        linarith [Real.add_one_le_exp (1 / δ)]
      calc _ = Real.exp (-J + (v3LSTop n p b : ℝ) ^ 2 * (Real.exp 1 * y)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (R + -(1 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp R * Real.exp (-(1 / δ)) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left f1 (Real.exp_pos _).le
    have e6 : Real.exp δ * Real.exp δ ≤ 4 := by
      have : Real.exp δ ≤ 2 := by linarith
      nlinarith [Real.exp_pos δ]
    calc c₂ * Real.exp ((v3LSTop n p b : ℝ) ^ 2 * (Real.exp 1 * y))
        = (Real.exp δ * Real.exp δ) * (Real.exp (-J)
            * Real.exp ((v3LSTop n p b : ℝ) ^ 2 * (Real.exp 1 * y))) := by simp only [c₂]; ring
      _ ≤ 4 * (Real.exp R * δ) := by gcongr
      _ = _ := by ring
  have hc₁le : c₁ * Real.exp δ ≤ Q + 20 * δ := by
    have f1 : c₁ = (Q + 2 * δ) * Real.exp δ := by simp only [c₁]; ring
    have f2 : Real.exp δ * Real.exp δ ≤ 1 + 5 * δ := by nlinarith [Real.exp_pos δ]
    rw [f1, mul_assoc]
    calc (Q + 2 * δ) * (Real.exp δ * Real.exp δ) ≤ (Q + 2 * δ) * (1 + 5 * δ) := by gcongr
      _ ≤ _ := by nlinarith
  have hfin : c₁ * ∑ G ∈ (A ×ˢ A).powerset, y ^ G.card
      + c₂ * ∑ G ∈ (A ×ˢ A).powerset, (Real.exp 1 * y) ^ G.card ≤ Real.exp R * (Q + ε) := by
    refine (add_le_add t1 t2).trans ?_
    have : c₁ * (Real.exp R * Real.exp δ) = Real.exp R * (c₁ * Real.exp δ) := by ring
    rw [this, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  calc _ ≤ N₀ * (Real.exp R * (Q + ε)) := mul_le_mul_of_nonneg_left hfin hN₀
    _ = _ := by ring

theorem v3ls_gnmExp_sum {n M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SimpleGraph (Fin n) → ℝ) :
    gnmExp n M (fun G => ∑ i ∈ s, f i G) = ∑ i ∈ s, gnmExp n M (f i) := by
  unfold gnmExp
  rw [Finset.sum_comm, Finset.sum_div]

theorem v3ls_gnmExp_le_gnmExp {n M : ℕ} {f g : SimpleGraph (Fin n) → ℝ} (h : ∀ G, f G ≤ g G) :
    gnmExp n M f ≤ gnmExp n M g := by
  unfold gnmExp
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun G _ => h G) (Nat.cast_nonneg _)

theorem v3ls_gnmExp_const_mul {n M : ℕ} (c : ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    gnmExp n M (fun G => c * f G) = c * gnmExp n M f := by
  unfold gnmExp; rw [← Finset.mul_sum, mul_div_assoc]

/-- Cauchy–Schwarz in the form `(E X)² ≤ E[X²] · P(A)` when `X` vanishes off `A`. -/
theorem v3ls_cauchy_schwarz {n M : ℕ} (X : SimpleGraph (Fin n) → ℝ)
    (A : SimpleGraph (Fin n) → Prop) (hX : ∀ G, ¬ A G → X G = 0) :
    (gnmExp n M X) ^ 2 ≤ gnmExp n M (fun G => X G ^ 2) * gnmProb n M A := by
  rw [gnmProb_eq_exp_indicator]
  unfold gnmExp
  rw [div_pow, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have h := Finset.sum_mul_sq_le_sq_mul_sq (graphsWithEdges n M) X (fun G => if A G then (1 : ℝ) else 0)
  have e1 : ∑ G ∈ graphsWithEdges n M, X G * (if A G then (1 : ℝ) else 0)
      = ∑ G ∈ graphsWithEdges n M, X G := Finset.sum_congr rfl fun G _ => by
    split_ifs with hA
    · ring
    · rw [hX G hA]; ring
  have e2 : ∑ G ∈ graphsWithEdges n M, (if A G then (1 : ℝ) else 0) ^ 2
      = ∑ G ∈ graphsWithEdges n M, (if A G then (1 : ℝ) else 0) := Finset.sum_congr rfl fun G _ => by
    split_ifs <;> norm_num
  rw [e1, e2] at h
  exact h

theorem v3ls_cdf_mem (z : ℝ) : 0 ≤ v3StdNormalCDF z ∧ v3StdNormalCDF z ≤ 1 := by
  have h1 : 0 ≤ v3StdNormalCDF z := by
    unfold v3StdNormalCDF
    exact MeasureTheory.integral_nonneg fun x => v3StdNormalPDF_nonneg x
  have h2 : 0 ≤ ∫ x in Set.Ioi z, v3StdNormalPDF x :=
    MeasureTheory.integral_nonneg fun x => v3StdNormalPDF_nonneg x
  exact ⟨h1, by linarith [v3StdNormalCDF_add_Ioi z]⟩

private theorem ite_and_le {P Q : Prop} [Decidable (P ∧ Q)] [Decidable P] {x : ℝ} (hx : 0 ≤ x) :
    (if P ∧ Q then x else 0) ≤ (if P then x else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, hx]

private theorem ite_and_le_mul {P Q : Prop} [Decidable (P ∧ Q)] [Decidable P] {x c y : ℝ}
    (hc : 0 ≤ c) (hy : 0 ≤ y) (h : Q → x ≤ c * y) :
    (if P ∧ Q then x else 0) ≤ c * (if P then y else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  · exact h hQ
  · positivity

/-- Exponent algebra: the pair planting at `2t` against the squared single planting at `t`. -/
theorem v3ls_pair_exponent {μ m j : ℝ} (hμ : 0 < μ) (hm : 0 ≤ m) :
    -(2 * (m / μ)) * (2 * m - j) - μ * (1 - Real.exp (-(2 * (m / μ))))
      ≤ 2 * (-(m / μ) * m - μ * (1 - Real.exp (-(m / μ)))) - m ^ 2 / μ + 2 * (m / μ) * j := by
  set t := m / μ
  have ht : 0 ≤ t := by positivity
  have h1 : Real.exp (-(2 * t)) = Real.exp (-t) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h2 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h3 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 : (1 - Real.exp (-t)) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h5 : m = t * μ := (div_mul_cancel₀ m hμ.ne').symm
  have h6 : m ^ 2 / μ = μ * t ^ 2 := by rw [h5]; field_simp
  have h7 := mul_le_mul_of_nonneg_left h4 hμ.le
  rw [h1, h6]
  have h8 : t * m = μ * t ^ 2 := by rw [h5]; ring
  nlinarith

/-- The pair-weight bounds for the tilted, truncated second moment. -/
theorem v3ls_pair_expectation (z : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n M k : ℕ) (p ε' : ℝ) (b : Fin k → ℕ),
      V3LSHyp n p L₀ → V3LSTyp n M p → V3LSProfile ε' n p k b →
      ∀ σ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)),
      ∀ τ ∈ (mapsWithProfile b : Finset (Fin n → Fin k)),
      let μ := v3LSMu n p
      let m := (v3LSTop n p b : ℝ)
      let t := m / μ
      let P₁ := ((n.choose 2 - v3LSEdges b).choose M : ℝ) / ((n.choose 2).choose M : ℝ)
      let E₁ := P₁ * Real.exp (-t * m - μ * (1 - Real.exp (-t)))
      let T := gnmExp n M (fun G => if Disjoint G.edgeFinset (monoEdges σ ∪ monoEdges τ)
          ∧ z ≤ v3LSV n p G then Real.exp (-(2 * t) * (indepSetCount G (v3ACut n p) : ℝ)) else 0)
      T ≤ v3PairRatio (n.choose 2) M (v3LSEdges b) (v3LSEdges b) (overlapBadEdges σ τ)
            * (Real.exp (2 * t * ((v3LSTopCells (v3ACut n p) σ τ).card : ℝ))
              * (if (∀ i j, (i, j) ∉ v3LSTopCells (v3ACut n p) σ τ → overlapMatrix σ τ i j ≤ 2)
                    ∧ ((v3LSTopCells (v3ACut n p) σ τ).card : ℝ) ≤ (v3L n) ^ 60
                  then (1 - v3StdNormalCDF z) + δ else Real.exp δ))
            * (E₁ ^ 2 * Real.exp (-(m ^ 2 / μ)))
      ∧ T ≤ Real.exp (-t * (μ + z * Real.sqrt μ)) * (Real.exp δ
            * (gnmProb n M (fun G => Disjoint G.edgeFinset (monoEdges σ ∪ monoEdges τ))
              * Real.exp (-t * m - μ * (1 - Real.exp (-t))))) := by
  obtain ⟨L₁, hL₁, H₁⟩ := v3ls_laplace_upper hδ
  obtain ⟨L₂, hL₂, H₂⟩ := v3ls_tilted_tail z hδ
  obtain ⟨L₃, hL₃, H₃⟩ := v3ls_tilt_numbers hδ
  refine ⟨max L₁ (max L₂ L₃), hL₁.trans (le_max_left _ _), fun n M k p ε' b h hM hP σ hσ τ hτ => ?_⟩
  have h1 := h.mono (le_max_left L₁ _)
  have h2 := h.mono ((le_max_left L₂ L₃).trans (le_max_right L₁ _))
  have h3 := h.mono ((le_max_right L₂ L₃).trans (le_max_right L₁ _))
  obtain ⟨hn1, hL, hp0, hp5, hpl, hph, hμ, hμn⟩ := h1.basic hL₁
  obtain ⟨ht0, htδ, hR0, htR, hRJ, h2t, hcond, -, h2m⟩ :=
    H₃ n p (v3LSTop n p b) h3 (Nat.cast_nonneg _) hP.top_le
  obtain ⟨h2F, hMF, hm2, hFle, ha0⟩ := v3ls_profile_sizes hL₁ h1 hM hP
  intro μ m t P₁ E₁ T
  change 0 ≤ t at ht0
  change 2 * t ≤ _ at h2t
  change _ + 2 * (m ^ 2 / μ) ≤ Real.sqrt μ / _ at hcond
  change 0 < μ at hμ
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hLpos : 0 < v3L n := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hP₁ : 0 < P₁ := div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hpair : gnmProb n M (fun G => Disjoint G.edgeFinset (monoEdges σ ∪ monoEdges τ))
      = v3PairRatio (n.choose 2) M (v3LSEdges b) (v3LSEdges b) (overlapBadEdges σ τ) * P₁ ^ 2 :=
    v3ls_prob_pair hσ hτ hP₁
  set F₀ := monoEdges σ ∪ monoEdges τ
  set K := v3PairRatio (n.choose 2) M (v3LSEdges b) (v3LSEdges b) (overlapBadEdges σ τ)
  have hK : 0 ≤ K := v3PairRatio_nonneg _ _ _ _ _
  have hF₀sub : F₀ ⊆ edgePairs n :=
    Finset.union_subset (monoEdges_subset_edgePairs σ) (monoEdges_subset_edgePairs τ)
  have hF₀card : (F₀.card : ℝ) ≤ (n : ℝ) * (v3L n) ^ 3 := by
    have e1 : F₀.card ≤ v3LSEdges b + v3LSEdges b := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [v3ls_card_mono hσ, v3ls_card_mono hτ]
    have e2 : (F₀.card : ℝ) ≤ v3LSEdges b + v3LSEdges b := by exact_mod_cast e1
    have e3 : 4 * (n * (v3L n) ^ 2) ≤ v3L n * (n * (v3L n) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (F₀.card : ℝ) ≤ 4 * (n * (v3L n) ^ 2) := by linarith
      _ ≤ v3L n * (n * (v3L n) ^ 2) := e3
      _ = _ := by ring
  set j := ((v3LSTopCells (v3ACut n p) σ τ).card : ℝ)
  have hj0 : 0 ≤ j := Nat.cast_nonneg _
  set H₀ := (v3LSColourClasses σ ∪ v3LSColourClasses τ).filter (fun K => K.card = v3ACut n p)
  have hH₀card : (H₀.card : ℝ) = 2 * m - j := v3ls_top_union_card ha0 hP.le_cap hσ hτ
  have hforced : ∀ (ρ : Fin n → Fin k), ∀ W ∈ v3LSColourClasses ρ, indepEdges W ⊆ monoEdges ρ := by
    intro ρ W hW
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hW
    exact Finset.subset_biUnion_of_mem (fun c => indepEdges (colorClassFinset ρ c)) (Finset.mem_univ i)
  -- the planted value at `2t`
  have hplant : v3LSPlant n M p F₀ (H₀.card : ℝ) (2 * t)
      ≤ K * Real.exp (2 * t * j) * (E₁ ^ 2 * Real.exp (-(m ^ 2 / μ))) := by
    unfold v3LSPlant
    rw [hpair, hH₀card]
    have e1 := v3ls_pair_exponent (j := j) hμ hm0
    calc K * P₁ ^ 2 * Real.exp (-(2 * t) * (2 * m - j) - μ * (1 - Real.exp (-(2 * t))))
        ≤ K * P₁ ^ 2 * Real.exp (2 * (-t * m - μ * (1 - Real.exp (-t))) - m ^ 2 / μ + 2 * t * j) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e1) (by positivity)
      _ = _ := by
          simp only [E₁]
          rw [Real.exp_add, sub_eq_add_neg, Real.exp_add, mul_pow, ← Real.exp_natCast_mul]
          push_cast; ring
  have hplant0 : 0 ≤ v3LSPlant n M p F₀ (H₀.card : ℝ) (2 * t) :=
    mul_nonneg (gnmProb_nonneg _ _ _) (Real.exp_pos _).le
  have h2t60 : 2 * t ≤ (v3L n) ^ 60 / Real.sqrt n := by
    refine h2t.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hdrop : T ≤ Real.exp δ * v3LSPlant n M p F₀ (H₀.card : ℝ) (2 * t) := by
    refine le_trans (v3ls_gnmExp_le_gnmExp fun G => ?_) (H₁ n M p h1 hM F₀ hF₀sub hF₀card H₀ ?_ ?_ ?_
      (2 * t) (by positivity) h2t60)
    · exact ite_and_le (Real.exp_pos _).le
    · intro W hW; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hW).2⟩
    · intro W hW
      rcases Finset.mem_union.mp (Finset.mem_filter.mp hW).1 with hW1 | hW1
      · exact (hforced σ W hW1).trans Finset.subset_union_left
      · exact (hforced τ W hW1).trans Finset.subset_union_right
    · rw [hH₀card]; linarith
  have hfac0 : 0 ≤ E₁ ^ 2 * Real.exp (-(m ^ 2 / μ)) := by positivity
  constructor
  · split_ifs with hl
    · obtain ⟨hl1, hl2⟩ := hl
      have hPair := v3ls_pair_two hP.le_cap hσ hτ hl1
      have hfe := v3ls_familyEdges_union σ τ
      have hT := (H₂ n M p h2 hM _ _ hPair (2 * t) (by positivity) h2t (by
        change |μ - (H₀.card : ℝ) - μ * Real.exp (-(2 * t))| ≤ _
        rw [hH₀card]
        refine le_trans ?_ hcond
        have f1 : m = t * μ := (div_mul_cancel₀ m hμ.ne').symm
        have f2 : m ^ 2 / μ = μ * t ^ 2 := by rw [f1]; field_simp
        have f3 := Real.add_one_le_exp (-(2 * t))
        have f4 : Real.exp (-(2 * t)) ≤ 1 - 2 * t + (2 * t) ^ 2 / 2 :=
          exp_neg_le_one_sub_add_sq_div_two (by positivity)
        have f5 := mul_le_mul_of_nonneg_left f3 hμ.le
        have f6 := mul_le_mul_of_nonneg_left f4 hμ.le
        have f7 : 0 ≤ μ * t ^ 2 := by positivity
        rw [f2]
        refine abs_le.mpr ⟨?_, ?_⟩
        · nlinarith
        · nlinarith)).1
      rw [hfe] at hT
      have hT' : T ≤ ((1 - v3StdNormalCDF z) + δ) * v3LSPlant n M p F₀ (H₀.card : ℝ) (2 * t) := by
        have := (abs_le.mp hT).2
        change T - _ ≤ _ at this
        linarith
      have hQ : 0 ≤ (1 - v3StdNormalCDF z) + δ := by
        by_contra hneg
        have hT0 : 0 ≤ T := by
          have : (0 : ℝ) = gnmExp n M (fun _ : SimpleGraph (Fin n) => (0 : ℝ)) := by
            unfold gnmExp; simp
          rw [this]; refine v3ls_gnmExp_le_gnmExp fun G => ?_
          split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
        have := (v3ls_cdf_mem z).2
        linarith
      refine hT'.trans ((mul_le_mul_of_nonneg_left hplant hQ).trans (le_of_eq (by ring)))
    · refine hdrop.trans ((mul_le_mul_of_nonneg_left hplant (Real.exp_pos _).le).trans (le_of_eq (by ring)))
  · have hσtop : (v3LSTopClasses (v3ACut n p) σ).card = v3LSTop n p b := v3ls_topClasses_card ha0 hσ
    have hA := H₁ n M p h1 hM F₀ hF₀sub hF₀card (v3LSTopClasses (v3ACut n p) σ)
      (fun W hW => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hW).2⟩)
      (fun W hW => (hforced σ W (Finset.mem_filter.mp hW).1).trans Finset.subset_union_left)
      (by rw [hσtop]; change m ≤ _; linarith) t ht0 (by linarith)
    rw [hσtop] at hA
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le)
    rw [← v3ls_gnmExp_const_mul]
    refine v3ls_gnmExp_le_gnmExp fun G => ?_
    refine ite_and_le_mul (Real.exp_pos _).le (Real.exp_pos _).le fun hz => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
    have : μ + z * Real.sqrt μ ≤ (indepSetCount G (v3ACut n p) : ℝ) := by
      unfold v3LSV at hz
      have := (le_div_iff₀ hs).mp hz
      change z * Real.sqrt μ ≤ _ - μ at this
      linarith
    nlinarith only [mul_le_mul_of_nonneg_left this ht0]

theorem v3ls_chromatic_le_of_disjoint {n k : ℕ} {G : SimpleGraph (Fin n)} {σ : Fin n → Fin k}
    (h : Disjoint G.edgeFinset (monoEdges σ)) : G.chromaticNumber ≤ (k : ℕ∞) := by
  refine (chromaticNumber_le_iff_colorable_bridge G).mpr ?_
  exact ⟨(coloringEquivProperMap G).symm ⟨σ, (isProperMap_iff_disjoint_monoEdges G σ).mpr h.symm⟩⟩

private theorem ite_mul_ite_exp {A B Z : Prop} [Decidable (A ∧ Z)] [Decidable (B ∧ Z)]
    [Decidable ((A ∧ B) ∧ Z)] {x y : ℝ} :
    (if A ∧ Z then x else 0) * (if B ∧ Z then y else 0) = if (A ∧ B) ∧ Z then x * y else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hZ : Z <;> simp [hA, hB, hZ]

/-- Near-equal pairs are negligible once the tilted potential clears the test level. -/
theorem v3ls_near_negligible {S₀ D lS lΩ lP Tl root z m μ δ ε' lε : ℝ} (hμ : 0 < μ) (hm : 0 ≤ m)
    (hlog : Tl - ε' * D ≤ lΩ - lS + lP - m ^ 2 / (2 * μ))
    (hroot : |m / Real.sqrt μ - root| ≤ 2 * (1 / Real.sqrt μ)) (hsμ : 1 / Real.sqrt μ ≤ 1)
    (hRt : m / μ * (m ^ 2 / μ) ≤ 1)
    (htest : 46 * S₀ + δ + 1 + 2 * |z| - lε + ε' * D ≤ Tl + z * root) :
    lS + 46 * S₀ + -(m / μ) * (μ + z * Real.sqrt μ) + δ
      ≤ lε + lΩ + lP + (-(m / μ) * m - μ * (1 - Real.exp (-(m / μ)))) := by
  set t := m / μ
  have ht : 0 ≤ t := by positivity
  have hmt : m = t * μ := (div_mul_cancel₀ m hμ.ne').symm
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hss : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
  have h1 := (exp_neg_sub_one_add_bounds ht).1
  have h2 := mul_le_mul_of_nonneg_left h1 hμ.le
  have e1 : m ^ 2 / μ = μ * t ^ 2 := by rw [hmt]; field_simp
  have e2 : m ^ 2 / (2 * μ) = μ * t ^ 2 / 2 := by rw [hmt]; field_simp
  have e3 : m / Real.sqrt μ = t * Real.sqrt μ := by
    rw [hmt, div_eq_iff hs.ne', mul_assoc, hss]
  rw [e1] at hRt
  rw [e2] at hlog
  rw [e3] at hroot
  have h3 : z * root - 2 * |z| ≤ z * (t * Real.sqrt μ) := by
    have f1 : |z * (t * Real.sqrt μ - root)| ≤ |z| * 2 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hroot.trans (by linarith)) (abs_nonneg _)
    have f2 := (abs_le.mp f1).1
    linarith
  have h4 : -t * (μ + z * Real.sqrt μ) = -m - z * (t * Real.sqrt μ) := by rw [hmt]; ring
  have h5 : t * m = μ * t ^ 2 := by rw [hmt]; ring
  have h6 : μ * (t ^ 2 / 2 - t ^ 3 / 6) = μ * t ^ 2 / 2 - t * (μ * t ^ 2) / 6 := by ring
  have h7 : μ * (Real.exp (-t) - 1 + t) = m - μ * (1 - Real.exp (-t)) := by rw [hmt]; ring
  rw [h4]
  rw [h6, h7] at h2
  have h8 : -t * m = -(μ * t ^ 2) := by rw [← h5]; ring
  rw [h8]
  linarith

/-- **Upper colouring test (`139B` §13.3, eq. (21)).** If the tilted potential at `k` clears
`-z √R₀(k)` by a fixed fraction of `D`, then on the event `V ≥ z` the graph is `k`-colourable up to
probability `ε`. -/
theorem v3ls_upper_test (z : ℝ) {ε ε₁ : ℝ} (hε : 0 < ε) (hε₁ : 0 < ε₁) :
    ∃ L₀ : ℝ, (10 ^ 6 : ℝ) ≤ L₀ ∧ ∀ (n M k : ℕ) (p : ℝ), V3LSHyp n p L₀ → V3LSTyp n M p →
      |(k : ℝ) - v3ZCenter n p| ≤ (v3L n) ^ 60 →
      ε₁ * v3D n p ≤ v3TiltedPot n p k + z * v3LSRoot n p k →
      (1 - v3StdNormalCDF z) - ε
        ≤ gnmProb n M (fun G => G.chromaticNumber ≤ (k : ℕ∞) ∧ z ≤ v3LSV n p G) := by
  obtain ⟨δ, L₁, hδ, hL₁, H₁⟩ := v3ls_weighted_pair_sum (show 0 < ε / 4 by positivity)
  obtain ⟨L₂, hL₂, H₂⟩ := v3ls_pair_expectation z hδ
  obtain ⟨L₃, hL₃, H₃⟩ := v3ls_near_sum
  obtain ⟨L₄, hL₄, H₄⟩ := v3ls_exists_profile (show 0 < ε₁ / 2 by positivity)
  obtain ⟨L₅, hL₅, H₅⟩ := v3ls_tilted_tail z (show 0 < ε / 8 by positivity)
  obtain ⟨L₆, hL₆, H₆⟩ := v3ls_tilt_numbers one_pos
  set C := 92 + δ + 1 + 2 * |z| + |Real.log (ε / 4)|
  have hC : 0 ≤ C := by positivity
  refine ⟨max L₁ (max L₂ (max L₃ (max L₄ (max L₅ (max L₆ (8 * C / ε₁)))))),
    hL₁.trans (le_max_left _ _), fun n M k p h hM hk htest => ?_⟩
  have h1 := h.mono (le_max_left L₁ _)
  have h' := h.mono (le_max_right L₁ _)
  have h2 := h'.mono (le_max_left L₂ _)
  have h'' := h'.mono (le_max_right L₂ _)
  have h3 := h''.mono (le_max_left L₃ _)
  have h3' := h''.mono (le_max_right L₃ _)
  have h4 := h3'.mono (le_max_left L₄ _)
  have h4' := h3'.mono (le_max_right L₄ _)
  have h5 := h4'.mono (le_max_left L₅ _)
  have h5' := h4'.mono (le_max_right L₅ _)
  have h6 := h5'.mono (le_max_left L₆ _)
  have hLC : 8 * C / ε₁ ≤ v3L n := (h5'.mono (le_max_right L₆ _)).L_ge
  clear h' h'' h3' h4' h5'
  obtain ⟨hn1, hL, hp0, hp5, hpl, hph, hμ, hμn⟩ := h1.basic hL₁
  obtain ⟨b, hP⟩ := H₄ n k p h4 hk
  obtain ⟨h2F, hMF, hm2, hFle, ha0⟩ := v3ls_profile_sizes hL₁ h1 hM hP
  obtain ⟨ht0, ht1, hR0, htR, -, h2t, hcond, hsμ, h2m⟩ :=
    H₆ n p (v3LSTop n p b) h6 (Nat.cast_nonneg _) hP.top_le
  have hbds := h1.bounds hL₁
  have hLpos : 0 < v3L n := by linarith
  have hPr0 : 0 ≤ gnmProb n M (fun G => G.chromaticNumber ≤ (k : ℕ∞) ∧ z ≤ v3LSV n p G) :=
    gnmProb_nonneg _ _ _
  set Q := 1 - v3StdNormalCDF z
  have hQ0 : 0 ≤ Q := by have := (v3ls_cdf_mem z).2; simp only [Q]; linarith
  have hQ1 : Q ≤ 1 := by have := (v3ls_cdf_mem z).1; simp only [Q]; linarith
  by_cases hQε : Q ≤ ε
  · linarith
  push Not at hQε
  set μ := v3LSMu n p
  set m := (v3LSTop n p b : ℝ)
  set t := m / μ
  set Ω : Finset (Fin n → Fin k) := mapsWithProfile b
  set P₁ := ((n.choose 2 - v3LSEdges b).choose M : ℝ) / ((n.choose 2).choose M : ℝ)
  set E₁ := P₁ * Real.exp (-t * m - μ * (1 - Real.exp (-t)))
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hP₁ : 0 < P₁ := div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hE₁ : 0 < E₁ := mul_pos hP₁ (Real.exp_pos _)
  have hΩne : Ω.Nonempty := by
    have h0 : Ω.card * ∏ c, (b c).factorial = n.factorial := by
      have := card_maps_with_profile_mul_prod_factorial (n := n) b hP.sum_eq
      simpa only [Ω, mapsWithProfile] using this
    refine Finset.card_pos.mp (Nat.pos_of_ne_zero fun h00 => ?_)
    rw [h00, zero_mul] at h0
    exact (Nat.factorial_pos n).ne h0
  have hΩ : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩne.card_pos
  have hprob1 : ∀ σ ∈ Ω, gnmProb n M (fun G => Disjoint G.edgeFinset (monoEdges σ)) = P₁ :=
    fun σ hσ => v3ls_prob_single hσ
  -- the tilted count on the retained event
  let Y : (Fin n → Fin k) → SimpleGraph (Fin n) → ℝ := fun σ G =>
    if Disjoint G.edgeFinset (monoEdges σ) ∧ z ≤ v3LSV n p G
      then Real.exp (-t * (indepSetCount G (v3ACut n p) : ℝ)) else 0
  let X : SimpleGraph (Fin n) → ℝ := fun G => ∑ σ ∈ Ω, Y σ G
  have hXvan : ∀ G, ¬ (G.chromaticNumber ≤ (k : ℕ∞) ∧ z ≤ v3LSV n p G) → X G = 0 := by
    intro G hG
    refine Finset.sum_eq_zero fun σ _ => ?_
    simp only [Y]
    refine ite_eq_right fun hh => hG ⟨v3ls_chromatic_le_of_disjoint hh.1, hh.2⟩
  -- first moment
  have hfirst : (Q - ε / 8) * E₁ * Ω.card ≤ gnmExp n M X := by
    have hone : ∀ σ ∈ Ω, (Q - ε / 8) * E₁ ≤ gnmExp n M (Y σ) := by
      intro σ hσ
      have hcardtop : (((v3LSColourClasses σ ∪ ∅).filter (fun K => K.card = v3ACut n p)).card : ℝ) = m := by
        rw [Finset.union_empty]
        exact congrArg (Nat.cast : ℕ → ℝ) (v3ls_topClasses_card ha0 hσ)
      have hfe : familyEdges (v3LSColourClasses σ ∪ ∅) = monoEdges σ := by
        rw [Finset.union_empty, v3ls_familyEdges_classes]
      have hT := (H₅ n M p h5 hM (v3LSColourClasses σ) ∅ (v3ls_pair_single hP.le_cap hσ) t ht0
        (by linarith) (by
          rw [hcardtop]
          refine le_trans ?_ hcond
          have f1 : m = t * μ := (div_mul_cancel₀ m hμ.ne').symm
          have f2 : m ^ 2 / μ = μ * t ^ 2 := by rw [f1]; field_simp
          have f3 := Real.add_one_le_exp (-t)
          have f4 : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := exp_neg_le_one_sub_add_sq_div_two ht0
          have f5 := mul_le_mul_of_nonneg_left f3 hμ.le
          have f6 := mul_le_mul_of_nonneg_left f4 hμ.le
          have f7 : 0 ≤ μ * t ^ 2 := by positivity
          have f8 : 0 ≤ (v3L n) ^ 60 := by positivity
          change |μ - m - μ * Real.exp (-t)| ≤ (v3L n) ^ 60 + 2 * (m ^ 2 / μ)
          rw [f2]
          exact abs_le.mpr ⟨by nlinarith only [f1, f5, f6, f7, f8], by nlinarith only [f1, f5, f6, f7, f8]⟩)).1
      rw [hcardtop, hfe] at hT
      have hpl : v3LSPlant n M p (monoEdges σ) m t = E₁ := by
        unfold v3LSPlant; rw [hprob1 σ hσ]
      rw [hpl] at hT
      have := (abs_le.mp hT).1
      change _ ≤ gnmExp n M (Y σ) - _ at this
      linarith
    have : gnmExp n M X = ∑ σ ∈ Ω, gnmExp n M (Y σ) := v3ls_gnmExp_sum _ _
    rw [this]
    calc (Q - ε / 8) * E₁ * Ω.card = ∑ σ ∈ Ω, (Q - ε / 8) * E₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hone
  -- second moment
  let T : (Fin n → Fin k) → (Fin n → Fin k) → ℝ := fun σ τ =>
    gnmExp n M (fun G => if Disjoint G.edgeFinset (monoEdges σ ∪ monoEdges τ) ∧ z ≤ v3LSV n p G
      then Real.exp (-(2 * t) * (indepSetCount G (v3ACut n p) : ℝ)) else 0)
  have hsecond_eq : gnmExp n M (fun G => X G ^ 2) = ∑ σ ∈ Ω, ∑ τ ∈ Ω, T σ τ := by
    simp only [T]
    simp_rw [← v3ls_gnmExp_sum]
    congr 1; funext G
    simp only [X, sq, Finset.sum_mul_sum, Y]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [ite_mul_ite_exp, ← Real.exp_add]
    have e1 : -t * (indepSetCount G (v3ACut n p) : ℝ) + -t * (indepSetCount G (v3ACut n p) : ℝ)
        = -(2 * t) * (indepSetCount G (v3ACut n p) : ℝ) := by ring
    rw [e1]
    simp only [Finset.disjoint_union_right]
  have hsecond : ∀ σ ∈ Ω, ∑ τ ∈ Ω, T σ τ ≤ E₁ ^ 2 * (Q + ε / 2) * Ω.card := by
    intro σ hσ
    rw [← Finset.sum_filter_add_sum_filter_not Ω
      (fun τ => (1 - Real.exp (-100)) * (n : ℝ) < (v3LargeMass (v3LSM2 n p) σ τ : ℝ))]
    have hnear : ∑ τ ∈ Ω.filter (fun τ => (1 - Real.exp (-100)) * (n : ℝ)
        < (v3LargeMass (v3LSM2 n p) σ τ : ℝ)), T σ τ ≤ E₁ ^ 2 * (ε / 4) * Ω.card := by
      have hs := H₃ n M k p (ε₁ / 2) b h3 hM hk hP σ hσ
      rw [hprob1 σ hσ] at hs
      set W := Real.exp (-t * (μ + z * Real.sqrt μ)) * Real.exp δ
        * Real.exp (-t * m - μ * (1 - Real.exp (-t)))
      have hW : 0 < W := by positivity
      have hstab : (0 : ℝ) < (v3LSStab b : ℝ) := by exact_mod_cast v3ls_stab_pos b
      have e1 : ∑ τ ∈ Ω.filter (fun τ => (1 - Real.exp (-100)) * (n : ℝ)
          < (v3LargeMass (v3LSM2 n p) σ τ : ℝ)), T σ τ
          ≤ W * P₁ * ((v3LSStab b : ℝ) * Real.exp (46 * v3S0 n p)) := by
        have hq : ∀ x : ℝ, W * P₁ * (x / P₁) = W * x := fun x => by field_simp
        calc _ ≤ ∑ τ ∈ Ω.filter (fun τ => (1 - Real.exp (-100)) * (n : ℝ)
                < (v3LargeMass (v3LSM2 n p) σ τ : ℝ)),
              W * P₁ * (gnmProb n M (fun G => Disjoint G.edgeFinset (monoEdges σ ∪ monoEdges τ)) / P₁) := by
              refine Finset.sum_le_sum fun τ hτ => ?_
              have := (H₂ n M k p (ε₁ / 2) b h2 hM hP σ hσ τ (Finset.mem_filter.mp hτ).1).2
              refine this.trans (le_of_eq ?_)
              rw [hq]; simp only [W, t]; ring
          _ = W * P₁ * _ := (Finset.mul_sum _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
      refine e1.trans ?_
      -- logarithmic comparison
      have hlog := v3ls_near_negligible (S₀ := v3S0 n p) (D := v3D n p) (δ := δ) (z := z)
        (lε := Real.log (ε / 4)) (root := v3LSRoot n p k) hμ hm0 (hP.log_count M hM) (by
          have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
          have e2 : v3LSRoot n p k = μ * v3TildeRhoInt n p k / Real.sqrt μ := by
            unfold v3LSRoot
            rw [eq_div_iff hs.ne']
            have := Real.mul_self_sqrt hμ.le
            calc Real.sqrt μ * v3TildeRhoInt n p k * Real.sqrt μ
                = (Real.sqrt μ * Real.sqrt μ) * v3TildeRhoInt n p k := by ring
              _ = _ := by rw [this]
          rw [e2, ← sub_div, abs_div, abs_of_pos hs, mul_one_div]
          exact div_le_div_of_nonneg_right hP.top_close hs.le) hsμ (by
          change 4 * t * (m ^ 2 / μ) ≤ 1 at htR
          have : 0 ≤ t * (m ^ 2 / μ) := by positivity
          change t * (m ^ 2 / μ) ≤ 1
          nlinarith only [htR, this]) (by
          have g1 := hbds.s0_range_hi
          have g2 := hbds.D_lo
          have g3 : 8 * C ≤ v3L n * ε₁ := (div_le_iff₀ hε₁).mp hLC
          have g4 := neg_abs_le (Real.log (ε / 4))
          have g5 : (1 : ℝ) ≤ (v3L n) ^ 2 := one_le_pow₀ (by linarith)
          have g6 : C * (v3L n) ^ 2 ≤ ε₁ * ((v3L n) ^ 3 / 8) := by
            have : 8 * C * (v3L n) ^ 2 ≤ v3L n * ε₁ * (v3L n) ^ 2 :=
              mul_le_mul_of_nonneg_right g3 (by positivity)
            nlinarith only [this]
          have g7 : ε₁ * ((v3L n) ^ 3 / 8) ≤ ε₁ / 2 * v3D n p := by
            have := mul_le_mul_of_nonneg_left g2 hε₁.le
            nlinarith only [this]
          have g8 : 92 * (v3L n) ^ 2 + (C - 92) ≤ C * (v3L n) ^ 2 := by
            have : 0 ≤ C - 92 := by simp only [C]; ring_nf; positivity
            nlinarith only [this, g5]
          simp only [C] at g6 g8
          linarith)
      have hΩl : 0 < Real.log (ε / 4) - Real.log (ε / 4) + 1 := by norm_num
      have hexp := Real.exp_le_exp.mpr hlog
      have e3 : Real.exp (Real.log (v3LSStab b : ℝ) + 46 * v3S0 n p
          + -(m / μ) * (μ + z * Real.sqrt μ) + δ)
          = (v3LSStab b : ℝ) * Real.exp (46 * v3S0 n p)
            * (Real.exp (-t * (μ + z * Real.sqrt μ)) * Real.exp δ) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hstab]; ring
      have e4 : Real.exp (Real.log (ε / 4) + Real.log (Ω.card : ℝ) + Real.log P₁
          + (-(m / μ) * m - μ * (1 - Real.exp (-(m / μ))))) = ε / 4 * Ω.card * E₁ := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log hΩ,
          Real.exp_log hP₁]; simp only [E₁, t]; ring
      rw [e3, e4] at hexp
      calc W * P₁ * ((v3LSStab b : ℝ) * Real.exp (46 * v3S0 n p))
          = E₁ * ((v3LSStab b : ℝ) * Real.exp (46 * v3S0 n p)
            * (Real.exp (-t * (μ + z * Real.sqrt μ)) * Real.exp δ)) := by
            simp only [W, E₁]; ring
        _ ≤ E₁ * (ε / 4 * Ω.card * E₁) := mul_le_mul_of_nonneg_left hexp hE₁.le
        _ = _ := by ring
    have hfar : ∑ τ ∈ Ω.filter (fun τ => ¬ (1 - Real.exp (-100)) * (n : ℝ)
        < (v3LargeMass (v3LSM2 n p) σ τ : ℝ)), T σ τ ≤ E₁ ^ 2 * (Q + ε / 4) * Ω.card := by
      have hw := H₁ n M k p (ε₁ / 2) Q b h1 hM hk hP hQ0 hQ1 σ hσ
      have hfac0 : 0 ≤ E₁ ^ 2 * Real.exp (-(m ^ 2 / μ)) := by positivity
      calc _ ≤ _ := Finset.sum_le_sum fun τ hτ =>
            (H₂ n M k p (ε₁ / 2) b h2 hM hP σ hσ τ (Finset.mem_filter.mp hτ).1).1
        _ = _ := (Finset.sum_mul _ _ _).symm
        _ ≤ (Real.exp (m ^ 2 / μ) * (Q + ε / 4) * Ω.card) * (E₁ ^ 2 * Real.exp (-(m ^ 2 / μ))) :=
            mul_le_mul_of_nonneg_right hw hfac0
        _ = (Real.exp (m ^ 2 / μ) * Real.exp (-(m ^ 2 / μ))) * (E₁ ^ 2 * (Q + ε / 4) * Ω.card) := by ring
        _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    refine (add_le_add hnear hfar).trans (le_of_eq (by ring))
  have hS2 : gnmExp n M (fun G => X G ^ 2) ≤ E₁ ^ 2 * (Q + ε / 2) * (Ω.card : ℝ) ^ 2 := by
    rw [hsecond_eq]
    refine (Finset.sum_le_sum hsecond).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hcs := v3ls_cauchy_schwarz X _ hXvan (M := M)
  set Pr := gnmProb n M (fun G => G.chromaticNumber ≤ (k : ℕ∞) ∧ z ≤ v3LSV n p G)
  have hs1 : ((Q - ε / 8) * E₁ * Ω.card) ^ 2 ≤ (gnmExp n M X) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by linarith) hE₁.le) hΩ.le) hfirst 2
  have hs2 := hs1.trans (hcs.trans (mul_le_mul_of_nonneg_right hS2 hPr0))
  have hpos : 0 < E₁ ^ 2 * (Ω.card : ℝ) ^ 2 := by positivity
  have hs3 : (Q - ε / 8) ^ 2 ≤ (Q + ε / 2) * Pr := by
    refine le_of_mul_le_mul_left ?_ hpos
    calc E₁ ^ 2 * (Ω.card : ℝ) ^ 2 * (Q - ε / 8) ^ 2 = ((Q - ε / 8) * E₁ * Ω.card) ^ 2 := by ring
      _ ≤ _ := hs2
      _ = _ := by ring
  by_contra hlt
  push Not at hlt
  have : (Q + ε / 2) * Pr ≤ (Q + ε / 2) * (Q - ε) :=
    mul_le_mul_of_nonneg_left hlt.le (by linarith)
  nlinarith only [hs3, this, hε, hQ0, mul_nonneg hQ0 hε.le, mul_pos hε hε]

end ChiGnpE2E
