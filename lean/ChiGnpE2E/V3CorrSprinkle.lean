module

public import ChiGnpE2E.V3CorrChi
public import ChiGnpE2E.V3TwoLayerLimit
import Mathlib.Tactic

/-!
# Two Densities and `G(n, m)` (`V3CorrSprinkle`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

General tools for Lemma 16.7 of Paper 13 v4 (transfer to `G(n, m)`):
* `gnp_sprinkle`: `G(n, r')` is the union of `G(n, r)` and an independent `G(n, δ)`, where
  `1 - r' = (1 - r)(1 - δ)`;
* `colorable_sprinkle`: every new edge inside a colour class costs at most one new colour;
* `chi_two_densities`: `P_r(χ ≤ k) ≤ P_{r'}(χ ≤ k + t) + P_r(α > a) + δ n a / t`;
* `mono_two_densities`: the same comparison for any graph function that decreases in the edge set;
* `gnm_sandwich`: `G(n, ⌊pN⌋)` lies between the densities `p ∓ 2 log L √(p / N)` with error `3 / log L`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Sprinkling -/

theorem pe_sprinkle {α : Type*} [DecidableEq α] (D : Finset α) {r r' δ : ℝ}
    (h : 1 - r' = (1 - r) * (1 - δ)) (f : Finset α → ℝ) :
    prodExp D (fun _ => r') f
      = prodExp D (fun _ => r) (fun T => prodExp D (fun _ => δ) (fun S => f (T ∪ S))) := by
  induction D using Finset.induction_on generalizing f with
  | empty => simp [pe_empty]
  | insert W D hW ih =>
    have e1 : ∀ T : Finset α, prodExp (insert W D) (fun _ => δ) (fun S => f (T ∪ S))
        = (1 - δ) * prodExp D (fun _ => δ) (fun S => f (T ∪ S))
          + δ * prodExp D (fun _ => δ) (fun S => f (insert W (T ∪ S))) := by
      intro T
      rw [pe_insert hW]
      simp only [Finset.union_insert]
    have e2 : ∀ T : Finset α, prodExp (insert W D) (fun _ => δ) (fun S => f (insert W T ∪ S))
        = prodExp D (fun _ => δ) (fun S => f (insert W (T ∪ S))) := by
      intro T
      rw [pe_insert hW]
      simp only [Finset.union_insert, Finset.insert_union, Finset.insert_idem]
      ring
    rw [pe_insert hW, pe_insert hW, ih f, ih (fun Y => f (insert W Y))]
    simp only [e2]
    simp only [e1]
    rw [pe_add, pe_mul, pe_mul]
    have hr : r' = r + δ - r * δ := by linarith
    rw [hr]; ring

theorem gnpExp_eq_pe {n : ℕ} (r : ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    gnpExp n r f = prodExp (edgePairs n) (fun _ => r) (fun T => f (graphOfFinset T)) := by
  rw [gnpExp_eq_powersetExp, pe_uniform (c := r) (fun _ _ => rfl)]

/-- `G(n, r')` as the union of `G(n, r)` and `G(n, δ)`. -/
theorem gnp_sprinkle {n : ℕ} {r r' δ : ℝ} (h : 1 - r' = (1 - r) * (1 - δ))
    (f : SimpleGraph (Fin n) → ℝ) :
    gnpExp n r' f = prodExp (edgePairs n) (fun _ => r) (fun T =>
      prodExp (edgePairs n) (fun _ => δ) (fun S => f (graphOfFinset (T ∪ S)))) := by
  rw [gnpExp_eq_pe, pe_sprinkle _ h]

theorem p01 {α : Type*} [DecidableEq α] (D : Finset α) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    Prob01 D (fun _ => r) := fun _ _ => ⟨h0, h1⟩

theorem graphOfFinset_mono {n : ℕ} {S T : Finset (Sym2 (Fin n))} (h : S ⊆ T) :
    graphOfFinset S ≤ graphOfFinset T := SimpleGraph.fromEdgeSet_mono (by exact_mod_cast h)

/-- **Comparison of two densities for a decreasing function.** If `X` decreases in the edge set, then
`P_r(X ≥ y + t) ≤ P_{r'}(X ≥ y) + (E_r X - E_{r'} X) / t` for `r ≤ r'`. -/
theorem mono_two_densities {n : ℕ} {r r' δ : ℝ} (h : 1 - r' = (1 - r) * (1 - δ)) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1) {X : SimpleGraph (Fin n) → ℝ}
    (hX : ∀ G₁ G₂ : SimpleGraph (Fin n), G₁ ≤ G₂ → X G₂ ≤ X G₁) {y t : ℝ} (ht : 0 < t) :
    gnpProb n r (fun G => y + t ≤ X G)
      ≤ gnpProb n r' (fun G => y ≤ X G) + (gnpExp n r X - gnpExp n r' X) / t := by
  have e1 : ∀ g : SimpleGraph (Fin n) → ℝ, gnpExp n r g = prodExp (edgePairs n) (fun _ => r) (fun T =>
      prodExp (edgePairs n) (fun _ => δ) (fun _ => g (graphOfFinset T))) := by
    intro g; rw [gnpExp_eq_pe]; simp only [pe_const]
  rw [gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator, e1, e1, gnp_sprinkle h, gnp_sprinkle h,
    ← pe_sub, div_eq_inv_mul, ← pe_mul, ← pe_add]
  refine pe_mono (p01 _ hr0 hr1) fun T _ => ?_
  rw [← pe_sub, ← pe_mul, ← pe_add]
  refine pe_mono (p01 _ hd0 hd1) fun S _ => ?_
  have h1 := hX _ _ (graphOfFinset_mono (Finset.subset_union_left (s₁ := T) (s₂ := S)))
  have ht' := inv_pos.mpr ht
  have h2 : 0 ≤ t⁻¹ * (X (graphOfFinset T) - X (graphOfFinset (T ∪ S))) :=
    mul_nonneg ht'.le (by linarith)
  split_ifs with h3 h4 h4
  · linarith
  · have h5 : 1 ≤ t⁻¹ * (X (graphOfFinset T) - X (graphOfFinset (T ∪ S))) := by
      rw [← div_eq_inv_mul, le_div_iff₀ ht]; linarith [not_le.mp h4]
    linarith
  · linarith
  · linarith

/-! ### Part 2: New edges and new colours -/

theorem colorable_one_edge {n m : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Colorable m) (e : Sym2 (Fin n)) :
    (G ⊔ SimpleGraph.fromEdgeSet {e}).Colorable (m + 1) := by
  obtain ⟨C⟩ := hG
  induction e using Sym2.ind with
  | _ u v =>
  let c : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Coloring (Option (Fin m)) :=
    SimpleGraph.Coloring.mk (fun x => if x = u then none else some (C x)) (by
      intro x y hxy
      have hne := hxy.ne
      by_cases hx : x = u
      · have hy : y ≠ u := fun h => hne (hx.trans h.symm)
        simp [hx, hy]
      · by_cases hy : y = u
        · simp [hx, hy]
        · simp only [hx, hy, ite_false, ne_eq, Option.some.injEq]
          rcases SimpleGraph.sup_adj _ _ _ _ |>.mp hxy with h | h
          · exact C.valid h
          · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h
            rcases h.1 with h | h
            · exact absurd h.1 hx
            · exact absurd h.2 hy)
  have := c.colorable
  simpa using this

theorem colorable_edges {n m : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Colorable m)
    (B : Finset (Sym2 (Fin n))) : (G ⊔ graphOfFinset B).Colorable (m + B.card) := by
  induction B using Finset.induction_on with
  | empty => simpa [graphOfFinset] using hG
  | insert e B he ih =>
    have h := colorable_one_edge ih e
    rw [Finset.card_insert_of_notMem he, ← add_assoc]
    refine h.mono_left ?_
    unfold graphOfFinset
    rw [sup_assoc, ← SimpleGraph.fromEdgeSet_union, Finset.coe_insert]
    exact sup_le_sup_left (SimpleGraph.fromEdgeSet_mono (by
      intro x hx; rcases hx with rfl | hx
      · exact Or.inr rfl
      · exact Or.inl hx)) _

/-- New edges inside the classes of a proper coloring cost at most one color each. -/
theorem colorable_sprinkle {n k : ℕ} {T S : Finset (Sym2 (Fin n))} (hS : S ⊆ edgePairs n)
    (σ : Fin n → Fin k) (hσ : isProperMap (graphOfFinset T) σ) :
    (graphOfFinset (T ∪ S)).Colorable (k + (S ∩ monoEdges σ).card) := by
  have h1 : (graphOfFinset T ⊔ graphOfFinset (S \ monoEdges σ)).Colorable k := by
    refine ⟨SimpleGraph.Coloring.mk σ fun {u v} huv => ?_⟩
    rcases (SimpleGraph.sup_adj _ _ _ _).mp huv with h | h
    · exact hσ u v h
    · have hp : isProperMap (graphOfFinset (S \ monoEdges σ)) σ := by
        rw [isProperMap_iff_disjoint_monoEdges,
          edgeFinset_graphOfFinset (Finset.sdiff_subset.trans hS)]
        exact Finset.disjoint_sdiff
      exact hp u v h
  refine (colorable_edges h1 (S ∩ monoEdges σ)).mono_left ?_
  unfold graphOfFinset
  rw [← SimpleGraph.fromEdgeSet_union, ← SimpleGraph.fromEdgeSet_union]
  refine SimpleGraph.fromEdgeSet_mono ?_
  intro x hx
  simp only [Finset.coe_union, Finset.coe_sdiff, Finset.coe_inter, Set.mem_union, Set.mem_sdiff,
    Set.mem_inter_iff, Finset.mem_coe] at hx ⊢
  tauto

/-- If all classes have at most `a` vertices, there are at most `n a` pairs inside the classes. -/
theorem card_mono_le {n k a : ℕ} (σ : Fin n → Fin k) (h : ∀ c, (colorClassFinset σ c).card ≤ a) :
    (monoEdges σ).card ≤ n * a := by
  unfold monoEdges
  calc _ ≤ ∑ c : Fin k, (indepEdges (colorClassFinset σ c)).card := Finset.card_biUnion_le
    _ ≤ ∑ c : Fin k, (colorClassFinset σ c).card * a := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [card_indepEdges, Nat.choose_two_right]
        refine (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (h c)))
    _ = n * a := by
        rw [← Finset.sum_mul]
        congr 1
        have h2 := Finset.card_eq_sum_card_fiberwise (f := σ) (s := (Finset.univ : Finset (Fin n)))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        rw [Finset.card_univ, Fintype.card_fin] at h2
        exact h2.symm

/-- **Comparison of `χ` at two densities.** -/
theorem chi_two_densities {n a : ℕ} {r r' δ : ℝ} (h : 1 - r' = (1 - r) * (1 - δ)) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1) (k : ℕ) {t : ℕ} (ht : 0 < t) :
    gnpProb n r (fun G => G.chromaticNumber ≤ (k : ℕ∞))
      ≤ gnpProb n r' (fun G => G.chromaticNumber ≤ ((k + t : ℕ) : ℕ∞))
        + v3Mu n r (a + 1) + δ * (n * a) / t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have e1 : ∀ g : SimpleGraph (Fin n) → ℝ, gnpExp n r g = prodExp (edgePairs n) (fun _ => r) (fun T =>
      g (graphOfFinset T)) := fun g => gnpExp_eq_pe r g
  rw [gnpProb_eq_exp_indicator, gnpProb_eq_exp_indicator, v3Mu_eq_gnpExp, e1, e1, gnp_sprinkle h, ← pe_add,
    ← pe_const (edgePairs n) (fun _ => r) (δ * (n * a) / t), ← pe_add]
  refine pe_mono (p01 _ hr0 hr1) fun T _ => ?_
  have hn : 0 ≤ prodExp (edgePairs n) (fun _ => δ) (fun S =>
      @ite ℝ ((graphOfFinset (T ∪ S)).chromaticNumber ≤ ((k + t : ℕ) : ℕ∞)) (Classical.propDecidable _) 1 0) :=
    pe_nonneg (p01 _ hd0 hd1) fun S _ => by split_ifs <;> norm_num
  have hc0 : (0 : ℝ) ≤ indepSetCount (graphOfFinset T) (a + 1) := Nat.cast_nonneg _
  have hq0 : 0 ≤ δ * (n * a) / t := by positivity
  split_ifs with hk
  swap
  · linarith
  by_cases hbig : 1 ≤ indepSetCount (graphOfFinset T) (a + 1)
  · have : (1 : ℝ) ≤ indepSetCount (graphOfFinset T) (a + 1) := by exact_mod_cast hbig
    linarith
  -- a coloring with small classes
  obtain ⟨C⟩ : (graphOfFinset T).Colorable k := (chromaticNumber_le_iff_colorable_bridge _).mp hk
  have hσ : isProperMap (graphOfFinset T) (fun x => C x) := fun u v huv => C.valid huv
  set σ : Fin n → Fin k := fun x => C x with hσd
  have hcl : ∀ c, (colorClassFinset σ c).card ≤ a := by
    intro c
    by_contra hlt
    obtain ⟨W, hW1, hW2⟩ := Finset.exists_subset_card_eq (show a + 1 ≤ (colorClassFinset σ c).card by omega)
    refine hbig ?_
    unfold indepSetCount
    refine Finset.card_pos.mpr ⟨W, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, hW2⟩, fun u hu v hv huv => hσ u v huv ?_⟩
    have hu' := hW1 hu
    have hv' := hW1 hv
    simp only [colorClassFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu' hv'
    rw [hu', hv']
  have hI := card_mono_le σ hcl
  -- Markov for the number of new edges inside the classes
  have hE : prodExp (edgePairs n) (fun _ => δ) (fun S => ((S ∩ monoEdges σ).card : ℝ)) ≤ δ * (n * a) := by
    have e2 : ∀ S, S ⊆ edgePairs n → ((S ∩ monoEdges σ).card : ℝ)
        = ∑ W ∈ S, (if W ∈ monoEdges σ then (1 : ℝ) else 0) := by
      intro S _
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [pe_congr e2, pe_lin, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.inter_eq_right.mpr (monoEdges_subset_edgePairs σ)]
    refine mul_le_mul_of_nonneg_left ?_ hd0
    exact_mod_cast hI
  have key : (1 : ℝ) - prodExp (edgePairs n) (fun _ => δ) (fun S => ((S ∩ monoEdges σ).card : ℝ)) / t
      ≤ prodExp (edgePairs n) (fun _ => δ) (fun S =>
        @ite ℝ ((graphOfFinset (T ∪ S)).chromaticNumber ≤ ((k + t : ℕ) : ℕ∞)) (Classical.propDecidable _) 1 0) := by
    have e3 : (1 : ℝ) - prodExp (edgePairs n) (fun _ => δ) (fun S => ((S ∩ monoEdges σ).card : ℝ)) / t
        = prodExp (edgePairs n) (fun _ => δ) (fun S => 1 - (t : ℝ)⁻¹ * ((S ∩ monoEdges σ).card : ℝ)) := by
      rw [pe_sub, pe_const, pe_mul, div_eq_inv_mul]
    rw [e3]
    refine pe_mono (p01 _ hd0 hd1) fun S hS => ?_
    have h0 : (0 : ℝ) ≤ (t : ℝ)⁻¹ * ((S ∩ monoEdges σ).card : ℝ) := by positivity
    split_ifs with hc
    · linarith
    · have h2 : t < (S ∩ monoEdges σ).card := by
        by_contra hlt
        refine hc ((chromaticNumber_le_iff_colorable_bridge _).mpr ?_)
        exact (colorable_sprinkle hS σ hσ).mono (by omega)
      have h3 : (1 : ℝ) ≤ (t : ℝ)⁻¹ * ((S ∩ monoEdges σ).card : ℝ) := by
        rw [← div_eq_inv_mul, le_div_iff₀ ht', one_mul]; exact_mod_cast h2.le
      linarith
  have h4 := div_le_div_of_nonneg_right hE ht'.le
  linarith

/-! ### Part 3: `G(n, m)` between two densities -/

/-- **Finite sandwich.** `G(n, ⌊pN⌋)` lies between two densities up to `3 / log L` for decreasing events. -/
theorem gnm_sandwich {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hL : Real.exp 1 ≤ v3L n)
    (hN : 1 ≤ p * (n.choose 2 : ℝ)) (hlo0 : 0 ≤ v3PLo n p) (hhi1 : v3PHi n p ≤ 1)
    (E : SimpleGraph (Fin n) → Prop) (hE : ∀ G₁ G₂ : SimpleGraph (Fin n), G₁ ≤ G₂ → E G₂ → E G₁) :
    gnmProb n (v3EdgeCount n p) E ≤ gnpProb n (v3PLo n p) E + 3 / Real.log (v3L n) ∧
    gnpProb n (v3PHi n p) E - 3 / Real.log (v3L n) ≤ gnmProb n (v3EdgeCount n p) E := by
  have hl1 : 1 ≤ Real.log (v3L n) := by
    rw [Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hL)]; exact hL
  have hl0 : 0 < Real.log (v3L n) := by linarith
  have hN0 : 0 < (n.choose 2 : ℝ) := by
    by_contra h
    have : (n.choose 2 : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [this] at hN; linarith
  have hpN : 0 < p * (n.choose 2 : ℝ) := mul_pos hp0 hN0
  set d := Real.log (v3L n) * Real.sqrt (p * (n.choose 2 : ℝ)) with hd
  have hroot : Real.sqrt (p / (n.choose 2 : ℝ)) * (n.choose 2 : ℝ)
      = Real.sqrt (p * (n.choose 2 : ℝ)) := by
    have h1 : p * (n.choose 2 : ℝ) = p / (n.choose 2 : ℝ) * (n.choose 2 : ℝ) ^ 2 := by field_simp
    rw [h1, Real.sqrt_mul (div_nonneg hp0.le hN0.le), Real.sqrt_sq hN0.le]
  have hlo : v3PLo n p * (n.choose 2 : ℝ) = p * (n.choose 2 : ℝ) - 2 * d := by
    unfold v3PLo; rw [hd, ← hroot]; ring
  have hhi : v3PHi n p * (n.choose 2 : ℝ) = p * (n.choose 2 : ℝ) + 2 * d := by
    unfold v3PHi; rw [hd, ← hroot]; ring
  have hsq1 : 1 ≤ Real.sqrt (p * (n.choose 2 : ℝ)) := Real.one_le_sqrt.mpr hN
  have hd1 : 1 ≤ d := by rw [hd]; nlinarith
  have hd_pos : 0 < d := by linarith
  have hhi0 : 0 ≤ v3PHi n p := by unfold v3PHi; positivity
  have hlo1 : v3PLo n p ≤ 1 := by
    have : 0 ≤ 2 * Real.log (v3L n) * Real.sqrt (p / (n.choose 2 : ℝ)) := by positivity
    unfold v3PLo; linarith
  set m := v3EdgeCount n p with hm
  have hm1 : (m : ℝ) ≤ p * (n.choose 2 : ℝ) := Nat.floor_le hpN.le
  have hm2 : p * (n.choose 2 : ℝ) - 1 < (m : ℝ) := by
    have : p * (n.choose 2 : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hmN : m ≤ (edgePairs n).card := by
    rw [card_edgePairs]
    have h1 : (m : ℝ) ≤ (n.choose 2 : ℝ) := hm1.trans (mul_le_of_le_one_left hN0.le hp1)
    exact_mod_cast h1
  have hE' : ∀ T₁ ⊆ edgePairs n, ∀ T₂ ⊆ edgePairs n, T₁ ⊆ T₂ →
      E (graphOfFinset T₂) → E (graphOfFinset T₁) := fun T₁ _ T₂ _ h12 => hE _ _ (graphOfFinset_mono h12)
  have hsw := fixedCardProb_sandwich_of_antitone (edgePairs n) hmN hlo0 hlo1 hhi0 hhi1
    (E := fun T => E (graphOfFinset T)) hE'
  rw [fixedCardProb_edgePairs_eq_gnmProb, powersetProb_edgePairs_eq_gnpProb,
    powersetProb_edgePairs_eq_gnpProb] at hsw
  have htail : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → r * (n.choose 2 : ℝ) ≤ 3 * d * Real.sqrt (p * (n.choose 2 : ℝ)) →
      gnpProb n r (fun G => d ≤ |(G.edgeFinset.card : ℝ) - r * (n.choose 2 : ℝ)|)
        ≤ 3 / Real.log (v3L n) := by
    intro r hr0 hr1 hr
    refine (gnpProb_edgeCard_dev_chebyshev hr0 hr1 hd_pos).trans ?_
    rw [div_le_div_iff₀ (by positivity) hl0]
    have h1 : r * (1 - r) * (n.choose 2 : ℝ) ≤ 3 * d * Real.sqrt (p * (n.choose 2 : ℝ)) := by
      refine le_trans ?_ hr
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr0 (by linarith)) hN0.le
    have h2 := mul_le_mul_of_nonneg_right h1 hl0.le
    refine h2.trans (le_of_eq ?_)
    rw [hd]; ring
  have hs0 := Real.sq_sqrt hpN.le
  have hconv : ∀ (r : ℝ) (A : ℕ → Prop), powersetProb (edgePairs n) r (fun T => A T.card)
      = gnpProb n r (fun G => A G.edgeFinset.card) := by
    intro r A
    rw [← powersetProb_edgePairs_eq_gnpProb]
    refine powersetProb_congr fun T hT => ?_
    rw [edgeFinset_graphOfFinset (Finset.mem_powerset.mp hT)]
  have hdS : p * (n.choose 2 : ℝ) ≤ d * Real.sqrt (p * (n.choose 2 : ℝ)) := by
    rw [hd, mul_assoc, ← pow_two, hs0]; nlinarith
  have hdS2 : d ≤ d * Real.sqrt (p * (n.choose 2 : ℝ)) := le_mul_of_one_le_right hd_pos.le hsq1
  have ht1 : powersetProb (edgePairs n) (v3PLo n p) (fun T => m < T.card) ≤ 3 / Real.log (v3L n) := by
    rw [hconv (v3PLo n p) (fun c => m < c)]
    refine (gnpProb_mono hlo0 hlo1 fun G hG => ?_).trans
      (htail _ hlo0 hlo1 (by rw [hlo]; linarith))
    refine le_trans ?_ (le_abs_self _)
    have h1 : (m : ℝ) < (G.edgeFinset.card : ℝ) := by exact_mod_cast hG
    rw [hlo]; linarith
  have ht2 : powersetProb (edgePairs n) (v3PHi n p) (fun T => T.card < m) ≤ 3 / Real.log (v3L n) := by
    rw [hconv (v3PHi n p) (fun c => c < m)]
    refine (gnpProb_mono hhi0 hhi1 fun G hG => ?_).trans
      (htail _ hhi0 hhi1 (by rw [hhi]; linarith))
    have h0 := neg_abs_le ((G.edgeFinset.card : ℝ) - v3PHi n p * (n.choose 2 : ℝ))
    refine le_trans ?_ (by linarith :
      v3PHi n p * (n.choose 2 : ℝ) - (G.edgeFinset.card : ℝ)
        ≤ |(G.edgeFinset.card : ℝ) - v3PHi n p * (n.choose 2 : ℝ)|)
    have h1 : (G.edgeFinset.card : ℝ) < (m : ℝ) := by exact_mod_cast hG
    rw [hhi]; linarith
  exact ⟨hsw.1.trans (by linarith), le_trans (by linarith) hsw.2⟩

end ChiGnpE2E.Corr
