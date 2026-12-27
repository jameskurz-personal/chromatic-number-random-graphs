module

public import ChiGnpE2E.V3RandomRoot
import Mathlib.Tactic

/-!
# The unexposed branch

When `T² / μ` is small for the cutoff itself, no exposure is needed: the cap
is `a`, the family is empty, and the deterministic zero `v3Z0` of the
unconditional potential is a centre for two-point concentration in both
models. No upper bound on the supply is assumed.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- With an impossible layer the fibre is the whole set of graphs. -/
theorem v3_trivial_fibre (n M : ℕ) :
    (graphsWithEdges n M).filter (fun G => v3Family G (n + 1) = ∅) = graphsWithEdges n M := by
  refine filter_true_of_mem fun G _ => ?_
  unfold v3Family
  rw [powersetCard_eq_empty.mpr (by rw [card_univ, Fintype.card_fin]; exact Nat.lt_succ_self n), filter_empty]

theorem v3_trivial_hit (n : ℕ) (T : Finset (Sym2 (Fin n))) : v3Hit n (n + 1) ∅ T := by
  intro C hC
  obtain ⟨S, hS, _⟩ := Finset.mem_image.mp hC
  rw [powersetCard_eq_empty.mpr (by rw [card_univ, Fintype.card_fin]; exact Nat.lt_succ_self n)] at hS
  simp at hS

/-- Mask counts over all graphs with `M` edges. -/
theorem v3_mask_all {n M : ℕ} (B : Finset (Sym2 (Fin n))) (hM : M ≤ (edgePairs n \ B).card) :
    v3MaskCount (graphsWithEdges n M) B = ((edgePairs n \ B).card.choose M : ℝ) := by
  have h := v3_mask_count (n := n) (a := n + 1) (M := M) (F := ∅) (empty_subset _) B
  rw [v3_trivial_fibre, biUnion_empty, empty_union] at h
  rw [h, fixedCardProb_eq_one_of_forall _ hM (fun T _ => v3_trivial_hit n T), mul_one]

/-- The unconditional first moment for the cap `a`. -/
theorem v3_uncond_lower {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    ∀ M : ℕ, |(M : ℝ) - p * n.choose 2| ≤ v3L n * Real.sqrt (p * n.choose 2) →
    ∀ k : ℕ, |(n : ℝ) / k - v3S0 n p| ≤ 5 / 4 → v3UncondPot n p k ≤ -(η * v3D n p) →
    ∑ f ∈ boundedColorings n k (v3ACut n p), v3MaskCount (graphsWithEdges n M) (monoEdges f) ≤
      δ * (graphsWithEdges n M).card * k.factorial := by
  obtain ⟨Λ₁, h1, hdens⟩ := v3_density
  obtain ⟨Λ₂, _, hJ⟩ := v3_J0_compare (show 0 < η / 2 by positivity)
  refine ⟨max Λ₁ (max Λ₂ (100 / (η * δ))), h1.trans (le_max_left _ _), fun n p h M hM k hk hpot => ?_⟩
  have hLη : 100 / (η * δ) ≤ v3L n := ((le_max_right _ _).trans (le_max_right _ _)).trans h.big
  rw [div_le_iff₀ (by positivity)] at hLη
  have hdens := hdens n p (h.mono (le_max_left _ _)) M hM ∅ (empty_subset _) (by simp) (by
    rw [card_empty, Nat.cast_zero]; have := h.L0; positivity)
  rw [biUnion_empty, Finset.sdiff_empty] at hdens
  replace hJ := hJ n p (h.mono ((le_max_left _ _).trans (le_max_right _ _))) _ M hdens
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have ha100 := h.a100
  have hD1 := h.D1
  have hs1 := h.s1
  have h1p : 0 < 1 - p := by linarith only [h.ph]
  obtain ⟨hk1, hk2⟩ := abs_le.mp hk
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hk1; simp at hk1; nlinarith only [hk1, hs1, hL4]
    · exact h0
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  set U := (edgePairs n).card with hU
  have hUM : 4 * M ≤ U := hdens.UM
  have hC₀ : (0 : ℝ) < (U.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hS : ((graphsWithEdges n M).card : ℝ) = (U.choose M : ℝ) := by
    have h2 := v3_mask_all (n := n) (M := M) ∅ (by rw [Finset.sdiff_empty]; omega)
    rwa [v3_mask_empty, Finset.sdiff_empty] at h2
  have hone : ∀ f ∈ boundedColorings n k (v3ACut n p), v3MaskCount (graphsWithEdges n M) (monoEdges f) ≤
      U.choose M * (Real.exp (-v3J0 n p + η / 2 * v3D n p) * (1 - p) ^ (∑ i, (colorClassFinset f i).card.choose 2)) := by
    intro f hf
    have hb : ∀ i, (colorClassFinset f i).card ≤ v3ACut n p := (mem_filter.mp hf).2
    have hmE : monoEdges f ⊆ edgePairs n := biUnion_subset.mpr fun i _ => indepEdges_subset_edgePairs _
    have hc : (monoEdges f).card = ∑ i, (colorClassFinset f i).card.choose 2 := card_monoEdges f
    set x := ∑ i, (colorClassFinset f i).card.choose 2
    have hconv := v3_convex_pairs hk0 f
    have hlow : (n : ℝ) * (v3S0 n p - 4) / 2 ≤ x := by
      have h1 := mul_le_mul_of_nonneg_left hk1 hn.le
      linarith only [hconv, h1, hn]
    have hhigh : (x : ℝ) ≤ n * (v3S0 n p + 4 * v3L n) / 2 := by
      have h1 : (x : ℝ) ≤ n * ((v3ACut n p : ℝ) - 1) / 2 := by
        change ((∑ i, (colorClassFinset f i).card.choose 2 : ℕ) : ℝ) ≤ _
        push_cast
        have h2 : ∀ i, ((colorClassFinset f i).card.choose 2 : ℝ) ≤ (colorClassFinset f i).card * (((v3ACut n p : ℝ) - 1) / 2) := by
          intro i
          rw [choose_two_cast, mul_div_assoc]
          have h3 : ((colorClassFinset f i).card : ℝ) ≤ v3ACut n p := by exact_mod_cast hb i
          exact mul_le_mul_of_nonneg_left (by linarith only [h3]) (Nat.cast_nonneg _)
        refine (sum_le_sum fun i _ => h2 i).trans ?_
        rw [← sum_mul]
        have h4 : ∑ i, ((colorClassFinset f i).card : ℝ) = n := by
          have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (f := f) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))
          rw [card_univ, Fintype.card_fin] at this
          exact_mod_cast this.symm
        rw [h4]; exact le_of_eq (by ring)
      have h2 := mul_le_mul_of_nonneg_left (show (v3ACut n p : ℝ) - 1 ≤ v3S0 n p + 4 * v3L n by linarith only [h.a2, h.H2, hL4]) hn.le
      linarith only [h1, h2]
    have hr := (hJ x hlow hhigh).2
    rw [div_le_iff₀ hC₀] at hr
    have hcard : (edgePairs n \ monoEdges f).card = U - x := by rw [card_sdiff_of_subset hmE, hc]
    have hle : v3MaskCount (graphsWithEdges n M) (monoEdges f) ≤ ((U - x).choose M : ℝ) := by
      by_cases hMx : M ≤ U - x
      · rw [v3_mask_all _ (by rw [hcard]; exact hMx), hcard]
      · -- too few free pairs: no graph avoids the mask
        have h0 : v3MaskCount (graphsWithEdges n M) (monoEdges f) = 0 := by
          unfold v3MaskCount
          rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
          intro G hG hd
          have h2 : G.edgeFinset ⊆ edgePairs n \ monoEdges f := subset_sdiff.mpr ⟨edgeFinset_subset_edgePairs G, hd.symm⟩
          have h3 := card_le_card h2
          rw [hcard, (mem_filter.mp hG).2] at h3
          exact hMx h3
        rw [h0]; exact Nat.cast_nonneg _
    refine hle.trans (hr.trans ?_)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hC₀.le
    have h2 : (1 - p) ^ x = Real.exp (-v3q p * x) := by
      unfold v3q; rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log h1p]
    rw [h2, ← Real.exp_add, Real.exp_le_exp]; linarith only
  refine (sum_le_sum hone).trans ?_
  rw [← mul_sum, ← mul_sum, hS]
  have hsum : ∑ f ∈ boundedColorings n k (v3ACut n p), (1 - p) ^ (∑ i, (colorClassFinset f i).card.choose 2) ≤
      k.factorial * Real.exp (v3SInt (v3ACut n p) (v3q p) n k) := by
    have h2 := gnpExp_unordered_truncated_le_exp_v3SInt (n := n) (k := k) (A₀ := v3ACut n p) h.pl1 (by omega) hk0
      (by have := h.n2; omega) (by linarith only [hk2, h.a1, h.H1, hL4])
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at h2
    unfold truncatedColoringCount at h2
    rw [gnpExp_coloringSubsetCount] at h2
    linarith only [h2]
  have h3 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (U.choose M : ℝ) * Real.exp (-v3J0 n p + η / 2 * v3D n p) by positivity)
  have h4 : Real.exp (-v3J0 n p + η / 2 * v3D n p) * Real.exp (v3SInt (v3ACut n p) (v3q p) n k) ≤ δ := by
    rw [← Real.exp_add]
    have h5 : -v3J0 n p + η / 2 * v3D n p + v3SInt (v3ACut n p) (v3q p) n k ≤ -(η / 2 * v3D n p) := by
      unfold v3UncondPot at hpot; linarith only [hpot]
    refine (Real.exp_le_exp.mpr h5).trans ?_
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h6 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (η / 2 * v3D n p)) hδ.le
    have h7 := mul_le_mul_of_nonneg_left (show v3L n ≤ 4 * v3D n p by
      have : v3L n ≤ v3L n ^ 3 := le_self_pow₀ (by linarith only [hL4]) (by norm_num)
      linarith only [this, hD1]) (show 0 ≤ η * δ by positivity)
    linarith only [h6, h7, hLη, hδ]
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (U.choose M : ℝ) * k.factorial by positivity)
  linarith only [h3, h5]

set_option maxHeartbeats 1600000 in
/-- The unconditional second-moment test for the cap `a`. -/
theorem v3_uncond_upper {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧
    ∀ n p, V3Loc Λ n p → ∀ M : ℕ, |(M : ℝ) - p * n.choose 2| ≤ v3L n * Real.sqrt (p * n.choose 2) →
    ∀ j : ℕ, 0 < j → |(n : ℝ) / j - v3S0 n p| ≤ 1 / 4 →
    (j * v3PiExtrap (v3ACut n p) (v3q p) ((n : ℝ) / j) (v3ACut n p)) ^ 2 ≤ ρ₀ * v3Mu n p (v3ACut n p) →
    η * v3D n p ≤ v3UncondPot n p j →
    ∃ A : Finset (Fin n → Fin j), 0 < ∑ f ∈ A, v3MaskCount (graphsWithEdges n M) (monoEdges f) ∧
      (graphsWithEdges n M).card * (∑ f ∈ A, ∑ g ∈ A, v3MaskCount (graphsWithEdges n M) (monoEdges f ∪ monoEdges g)) ≤
        (1 + δ) * (∑ f ∈ A, v3MaskCount (graphsWithEdges n M) (monoEdges f)) ^ 2 := by
  set e := δ / 40 with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 40 := by linarith only [he, hδ1]
  obtain ⟨Λ₂, h2', hdens⟩ := v3_density
  obtain ⟨Λ₅, _, hprof⟩ := v3_exists_profile
  obtain ⟨Λ₇, _, hfl⟩ := v3_first_lower (show 0 < η / 4 by positivity)
  obtain ⟨ρ₀, hρ₀, Λ₈, _, hfar⟩ := v3_far_numerics he0
  obtain ⟨Λ₁₀, _, hsz⟩ := v3_core_sizes (show (0 : ℝ) < 1 / 10000 by norm_num) (by norm_num)
  refine ⟨ρ₀, hρ₀, max Λ₂ (max Λ₅ (max Λ₇ (max Λ₈ (max Λ₁₀ (10 ^ 6 / (η * e)))))), h2'.trans (le_max_left _ _),
    fun n p h M hM j hj0 hj hR hpot => ?_⟩
  have hdens := hdens n p (h.mono (le_max_left _ _)) M hM ∅ (empty_subset _) (by simp) (by
    rw [card_empty, Nat.cast_zero]; have := h.L0; positivity)
  rw [biUnion_empty, Finset.sdiff_empty] at hdens
  have b2 := h.mono (le_max_right _ _)
  replace hprof := hprof n p (b2.mono (le_max_left _ _)) (v3ACut n p) (Or.inl rfl)
  have b3 := b2.mono (le_max_right _ _)
  replace hfl := hfl n p (b3.mono (le_max_left _ _)) _ M hdens (v3ACut n p) (Or.inl rfl)
  have b4 := b3.mono (le_max_right _ _)
  replace hfar := hfar n p (b4.mono (le_max_left _ _)) (v3ACut n p) (Or.inl rfl)
  have b5 := b4.mono (le_max_right _ _)
  replace hsz := hsz n p (b5.mono (le_max_left _ _)) (v3ACut n p) (Or.inl rfl)
  have hLη := (b5.mono (le_max_right _ _)).big
  clear b2 b3 b4 b5
  rw [div_le_iff₀ (by positivity)] at hLη
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have hn2 := h.n2
  have ha100 := h.a100
  have hD1 := h.D1
  have hq5 := h.q5
  have hq0 := h.q0
  set a := v3ACut n p with ha
  set D := v3D n p
  have hL6 : 10 ^ 6 ≤ v3L n := by
    have h2 : η * e ≤ 1 := by
      have := mul_le_mul hη1 he1 he0.le (by norm_num); linarith only [this]
    have := mul_le_mul_of_nonneg_left h2 hL.le; linarith only [this, hLη]
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hl1 : 1 ≤ j := hj0
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
  have hband : |(n : ℝ) / j - v3S0 n p| ≤ 1 / 2 := hj.trans (by norm_num)
  obtain ⟨b, hb⟩ := hprof n j le_rfl (by omega) hl1 (hband.trans (by norm_num))
  set G := ∑ i, (b i).choose 2 with hG
  let i₀ : Fin j := ⟨0, hl1⟩
  set U := (edgePairs n).card with hUdef
  have hUn : U = n.choose 2 := card_edgePairs n
  have hU1 := hdens.U1
  have hUM := hdens.UM
  have hrL : 10 * Real.sqrt (v3L n) ≤ v3L n := by
    have h2 : Real.sqrt (v3L n) * Real.sqrt (v3L n) = v3L n := Real.mul_self_sqrt hL.le
    have h3 : 10 ≤ Real.sqrt (v3L n) := Real.le_sqrt_of_sq_le (by linarith only [hL6])
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (v3L n))
    linarith only [h2, h4]
  let F : Finset (Finset (Fin n)) := ∅
  have hF1 : F.powersetCard 0 = {∅} := powersetCard_zero _
  have hmem : (∅ : Finset (Finset (Fin n))) ∈ F.powersetCard 0 := by rw [hF1]; exact mem_singleton_self _
  have hrest : v3Rest (∅ : Finset (Finset (Fin n))) = univ := by unfold v3Rest; simp
  have hcu : (univ : Finset (Fin n)).card = n := by rw [card_univ, Fintype.card_fin]
  have hcp : V3CorePt n p n j n U M :=
    { l1 := hl1, vn := le_rfl, vv := le_rfl, gap := by rw [sub_self]; positivity, band := hband, U1 := hU1,
      U2 := by rw [hUn]; exact (v3_choose_two_bounds hn2).2, Uv := hUn ▸ le_rfl, UM := by omega,
      dens := hdens.dens.trans (div_le_div_of_nonneg_right hrL hn.le) }
  have hB0 := hsz n j b hb n U M hcp
  have hcore : (v3Rest (∅ : Finset (Finset (Fin n))) ∩ v3Rest ∅).card = n := by rw [hrest, inter_self, hcu]
  have hszB : ∀ S₁ ∈ F.powersetCard 0, ∀ S₂ ∈ F.powersetCard 0,
      V3CoreB (1 / 10000) n p a n j (v3Rest S₁ ∩ v3Rest S₂).card U M b := by
    intro S₁ h₁ S₂ h₂
    rw [hF1, mem_singleton] at h₁ h₂
    rw [h₁, h₂, hcore]; exact hB0
  have hU0 : 0 < U := by
    have : (0 : ℝ) < U := lt_of_lt_of_le (by positivity) hU1
    exact_mod_cast this
  have h8G : 8 * G ≤ U := hB0.FU
  have hGU : M + (G + G) ≤ U := by omega
  let A : Finset (Finset (Fin n)) → Finset (Fin n → Option (Fin j)) := fun S => v3PC (v3Rest S) b
  set N := (v3PC (univ : Finset (Fin n)) b).card with hNdef
  have hN : ∀ S ∈ F.powersetCard 0, (v3PC (v3Rest S) b).card = N := by
    intro S hS; rw [hF1, mem_singleton] at hS; rw [hS, hrest]
  have hFe : F.biUnion id = ∅ := biUnion_empty
  obtain ⟨𝒜, h𝒜⟩ := v3_assemble (F := F) (l := j) (r := 0) (by simp [F]) (by simp [F]) (by omega) A
    (fun S _ g hg => (mem_v3PC.mp hg).1)
  have hq1pU : 0 < 1 - (M : ℝ) / U := by
    have h2 : (4 : ℝ) * M ≤ U := by exact_mod_cast hUM
    have h3 : (0 : ℝ) < U := by exact_mod_cast hU0
    rw [sub_pos, div_lt_one h3]; linarith only [h2, h3, Nat.cast_nonneg (α := ℝ) M]
  have hj3 : 3 ≤ j := by
    have h2 := Real.log_le_sub_one_of_pos hjr
    have h3 := hB0.l5
    have : (3 : ℝ) ≤ j := by linarith only [h2, h3]
    exact_mod_cast this
  have h3l1 : 3 / (j : ℝ) ≤ 1 := by rw [div_le_one hjr]; exact_mod_cast hj3
  set stab : ℝ := ((profileStabilizer b).card : ℝ)
  set E := stab * Real.exp (45 * ((n : ℝ) / j)) with hE
  have hpair := v3_pair_sum (F := F) (a := a) (r := 0) (b := b) (by simp [F]) (by simp [F]) i₀ A (fun S _ => Subset.refl _)
    (fun S _ g _ i => by rw [hFe, inter_empty, card_empty]; exact Nat.zero_le _)
    (U := U) (M := M) (m₂ := v3Cut n j) (G := G) (N := N) (B := 1 + e) (E := E) (w := 1) (q := -Real.log (1 - (M : ℝ) / U))
    (by linarith only [he0]) (by positivity) zero_le_one hj3 (by rw [one_pow]; exact pow_le_one₀ (by positivity) h3l1) hN rfl hGU hU0
    (fun d => by rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hq1pU])
    (fun S₁ h₁ S₂ h₂ g₁ hg₁ c hc1 _ τ₀ hτ₀ => hfar n j b hb _ U M (by
        rw [hF1, mem_singleton] at h₁ h₂; rw [h₁, h₂, hcore]; exact hcp) hR _ (fun i => by
      rw [v3Pull_card (v3Off_core inter_subset_left (mem_v3PC.mp hg₁).1) i₀, v3Off_cls, ← (mem_v3PC.mp hg₁).2 i]
      exact card_le_card Finset.sdiff_subset) c hc1 τ₀ hτ₀)
    (fun S₁ h₁ S₂ h₂ g₁ hg₁ A' hA' hnear => v3_near_numerics le_rfl hL6 hq5 hq0 i₀ hb hszB h₁ h₂ rfl rfl rfl hg₁
      (fun i => by rw [hFe, inter_empty, card_empty]; exact Nat.zero_le _) A' hA'
      (fun g _ i => by rw [hFe, inter_empty, card_empty]; exact Nat.zero_le _) hnear)
  set C₀ : ℝ := (U.choose M : ℝ) with hC₀
  set C₁ : ℝ := ((U - G).choose M : ℝ) with hC₁
  have hC₀p : 0 < C₀ := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hC₁p : 0 < C₁ := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hlabe : (∅ : Finset (Finset (Fin n))).biUnion indepEdges = ∅ := biUnion_empty
  have hprob1 : ∀ B : Finset (Sym2 (Fin n)), M ≤ (edgePairs n \ B).card → fixedCardProb (edgePairs n \ B) M (v3Hit n (n + 1) ∅) = 1 :=
    fun B hB => fixedCardProb_eq_one_of_forall _ hB fun T _ => v3_trivial_hit n T
  have hpmc : ∀ S ∈ F.powersetCard 0, ∀ g ∈ A S, (v3PMono g).card = G := fun S _ g hg => v3PMono_card hg
  obtain ⟨hW, hDb⟩ := v3_test_masks (n := n) (a := n + 1) (r := 0) (l := j) (M := M) (G := G) (e := e) (X := 1) (F := F) (empty_subset _) A hpmc
    (fun S _ g _ => by change Disjoint _ ((∅ : Finset (Finset (Fin n))).biUnion indepEdges); rw [hlabe]; exact disjoint_empty_right _)
    (by change _ ≤ (edgePairs n \ (∅ : Finset (Finset (Fin n))).biUnion indepEdges).card; rw [hlabe, Finset.sdiff_empty]; exact hGU)
    (fun S hS g hg => by
      change _ ≤ fixedCardProb (edgePairs n \ ((∅ : Finset (Finset (Fin n))).biUnion indepEdges ∪ v3PMono g)) M (v3Hit n (n + 1) ∅)
      rw [hlabe, empty_union, hprob1 _ (by rw [card_sdiff_of_subset (v3PMono_subset g), hpmc S hS g hg]; omega)]
      linarith only [he0])
    (fun S₁ h₁ g₁ hg₁ S₂ h₂ g₂ hg₂ => (fixedCardProb_le_one _ _ _).trans (by linarith only [he0])) 𝒜 h𝒜
  have hsets : (graphsWithEdges n M).filter (fun G' => v3Family G' (n + 1) = F) = graphsWithEdges n M := v3_trivial_fibre n M
  have hUe : (edgePairs n \ F.biUnion indepEdges).card = U := by
    change (edgePairs n \ (∅ : Finset (Finset (Fin n))).biUnion indepEdges).card = U
    rw [hlabe, Finset.sdiff_empty]
  rw [hsets, hUe] at hW hDb
  have hS : ((graphsWithEdges n M).card : ℝ) ≤ C₀ * ((1 + e) * 1) := by
    have h2 := v3_mask_all (n := n) (M := M) ∅ (by rw [Finset.sdiff_empty]; omega)
    rw [v3_mask_empty, Finset.sdiff_empty] at h2
    rw [h2]; change C₀ ≤ _
    have := mul_pos hC₀p he0
    linarith only [this]
  have hstab0 : 0 < stab := by
    have : Equiv.refl (Fin j) ∈ profileStabilizer b := mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨_, this⟩)
  have hfirst : stab * Real.exp (v3SInt a (v3q p) n j - v3J0 n p - η / 4 * D) ≤ N * (C₁ / C₀) := by
    have h2 := hfl univ (by rw [hcu]; linarith only [hsq0]) j b (by rw [hcu]; exact hb) hl1 (by rw [hcu]; exact hband.trans (by norm_num))
    rwa [hcu] at h2
  set Tot := ∑ S ∈ F.powersetCard 0, ((A S).card : ℝ) with hTot
  have hTotN : Tot = N := by
    rw [hTot, hF1, sum_singleton]; change ((v3PC (v3Rest ∅) b).card : ℝ) = N; rw [hrest]
  have hK : ((F.powersetCard 0).card : ℝ) = 1 := by rw [hF1, card_singleton, Nat.cast_one]
  have hηD : 10 ^ 5 * v3L n ^ 2 ≤ η * D := by
    have h2 := mul_le_mul_of_nonneg_left hD1 hη.le
    have h3 : 10 ^ 6 ≤ v3L n * η := by
      have h4 := mul_le_mul_of_nonneg_left (he1.trans (by norm_num : (1 : ℝ) / 40 ≤ 1)) (show 0 ≤ v3L n * η by positivity)
      linarith only [h4, hLη]
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (v3L n))
    linarith only [h2, h4, sq_nonneg (v3L n), show v3L n * η * v3L n ^ 2 = η * v3L n ^ 3 by ring]
  have hKN : (1 - e) * (((F.powersetCard 0).card : ℝ) * N) ≤ Tot := by
    rw [hK, one_mul, hTotN]
    have : (0 : ℝ) ≤ e * N := by positivity
    linarith only [this]
  have hEtot : E * (1 + 1) ^ F.card * (C₀ / C₁) ≤ e * Tot := by
    refine v3_beats_near (I := 0) (Q₀ := v3SInt a (v3q p) n j) (J := v3J0 n p) (D := D) (K := ((F.powersetCard 0).card : ℝ)) (N := (N : ℝ)) (L := v3L n) (η := η)
      he0 he1 hη1 hL6 hLη hstab0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hC₀p hC₁p (by rw [zero_add]; exact Real.one_le_exp hL.le) ?_ ?_ hKN hηD hfirst ?_
    · change ((1 : ℝ) + 1) ^ (∅ : Finset (Finset (Fin n))).card ≤ 3; simp
    · have h2 := hB0.geo.sU; linarith only [h2]
    · rw [zero_add, one_mul, hK, one_mul]
      have h2 : η * D + v3J0 n p ≤ v3SInt a (v3q p) n j := by unfold v3UncondPot at hpot; linarith only [hpot]
      refine (Real.exp_le_exp.mpr h2).trans (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by positivity)))
  have hTot0 : 0 < Tot := by
    have h2 : 0 < E * (1 + 1) ^ F.card * (C₀ / C₁) := by positivity
    exact pos_of_mul_pos_right (h2.trans_le hEtot) he0.le
  have hfinal := v3_second_final (δ := δ) (KN := ((F.powersetCard 0).card : ℝ) * N) (B := 1 + e) (E := E * (1 + 1) ^ F.card) (C₀ := C₀) (C₁ := C₁) (X := 1)
    (S := (graphsWithEdges n M).card) he0 (by linarith only [he]) he1 hTot0 hC₁p one_pos
    (sum_nonneg fun f _ => sum_nonneg fun g _ => Nat.cast_nonneg _) rfl hKN hEtot hS hW hDb (hpair.trans_eq (by ring))
  have hWpos : 0 < ∑ f ∈ 𝒜, v3MaskCount (graphsWithEdges n M) (monoEdges f) := by
    refine lt_of_lt_of_le ?_ hW
    have : 0 < 1 - e := by linarith only [he1]
    positivity
  exact ⟨𝒜, hWpos, hfinal⟩

/-- No independent set above the cutoff, uniformly over the edge window. -/
theorem v3_no_larger {p : ℕ → ℝ} (hp : V3Narrow p) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ M : ℕ,
    |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) →
    gnmProb n M (fun G => indepSetCount G (v3ACut n (p n) + 1) ≠ 0) ≤ δ := by
  obtain ⟨Λ₁, _, hdens⟩ := v3_density
  obtain ⟨Λ₂, _, hΛ₂⟩ := v3_poly_exp 6 (10 ^ 6) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hLL : Tendsto (fun n => Real.log (v3L n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [v3_loc hp Λ₁, v3_loc hp Λ₂, hLL.eventually_ge_atTop (4 / δ)] with n l₁ h hll
  intro M hM
  have hP := hΛ₂ _ h.big
  have hdens := hdens n (p n) l₁ M hM ∅ (empty_subset _) (by simp) (by
    rw [card_empty, Nat.cast_zero]; have := h.L0; positivity)
  rw [biUnion_empty, Finset.sdiff_empty, card_edgePairs] at hdens
  have hL := h.L0
  have hL4 := h.L4
  have hn := h.n0
  have hm2 := h.m2
  have ha5 := h.a3
  have hph := h.ph
  set a := v3ACut n (p n)
  have hsq : Real.sqrt n = Real.exp (1 / 2 * v3L n) := by
    conv_lhs => rw [h.nexp, ← Real.exp_half]
    congr 1; ring
  rw [← hsq] at hP
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL4])
  set N := n.choose 2
  have hUM := hdens.UM
  -- union bound
  have hunion : gnmProb n M (fun G => indepSetCount G (a + 1) ≠ 0) ≤
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard (a + 1), gnmProb n M (fun G => isIndepSet G S) := by
    have key : ∀ T : Finset (Finset (Fin n)), gnmProb n M (fun G => ∃ S ∈ T, isIndepSet G S) ≤ ∑ S ∈ T, gnmProb n M (fun G => isIndepSet G S) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [gnmProb]
      | insert S T hS ih =>
        rw [sum_insert hS]
        refine (gnmProb_mono _ _ (E₂ := fun G => isIndepSet G S ∨ ∃ S' ∈ T, isIndepSet G S') ?_).trans ((gnmProb_union_le _ _ _ _).trans (add_le_add le_rfl ih))
        rintro G ⟨S', hS', h'⟩
        rcases Finset.mem_insert.mp hS' with rfl | h2
        · exact Or.inl h'
        · exact Or.inr ⟨S', h2, h'⟩
    refine (gnmProb_mono _ _ ?_).trans (key _)
    intro G hG
    obtain ⟨S, hS⟩ := card_pos.mp (Nat.pos_of_ne_zero hG)
    exact ⟨S, (mem_filter.mp hS).1, (mem_filter.mp hS).2⟩
  refine hunion.trans ?_
  set m := (a + 1).choose 2
  have hmr : (m : ℝ) ≤ 50 * v3L n ^ 4 := by
    have h1 : (m : ℝ) ≤ ((a : ℝ) + 1) ^ 2 := by
      change (((a + 1).choose 2 : ℕ) : ℝ) ≤ _
      rw [choose_two_cast]; push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) a]
    have h2 := pow_le_pow_left₀ (by positivity) (show (a : ℝ) + 1 ≤ 6 * v3L n ^ 2 by linarith only [ha5, hpow1 2]) 2
    linarith only [h1, h2, show (6 * v3L n ^ 2) ^ 2 = 36 * v3L n ^ 4 by ring, hpow1 4]
  have hone : ∀ S ∈ (univ : Finset (Fin n)).powersetCard (a + 1), gnmProb n M (fun G => isIndepSet G S) ≤ (1 - p n) ^ m * 2 := by
    intro S hS
    rw [gnmProb_isIndepSet, (mem_powersetCard.mp hS).2]
    have hMr : (4 : ℝ) * M ≤ N := by exact_mod_cast hUM
    have hN0 : (0 : ℝ) < N := by
      refine lt_of_lt_of_le (by positivity) hdens.U1
    have hNpos : 0 < N := by exact_mod_cast hN0
    have h1 : ((N - m).choose M : ℝ) / (N.choose M : ℝ) ≤ (1 - (M : ℝ) / N) ^ m := by
      by_cases hMm : M + m ≤ N
      · have := v3_choose_step_pow (U := N) (M := M) (x := N) le_rfl hNpos m hMm
        exact this
      · rcases Nat.eq_zero_or_pos M with h0 | h0
        · rw [h0]; simp
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]
        refine pow_nonneg (sub_nonneg.mpr ?_) _
        rw [div_le_one hN0]; linarith only [hMr, Nat.cast_nonneg (α := ℝ) M]
    refine h1.trans ?_
    set d := 10 * Real.sqrt (v3L n) / n with hd
    have hr : Real.sqrt (v3L n) ≤ v3L n := by
      rw [Real.sqrt_le_left hL.le]; nlinarith only [hL4]
    have hmd : 2 * (m : ℝ) * d ≤ 1 / 2 := by
      have h2 : d ≤ 10 * v3L n / n := div_le_div_of_nonneg_right (by linarith only [hr]) hn.le
      have h3 := mul_le_mul hmr h2 (by positivity) (by positivity)
      have h4 : 50 * v3L n ^ 4 * (10 * v3L n / n) ≤ 1 / 4 := by
        rw [← mul_div_assoc, div_le_iff₀ hn]
        have h5 := mul_le_mul hP hP (by positivity) (Real.sqrt_nonneg _)
        rw [hss] at h5
        have h6 : v3L n ^ 5 ≤ v3L n ^ 12 := pow_le_pow_right₀ (by linarith only [hL4]) (by norm_num)
        linarith only [h5, h6, hpow1 12, show 10 ^ 6 * v3L n ^ 6 * (10 ^ 6 * v3L n ^ 6) = 10 ^ 12 * v3L n ^ 12 by ring]
      linarith only [h3, h4]
    have hd4 : d ≤ 1 / 4 := by
      have h2 : d ≤ 10 * v3L n / n := div_le_div_of_nonneg_right (by linarith only [hr]) hn.le
      refine h2.trans ?_
      rw [div_le_iff₀ hn]
      have h5 := mul_le_mul_of_nonneg_right hP (Real.sqrt_nonneg n)
      rw [hss] at h5
      have h6 : v3L n ≤ v3L n ^ 6 := le_self_pow₀ (by linarith only [hL4]) (by norm_num)
      have h7 := mul_le_mul_of_nonneg_left (show 1 ≤ Real.sqrt n by linarith only [hP, hpow1 6]) (show 0 ≤ 10 ^ 6 * v3L n ^ 6 by positivity)
      linarith only [h5, h6, h7, hL]
    have h2 := (v3_pow_compare hph (show (M : ℝ) / N ≤ 1 by rw [div_le_one hN0]; linarith only [hMr, Nat.cast_nonneg (α := ℝ) M])
      (by positivity) hd4 hdens.dens m).2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith only [hph]) _))
    refine (exp_le_one_add_add_sq (by positivity) (by linarith only [hmd])).trans ?_
    nlinarith only [hmd, show 0 ≤ 2 * (m : ℝ) * d by positivity]
  refine (sum_le_card_nsmul _ _ _ hone).trans ?_
  rw [nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
  have h2 : (n.choose (a + 1) : ℝ) * ((1 - p n) ^ m * 2) = 2 * v3Mu n (p n) (a + 1) := by unfold v3Mu; ring
  rw [h2]
  have h3 : 1 / Real.log (v3L n) ≤ δ / 4 := by
    have h4 : 0 < Real.log (v3L n) := lt_of_lt_of_le (by positivity) hll
    rw [div_le_iff₀ h4]
    rw [div_le_iff₀ hδ] at hll; linarith only [hll]
  linarith only [hm2, h3, hδ]

/-- **The unexposed branch.** Concentration in `[z₀ - ε, z₀ + 1 + ε]` around the deterministic zero. -/
theorem v3_unexposed_law {p : ℕ → ℝ} (hp : V3Narrow p) {l : Filter ℕ} (hl : l ≤ atTop)
    (hR : Tendsto (fun n => v3RProxy n (p n) (v3ACut n (p n))) l (𝓝 0)) (fixed : Bool) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => v3GraphLaw fixed n (p n) (fun G =>
      (v3Chi G : ℝ) < v3Z0 n (p n) - ε ∨ v3Z0 n (p n) + 1 + ε < (v3Chi G : ℝ))) l (𝓝 0) := by
  have hr := v3_regime_one_four hp
  refine Metric.tendsto_nhds.mpr fun ξ hξ => ?_
  set δ := min (ξ / 16) (1 / 8) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 8 := min_le_right _ _
  set ε' := min ε (1 / 2) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  obtain ⟨Λ₃, _, hlow⟩ := v3_uncond_lower (show 0 < ε' / 2 by positivity) hδ0
  obtain ⟨ρ₀, hρ₀, Λ₄, _, hupp⟩ := v3_uncond_upper (show 0 < ε' / 2 by positivity) (by linarith only [hε'1]) hδ0 (by linarith only [hδ1])
  obtain ⟨Λ₅, _, hgeo⟩ := v3_band_geometry
  obtain ⟨Λ₆, _, hΛ₆⟩ := v3_poly_exp 6 (10 ^ 6) (show (0 : ℝ) < 1 by norm_num)
  have hwin : ∀ᶠ n in l, ∀ M : ℕ, |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) →
      gnmProb n M (fun G => (v3Chi G : ℝ) < v3Z0 n (p n) - ε ∨ v3Z0 n (p n) + 1 + ε < (v3Chi G : ℝ)) ≤ 3 * δ := by
    filter_upwards [hl (v3Regime_saddle_band_asymp hr (1 / 4) (by norm_num) le_rfl), (v3_loc hp Λ₃).filter_mono hl,
      (v3_loc hp Λ₄).filter_mono hl, (v3_loc hp Λ₅).filter_mono hl, (v3_loc hp Λ₆).filter_mono hl,
      hR.eventually (Iio_mem_nhds (show 0 < ρ₀ / 2 by positivity)), (v3_no_larger hp hδ0).filter_mono hl]
      with n hS l₃ l₄ l₅ h hRn hα
    intro M hM
    obtain ⟨hlt, hstepS, _, _, ⟨z1, z2, z3, z4⟩, hπT⟩ := hS
    obtain ⟨hband, hlo, hhi⟩ := hgeo n (p n) l₅
    have hP := hΛ₆ _ h.big
    rw [one_mul, ← h.nexp] at hP
    have hL := h.L0
    have hL4 := h.L4
    have hn := h.n0
    have hD := h.D0
    have hs1 := h.s1
    have hs2 := h.s2
    have hmu := h.mu0
    set a := v3ACut n (p n) with ha
    set z := v3Z0 n (p n)
    set D := v3D n (p n)
    set s₀ := v3S0 n (p n)
    have hU : ∀ k : ℕ, v3BandLo n (p n) ≤ k → k < v3BandHi n (p n) → (1 - 1 / 4) * D ≤ v3UncondPot n (p n) (k + 1) - v3UncondPot n (p n) k ∧
        v3UncondPot n (p n) (k + 1) - v3UncondPot n (p n) k ≤ (1 + 1 / 4) * D := by
      intro k h1 h2
      have h3 := hstepS a (Or.inl rfl) k h1 h2.le
      unfold v3UncondPot
      constructor <;> linarith only [h3.1, h3.2]
    have hlogL1 : 1 ≤ Real.log (v3L n) := by
      rw [Real.le_log_iff_exp_le hL]; linarith only [Real.exp_one_lt_d9, hL4]
    have hsmall : 4 * Real.log (v3L n) / v3L n ≤ 1 / 4 := by
      rw [div_le_iff₀ hL]
      have h2 : Real.log (v3L n) = 2 * Real.log (Real.sqrt (v3L n)) := by rw [Real.log_sqrt hL.le]; ring
      have hr0 : 0 < Real.sqrt (v3L n) := Real.sqrt_pos.mpr hL
      have h3 := Real.log_le_sub_one_of_pos hr0
      have h4 : Real.sqrt (v3L n) * Real.sqrt (v3L n) = v3L n := Real.mul_self_sqrt hL.le
      have h5 : 100 ≤ Real.sqrt (v3L n) := Real.le_sqrt_of_sq_le (by linarith only [hL4])
      have h6 := mul_le_mul_of_nonneg_right h5 hr0.le
      linarith only [h2, h3, h4, h6, hr0]
    have hlo0 := (hband (v3BandLo n (p n)) le_rfl (by omega)).1
    have hlo0' : (0 : ℝ) < v3BandLo n (p n) := by exact_mod_cast hlo0
    have hz0 : 0 < z := lt_of_lt_of_le hlo0' z1
    have hnz : (n : ℝ) / z * z = n := div_mul_cancel₀ _ hz0.ne'
    have hs100 : 100 ≤ s₀ := by nlinarith only [hs1, hL4]
    have hzz := abs_le.mp (z4.trans (show 2 * Real.log (v3L n) / v3L n ≤ 1 / 8 by
      have : 2 * Real.log (v3L n) / v3L n = 1 / 2 * (4 * Real.log (v3L n) / v3L n) := by ring
      rw [this]; linarith only [hsmall]))
    have hpow1 : ∀ i : ℕ, 1 ≤ v3L n ^ i := fun i => one_le_pow₀ (by linarith only [hL4])
    -- the centre is large and away from the ends
    have hs0n : 64 * (s₀ + 1) * (s₀ + 1) ≤ n := by
      have h2 : s₀ + 1 ≤ 3 * v3L n ^ 2 := by linarith only [hs2, hpow1 2]
      have h3 := mul_le_mul h2 h2 (by linarith only [hs100]) (by positivity)
      have h4 : v3L n ^ 4 ≤ v3L n ^ 6 := pow_le_pow_right₀ (by linarith only [hL4]) (by norm_num)
      linarith only [h3, h4, hP, hpow1 6, show 3 * v3L n ^ 2 * (3 * v3L n ^ 2) = 9 * v3L n ^ 4 by ring]
    have hnsz : (n : ℝ) ≤ (s₀ + 1) * z := by
      have := mul_le_mul_of_nonneg_right (show (n : ℝ) / z ≤ s₀ + 1 by linarith only [hzz.2]) hz0.le
      rwa [hnz] at this
    have hzs : 64 * (s₀ + 1) ≤ z := by
      have h2 := hs0n.trans hnsz
      have h3 : (s₀ + 1) * (64 * (s₀ + 1)) ≤ (s₀ + 1) * z := by linarith only [h2]
      exact le_of_mul_le_mul_left h3 (by linarith only [hs100])
    have hend1 : (v3BandLo n (p n) : ℝ) + 4 ≤ z := by
      have h2 : (n : ℝ) / (s₀ + 1) ≤ z - 4 := by
        rw [div_le_iff₀ (by linarith only [hs100])]
        have h3 := mul_le_mul_of_nonneg_right hzz.2 hz0.le
        linarith only [h3, hnz, hzs, hz0]
      linarith only [h2, hlo]
    have hend2 : z + 4 ≤ v3BandHi n (p n) := by
      refine le_trans ?_ hhi
      rw [le_div_iff₀ (by linarith only [hs100])]
      have h3 := mul_le_mul_of_nonneg_right hzz.1 hz0.le
      linarith only [h3, hnz, hzs, hz0]
    -- integers next to the centre
    have hint : ∀ k : ℕ, |(k : ℝ) - z| ≤ 2 → v3BandLo n (p n) ≤ k ∧ k ≤ v3BandHi n (p n) ∧ 0 < k ∧ |(n : ℝ) / k - s₀| ≤ 4 * Real.log (v3L n) / v3L n := by
      intro k hk
      obtain ⟨k1, k2⟩ := abs_le.mp hk
      have hk0 : (0 : ℝ) < k := by linarith only [k1, hzs, hs100]
      refine ⟨by exact_mod_cast (by linarith only [k1, hend1] : (v3BandLo n (p n) : ℝ) ≤ k), by exact_mod_cast (by linarith only [k2, hend2] : (k : ℝ) ≤ v3BandHi n (p n)),
        by exact_mod_cast hk0, ?_⟩
      have h2 : |(n : ℝ) / k - n / z| ≤ 1 / v3L n := by
        have h3 : (n : ℝ) / k - n / z = n * (z - k) / (k * z) := by field_simp
        rw [h3, abs_div, abs_mul, abs_of_pos hn, abs_of_pos (mul_pos hk0 hz0), abs_sub_comm, div_le_div_iff₀ (mul_pos hk0 hz0) hL, one_mul]
        have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hn.le) hL.le
        refine h4.trans ?_
        have h5 : z / 2 ≤ k := by linarith only [k1, hzs, hs100]
        have h6 := mul_le_mul_of_nonneg_right h5 hz0.le
        have h7 := mul_le_mul_of_nonneg_right hnsz (show 0 ≤ 2 * v3L n by positivity)
        have h8 : 4 * v3L n * (s₀ + 1) ≤ z := by
          have h9 : (s₀ + 1) * (4 * v3L n * (s₀ + 1)) ≤ (s₀ + 1) * z := by
            refine le_trans ?_ hnsz
            have h10 : s₀ + 1 ≤ 3 * v3L n ^ 2 := by linarith only [hs2, hpow1 2]
            have h11 := mul_le_mul h10 h10 (by linarith only [hs100]) (by positivity)
            have h12 := mul_le_mul_of_nonneg_left h11 (show 0 ≤ 4 * v3L n by positivity)
            have h13 : v3L n ^ 5 ≤ v3L n ^ 6 := pow_le_pow_right₀ (by linarith only [hL4]) (by norm_num)
            linarith only [h12, h13, hP, hpow1 6, show 4 * v3L n * (3 * v3L n ^ 2 * (3 * v3L n ^ 2)) = 36 * v3L n ^ 5 by ring]
          exact le_of_mul_le_mul_left h9 (by linarith only [hs100])
        have h9 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ z / 2 by positivity)
        linarith only [h6, h7, h9]
      have h3 := abs_sub_le ((n : ℝ) / k) (n / z) s₀
      have h4 : 1 / v3L n ≤ Real.log (v3L n) / v3L n := div_le_div_of_nonneg_right hlogL1 hL.le
      have h5 : 4 * Real.log (v3L n) / v3L n = 2 * Real.log (v3L n) / v3L n + 2 * (Real.log (v3L n) / v3L n) := by ring
      have h6 : 0 ≤ Real.log (v3L n) / v3L n := by positivity
      rw [h5]; linarith only [h2, h3, h4, h6, z4]
    set k := ⌊z - ε'⌋₊
    set j := ⌈z + ε'⌉₊
    have hk1 : (k : ℝ) ≤ z - ε' := Nat.floor_le (by linarith only [hzs, hs100, hε'1])
    have hk2 : z - ε' < k + 1 := Nat.lt_floor_add_one _
    have hj1 : z + ε' ≤ j := Nat.le_ceil _
    have hj2 : (j : ℝ) < z + ε' + 1 := Nat.ceil_lt_add_one (by linarith only [hz0, hε'0])
    obtain ⟨kb1, kb2, _, kb4⟩ := hint k (by rw [abs_le]; constructor <;> linarith only [hk1, hk2, hε'0, hε'1])
    obtain ⟨jb1, jb2, jb3, jb4⟩ := hint j (by rw [abs_le]; constructor <;> linarith only [hj1, hj2, hε'0, hε'1])
    have hslope := fun {x y : ℝ} (u1 : (v3BandLo n (p n) : ℝ) ≤ x) (u2 : x ≤ y) (u3 : y ≤ (v3BandHi n (p n) : ℝ)) =>
      v3Pwl_slope_bounds (v3UncondPot n (p n)) (a := v3BandLo n (p n)) (b := v3BandHi n (p n)) hU u1 u2 u3
    have hPk : v3UncondPot n (p n) k ≤ -(ε' / 2 * D) := by
      have h1 := (hslope (x := (k : ℝ)) (y := z) (Nat.cast_le.mpr kb1) (by linarith only [hk1, hε'0]) z2).1
      rw [z3, v3Pwl_nat] at h1
      have h2 := mul_le_mul_of_nonneg_left (show ε' ≤ z - k by linarith only [hk1]) (show 0 ≤ (1 - 1 / 4) * D by positivity)
      have h4 : 0 < ε' * D := by positivity
      linarith only [h1, h2, h4]
    have hPj : ε' / 2 * D ≤ v3UncondPot n (p n) j := by
      have h1 := (hslope (x := z) (y := (j : ℝ)) z1 (by linarith only [hj1, hε'0]) (Nat.cast_le.mpr jb2)).1
      rw [z3, v3Pwl_nat] at h1
      have h2 := mul_le_mul_of_nonneg_left (show ε' ≤ j - z by linarith only [hj1]) (show 0 ≤ (1 - 1 / 4) * D by positivity)
      have h4 : 0 < ε' * D := by positivity
      linarith only [h1, h2, h4]
    have hlowt := hlow n (p n) l₃ M hM k (kb4.trans (hsmall.trans (by norm_num))) hPk
    -- the supply condition at `j`
    have hRj : (j * v3PiExtrap a (v3q (p n)) ((n : ℝ) / j) a) ^ 2 ≤ ρ₀ * v3Mu n (p n) a := by
      have hT0 : 0 < v3TProxy n (p n) a := by
        unfold v3TProxy
        exact mul_pos (div_pos hn (mul_pos h.s0 (Real.sqrt_pos.mpr (by have := h.H0; positivity)))) (Real.exp_pos _)
      have h1 := hπT a (Or.inl rfl) j jb1 jb2 jb4 a (by
        rw [abs_le]; constructor <;> linarith only [h.a1, h.a2, h.H1, h.H0, hL4])
      have h2 := (abs_le.mp h1)
      set x := (j : ℝ) * v3PiExtrap a (v3q (p n)) ((n : ℝ) / j) a
      set T := v3TProxy n (p n) a
      have h3 : x ≤ 5 / 4 * T := by
        have h4 : x / T ≤ 5 / 4 := by linarith only [h2.2]
        rwa [div_le_iff₀ hT0] at h4
      have h4 : 0 ≤ x := by
        have h5 : 0 ≤ x / T := by linarith only [h2.1]
        have := mul_nonneg h5 hT0.le
        rwa [div_mul_cancel₀ _ hT0.ne'] at this
      have h5 := pow_le_pow_left₀ h4 h3 2
      have h6 : T ^ 2 / v3Mu n (p n) a < ρ₀ / 2 := hRn
      rw [div_lt_iff₀ hmu] at h6
      linarith only [h5, h6, sq_nonneg T]
    obtain ⟨A, hA1, hA2⟩ := hupp n (p n) l₄ M hM j jb3 (jb4.trans hsmall) hRj hPj
    have hkn := (hband k kb1 (by omega)).2.1
    have hkn' : k ≤ n := by exact_mod_cast hkn
    -- moment test on all graphs
    have hf : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have ha2 : 2 ≤ a := by have := h.a100; omega
    have htest : V3MomentTests (graphsWithEdges n M) (fun G => indepSetCount G (a + 1) = 0 ∧
        ((v3Chi G : ℝ) < z - ε ∨ z + 1 + ε < (v3Chi G : ℝ))) δ := by
      refine ⟨fun G => (truncatedColoringCount G k a : ℝ) / k.factorial, fun G => (coloringSubsetCount A G : ℝ),
        fun _ _ => by positivity, ?_, ?_, by rwa [v3_mask_first], by rwa [v3_mask_second, v3_mask_first]⟩
      · rintro G hG ⟨hd, hl | hh⟩
        · left
          have hl' : (v3Chi G : ℝ) < (k : ℝ) + 1 := by linarith only [hl, hk2, hε'ε]
          have hc : v3Chi G < (k : ℤ) + 1 := by exact_mod_cast hl'
          have hcol := (v3_chi_le (k := k) (G := G)).mp (by omega)
          exact (one_le_div hf).mpr (Nat.cast_le.mpr (factorial_le_truncatedColoringCount_of_no_large_indep hkn' (by omega) hcol hd))
        · right
          have hh' : (j : ℝ) < v3Chi G := by linarith only [hh, hj2, hε'ε]
          by_contra hne
          have hpos : 0 < coloringSubsetCount A G := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hne)
          obtain ⟨f, hf⟩ := card_pos.mp hpos
          have hc : G.Colorable j := ⟨SimpleGraph.Coloring.mk f fun hadj => (mem_filter.mp hf).2 _ _ hadj⟩
          exact (not_le_of_gt hh') (by exact_mod_cast v3_chi_le.mpr hc)
      · rw [← sum_div, div_le_iff₀ hf]
        unfold truncatedColoringCount
        rwa [v3_mask_first]
    have hfail := v3_fiber_failure htest
    have hprob : gnmProb n M (fun G => indepSetCount G (a + 1) = 0 ∧ ((v3Chi G : ℝ) < z - ε ∨ z + 1 + ε < (v3Chi G : ℝ))) ≤ 2 * δ := by
      have hcard : ((graphsWithEdges n M).card : ℝ) = ((n.choose 2).choose M : ℝ) := by
        have hdens4 : M ≤ (edgePairs n \ (∅ : Finset (Sym2 (Fin n)))).card := by
          by_contra hneg
          -- the test sums are positive, so there is a graph with `M` edges
          have h0 : graphsWithEdges n M = ∅ := by
            refine Finset.eq_empty_of_forall_notMem fun G hG => hneg ?_
            rw [Finset.sdiff_empty, ← (mem_filter.mp hG).2]; exact card_le_card (edgeFinset_subset_edgePairs G)
          rw [h0] at hA1
          have h1 : ∑ f ∈ A, v3MaskCount (∅ : Finset (SimpleGraph (Fin n))) (monoEdges f) = 0 := sum_eq_zero fun f _ => by unfold v3MaskCount; simp
          rw [h1] at hA1; exact lt_irrefl _ hA1
        have h2 := v3_mask_all (n := n) (M := M) ∅ hdens4
        rwa [v3_mask_empty, Finset.sdiff_empty, card_edgePairs] at h2
      have hc0 : 0 ≤ ((n.choose 2).choose M : ℝ) := Nat.cast_nonneg _
      unfold gnmProb
      rw [hcard] at hfail
      refine div_le_of_le_mul₀ hc0 (by positivity) ?_
      refine le_trans (le_of_eq ?_) hfail
      congr!
    refine (gnmProb_mono _ _ (E₂ := fun G => indepSetCount G (a + 1) ≠ 0 ∨ (indepSetCount G (a + 1) = 0 ∧
      ((v3Chi G : ℝ) < z - ε ∨ z + 1 + ε < (v3Chi G : ℝ)))) ?_).trans ((gnmProb_union_le _ _ _ _).trans ?_)
    · intro G hG
      by_cases h0 : indepSetCount G (a + 1) = 0
      · exact Or.inr ⟨h0, hG⟩
      · exact Or.inl h0
    · linarith only [hα M hM, hprob]
  have hu := v3_window_transfer hr hl _ (show 0 < 3 * δ by positivity) (by linarith only [hδ1]) hwin fixed
  filter_upwards [hu, (v3_regime_prob hr).filter_mono hl] with n h1 hpn
  obtain ⟨b1, _⟩ := v3_law_union3 fixed hpn (E := fun G : SimpleGraph (Fin n) => (v3Chi G : ℝ) < v3Z0 n (p n) - ε ∨ v3Z0 n (p n) + 1 + ε < (v3Chi G : ℝ))
    (A := fun _ => True) (B := fun _ => True) (C := fun _ => True) (fun _ _ => Or.inl trivial)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg b1]
  have h4 : δ ≤ ξ / 16 := min_le_left _ _
  linarith only [h1, h4, hξ]

/-- Two-point concentration in the unexposed branch. -/
theorem v3_unexposed_two_point {p : ℕ → ℝ} (hp : V3Narrow p) {l : Filter ℕ} (hl : l ≤ atTop)
    (hR : Tendsto (fun n => v3RProxy n (p n) (v3ACut n (p n))) l (𝓝 0)) (fixed : Bool) :
    Tendsto (fun n => v3GraphLaw fixed n (p n) (fun G =>
      v3Chi G ≠ ⌊v3Z0 n (p n) + 1 / 2⌋ ∧ v3Chi G ≠ ⌊v3Z0 n (p n) + 1 / 2⌋ + 1)) l (𝓝 0) := by
  have h := v3_unexposed_law hp hl hR fixed (show (0 : ℝ) < 1 / 8 by norm_num)
  have hpr := (v3_regime_prob (v3_regime_one_four hp)).filter_mono hl
  have himp : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), v3Chi G ≠ ⌊v3Z0 n (p n) + 1 / 2⌋ ∧ v3Chi G ≠ ⌊v3Z0 n (p n) + 1 / 2⌋ + 1 →
      (v3Chi G : ℝ) < v3Z0 n (p n) - 1 / 8 ∨ v3Z0 n (p n) + 1 + 1 / 8 < (v3Chi G : ℝ) := by
    rintro n G ⟨h1, h2⟩
    set m := ⌊v3Z0 n (p n) + 1 / 2⌋
    have f1 : (m : ℝ) ≤ v3Z0 n (p n) + 1 / 2 := Int.floor_le _
    have f2 : v3Z0 n (p n) + 1 / 2 < m + 1 := Int.lt_floor_add_one _
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · left
      have h4 : v3Chi G ≤ m - 1 := by omega
      have h5 : (v3Chi G : ℝ) ≤ m - 1 := by exact_mod_cast h4
      linarith only [h5, f1]
    · right
      have h4 : m + 2 ≤ v3Chi G := by omega
      have h5 : (m : ℝ) + 2 ≤ v3Chi G := by exact_mod_cast h4
      linarith only [h5, f2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hpr] with n hn
    exact (v3_law_union3 fixed hn (A := fun _ => True) (B := fun _ => True) (C := fun _ => True) (fun _ _ => Or.inl trivial)).1
  · filter_upwards [hpr] with n hn
    cases fixed
    · exact gnpProb_mono hn.1 hn.2 (himp n)
    · exact gnmProb_mono _ _ (himp n)

end ChiGnpE2E
