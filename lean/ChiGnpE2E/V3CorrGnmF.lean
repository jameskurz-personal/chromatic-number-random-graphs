module

public import ChiGnpE2E.V3CorrGnm
public import ChiGnpE2E.V3CorrTilt
import Mathlib.Tactic

/-!
# The Matching Sum in `G(n, m)` (`V3CorrGnmF`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Lemma 16.7 of Paper 13 v4 for `𝔉_k`. The label sizes, the weights and both cutoffs are frozen at the
density `p`; only the availability of the labels changes with the graph.
* `SZ.Phi_outer`: (194), the mean of `log R` changes by at most `n^κ L^9` between the outer densities;
* `SZ.cutoff_lo`: the annealed tail survives at the lower outer density;
* `SZ.F_outer`, `SZ.F_gnm`: the comparison of `𝔉_k` in `G(n, p)` and `G(n, ⌊pN⌋)`.
Here `n^κ` is any bound for the fitting price: `κ = 0.002` always, and `κ = 5 / H³ → 0` if `H → ∞`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: General lemmas -/

/-- Fewer labels: the logarithm drops by at most the total price of the lost labels. -/
theorem log_flZ_drop {n m : ℕ} {w : Finset (Finset (Fin n)) → ℝ} {Λ : Finset (Finset (Fin n))}
    {Pr : Finset (Fin n) → ℝ} (H : Priced m w Λ Pr) {X' X : Finset (Finset (Fin n))} (h : X' ⊆ X)
    (hX : X ⊆ Λ) :
    Real.log (flZ m w X) - Real.log (flZ m w X') ≤ ∑ W ∈ X \ X', Pr W := by
  have h1 := flZ_union_le H (h.trans hX) (Finset.sdiff_subset.trans hX : X \ X' ⊆ Λ)
  rw [Finset.union_sdiff_of_subset h] at h1
  have p1 := flZ_pos (m := m) H.pos X
  have p2 := flZ_pos (m := m) H.pos X'
  have h2 := Real.log_le_log p1 h1
  rw [Real.log_mul p2.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  linarith

/-- The mean of a decreasing function decreases in the density. -/
theorem gnpExp_anti_dens {n : ℕ} {r r' δ : ℝ} (h : 1 - r' = (1 - r) * (1 - δ)) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1) {X : SimpleGraph (Fin n) → ℝ}
    (hX : ∀ G₁ G₂ : SimpleGraph (Fin n), G₁ ≤ G₂ → X G₂ ≤ X G₁) : gnpExp n r' X ≤ gnpExp n r X := by
  rw [gnp_sprinkle h, gnpExp_eq_pe]
  refine pe_mono (p01 _ hr0 hr1) fun T _ => ?_
  rw [← pe_const (edgePairs n) (fun _ => δ) (X (graphOfFinset T))]
  exact pe_mono (p01 _ hd0 hd1) fun S _ => hX _ _ (graphOfFinset_mono Finset.subset_union_left)

/-- The tail of the exponential series above `m` when the parameter is at most `0.325 m`. -/
theorem poisson_tail {D : ℝ} {m m' : ℕ} (hD0 : 0 ≤ D) (hm : 1000 ≤ m) (hD : D ≤ 325 / 1000 * m) :
    ∑ t ∈ Finset.Ioc m m', D ^ t / (t.factorial : ℝ) ≤ Real.exp (-(m : ℝ) / 10) := by
  have h1 : ∀ t ∈ Finset.Ioc m m', D ^ t / (t.factorial : ℝ) ≤ (884 / 1000 : ℝ) ^ t := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_Ioc.mp ht
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have h2 : D ≤ 325 / 1000 * t := by
      have : (m : ℝ) ≤ t := by exact_mod_cast ht1.le
      linarith
    have h3 : (t : ℝ) ^ t / (t.factorial : ℝ) ≤ Real.exp 1 ^ t := by
      rw [← Real.exp_natCast_mul, mul_one]
      exact Real.pow_div_factorial_le_exp (t : ℝ) ht0.le t
    calc D ^ t / (t.factorial : ℝ) ≤ (325 / 1000 * t) ^ t / (t.factorial : ℝ) := by gcongr
      _ = (325 / 1000) ^ t * ((t : ℝ) ^ t / (t.factorial : ℝ)) := by rw [mul_pow]; ring
      _ ≤ (325 / 1000) ^ t * Real.exp 1 ^ t := by gcongr
      _ = (325 / 1000 * Real.exp 1) ^ t := by rw [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
  refine (Finset.sum_le_sum h1).trans ?_
  have h4 : ∑ t ∈ Finset.Ioc m m', (884 / 1000 : ℝ) ^ t ≤ 10 * (884 / 1000 : ℝ) ^ m := by
    have h5 : ∀ N, ∑ t ∈ Finset.Ioc m (m + N), (884 / 1000 : ℝ) ^ t
        ≤ 10 * ((884 / 1000 : ℝ) ^ m - (884 / 1000 : ℝ) ^ (m + N)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega)]
        have h6 : (0 : ℝ) < (884 / 1000 : ℝ) ^ (m + N) := by positivity
        have h7 : (884 / 1000 : ℝ) ^ (m + N + 1) = 884 / 1000 * (884 / 1000 : ℝ) ^ (m + N) := by
          rw [pow_succ]; ring
        rw [h7]; linarith
    rcases le_total m m' with h | h
    · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le h
      have := h5 N
      have : (0 : ℝ) < (884 / 1000 : ℝ) ^ (m + N) := by positivity
      linarith
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  refine h4.trans ?_
  have h8 : (884 / 1000 : ℝ) ≤ Real.exp (-(12 / 100)) := by
    have h9 : Real.exp (12 / 100 : ℝ) ≤ 1000 / 884 := by
      refine le_of_pow_le_pow_left₀ (by norm_num : (25 : ℕ) ≠ 0) (by norm_num) ?_
      have : Real.exp (12 / 100 : ℝ) ^ 25 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
      rw [this]
      calc Real.exp 1 ^ 3 ≤ (2.72 : ℝ) ^ 3 :=
            pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
        _ ≤ _ := by norm_num
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
    linarith
  have hm0 : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have h10 : (10 : ℝ) ≤ Real.exp (m / 50) := by
    have := Real.add_one_le_exp ((m : ℝ) / 50); linarith
  calc 10 * (884 / 1000 : ℝ) ^ m ≤ Real.exp (m / 50) * Real.exp (-(12 / 100)) ^ m := by gcongr
    _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-! ### Part 2: `𝔉_k` and the density -/

theorem avail_anti {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ ≤ G₂) : avail n p G₂ ⊆ avail n p G₁ := by
  intro W hW
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hW
  exact Finset.mem_filter.mpr ⟨h1, fun u hu v hv huv => h2 u hu v hv (h huv)⟩

/-- `𝔉_k` decreases in the edge set. -/
theorem F_anti (n k : ℕ) (p : ℝ) (G₁ G₂ : SimpleGraph (Fin n)) (h : G₁ ≤ G₂) :
    F n k p G₂ ≤ F n k p G₁ :=
  Real.log_le_log (flZ_pos (wt_pos n k p) _)
    (flZ_mono_fl (fun M => (wt_pos n k p M).le) (avail_anti h))

theorem lab_card_le (S : SZ n k p) {W : Finset (Fin n)} (hW : W ∈ labels n (v3ACut n p)) :
    ((W.card.choose 2 : ℕ) : ℝ) ≤ v3L n ^ 7 := by
  have hL := S.L_pos
  have h1 : (W.card : ℝ) ≤ v3L n ^ 3 := le_trans (by exact_mod_cast card_le_of_mem_labels hW) S.a_le_cube
  have h2 : ((W.card.choose 2 : ℕ) : ℝ) ≤ (W.card : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow W.card 2
  calc _ ≤ (v3L n ^ 3) ^ 2 := h2.trans (by gcongr)
    _ = 1 * v3L n ^ 6 := by ring
    _ ≤ v3L n * v3L n ^ 6 := by gcongr; linarith [S.hL]
    _ = _ := by ring

/-- The change of the availability of one label between the outer densities. -/
theorem lr_outer (S : SZ n k p) {W : Finset (Fin n)} (hW : W ∈ labels n (v3ACut n p)) :
    (1 - v3PLo n p) ^ (W.card.choose 2) - (1 - v3PHi n p) ^ (W.card.choose 2)
      ≤ lr p W * (3 * (v3L n ^ 9 / n)) := by
  obtain ⟨g1, g2⟩ := S.gap_small (Nat.cast_nonneg _) (S.lab_card_le hW)
  have h1 := S.pow_lo (W.card.choose 2)
  have h2 := S.pow_hi (W.card.choose 2)
  have h0 := (lr_mem S.hp0 S.hp1 W).1
  have hg0 : 0 ≤ 2 * gapD n p * ((W.card.choose 2 : ℕ) : ℝ) := by have := S.outer.1; positivity
  have h3 := exp_quad (x := 2 * gapD n p * ((W.card.choose 2 : ℕ) : ℝ))
    (by rw [abs_of_nonneg hg0]; linarith)
  unfold lr at *
  set x := 2 * gapD n p * ((W.card.choose 2 : ℕ) : ℝ)
  set y := v3L n ^ 9 / (n : ℝ)
  calc _ ≤ (1 - p) ^ (W.card.choose 2) * Real.exp x - (1 - p) ^ (W.card.choose 2) * (1 - x) := by linarith
    _ = (1 - p) ^ (W.card.choose 2) * (Real.exp x - 1 + x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) h0.le

theorem mu_price (S : SZ n k p) {κ : ℝ} (hQ : ∀ u ≤ v3ACut n p,
    (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ ≤ Real.exp (κ * v3L n)) {u : ℕ} (hu : u ∈ sz n p) :
    v3Mu n p u * price n k p u ≤ 80 * v3TwoLayerT n p * Real.exp (κ * v3L n) := by
  have hmu := S.mu_pos ((sz_le hu).trans S.aCut_loc.2.2.2)
  have hr := S.rho_pos hu
  have hQ0 := (S.Qinv_le (sz_le hu)).1
  have h1 : price n k p u ≤ 2 * rho n k p u * Real.exp (κ * v3L n) := by
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * rho n k p u
      * (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ by positivity)
    unfold price
    refine h2.trans ?_
    have := mul_le_mul_of_nonneg_left (hQ u (sz_le hu)) (show 0 ≤ 2 * rho n k p u by positivity)
    linarith
  calc _ ≤ v3Mu n p u * (2 * rho n k p u * Real.exp (κ * v3L n)) := by gcongr
    _ = 2 * dem n k p u * Real.exp (κ * v3L n) := by rw [rho_eq]; field_simp
    _ ≤ 2 * (40 * v3TwoLayerT n p) * Real.exp (κ * v3L n) := by gcongr; exact (S.dem_T hu).2
    _ = _ := by ring

/-- **(194)**: the mean of `log R` at the two outer densities. -/
theorem Phi_outer (S : SZ n k p) {κ : ℝ} (hQ : ∀ u ≤ v3ACut n p,
    (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ ≤ Real.exp (κ * v3L n)) :
    gnpExp n (v3PLo n p) (Phi n k p) - gnpExp n (v3PHi n p) (Phi n k p)
      ≤ Real.exp (κ * v3L n) * v3L n ^ 10 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := S.outer
  have hp2 := S.p_le_half
  have hn := S.n_pos
  have hL := S.L_pos
  obtain ⟨d1, d2, d3, -⟩ := split_dens (r := v3PLo n p) (r' := v3PHi n p) (by rw [h3, h4]; linarith)
    (by rw [h3]; linarith) h6
  have hlo1 : v3PLo n p ≤ 1 := by rw [h3]; linarith
  -- pointwise
  have hpt : ∀ G₁ G₂ : SimpleGraph (Fin n), G₁ ≤ G₂ → Phi n k p G₁ - Phi n k p G₂
      ≤ ∑ W ∈ labels n (v3ACut n p), price n k p W.card
        * ((if isIndepSet G₁ W then (1 : ℝ) else 0) - if isIndepSet G₂ W then 1 else 0) := by
    intro G₁ G₂ h
    refine (log_flZ_drop S.prices (avail_anti h) (Finset.filter_subset _ _)).trans (le_of_eq ?_)
    have e : avail n p G₁ \ avail n p G₂
        = (labels n (v3ACut n p)).filter (fun W => isIndepSet G₁ W ∧ ¬ isIndepSet G₂ W) := by
      ext W; simp only [avail, Finset.mem_sdiff, Finset.mem_filter]; tauto
    rw [e, Finset.sum_filter]
    refine Finset.sum_congr rfl fun W _ => ?_
    have h8 : isIndepSet G₂ W → isIndepSet G₁ W := fun h9 u hu v hv huv => h9 u hu v hv (h huv)
    by_cases a1 : isIndepSet G₁ W <;> by_cases a2 : isIndepSet G₂ W
    · simp [a1, a2]
    · simp [a1, a2]
    · exact absurd (h8 a2) a1
    · simp [a1, a2]
  have hmean : gnpExp n (v3PLo n p) (Phi n k p) - gnpExp n (v3PHi n p) (Phi n k p)
      ≤ ∑ W ∈ labels n (v3ACut n p), price n k p W.card
        * ((1 - v3PLo n p) ^ (W.card.choose 2) - (1 - v3PHi n p) ^ (W.card.choose 2)) := by
    have e1 : ∀ g : SimpleGraph (Fin n) → ℝ, gnpExp n (v3PLo n p) g
        = prodExp (edgePairs n) (fun _ => v3PLo n p) (fun T =>
          prodExp (edgePairs n) (fun _ => (v3PHi n p - v3PLo n p) / (1 - v3PLo n p))
            (fun _ => g (graphOfFinset T))) := by
      intro g; rw [gnpExp_eq_pe]; simp only [pe_const]
    simp only [← gnp_indep]
    rw [e1, gnp_sprinkle d1, ← pe_sub]
    have e2 : ∀ W : Finset (Fin n), price n k p W.card
        * (gnpExp n (v3PLo n p) (fun G => if isIndepSet G W then (1 : ℝ) else 0)
          - gnpExp n (v3PHi n p) (fun G => if isIndepSet G W then (1 : ℝ) else 0))
        = prodExp (edgePairs n) (fun _ => v3PLo n p) (fun T =>
          prodExp (edgePairs n) (fun _ => (v3PHi n p - v3PLo n p) / (1 - v3PLo n p))
            (fun R => price n k p W.card * ((if isIndepSet (graphOfFinset T) W then (1 : ℝ) else 0)
              - if isIndepSet (graphOfFinset (T ∪ R)) W then 1 else 0))) := by
      intro W
      rw [e1, gnp_sprinkle d1, ← pe_sub, ← pe_mul]
      refine pe_congr fun T _ => ?_
      rw [← pe_sub, ← pe_mul]
    simp only [e2]
    rw [← pe_sum]
    refine pe_mono (p01 _ h5 hlo1) fun T _ => ?_
    rw [← pe_sub, ← pe_sum]
    exact pe_mono (p01 _ d2 d3) fun R _ => hpt _ _ (graphOfFinset_mono Finset.subset_union_left)
  refine hmean.trans ?_
  have h8 : ∀ W ∈ labels n (v3ACut n p), price n k p W.card
        * ((1 - v3PLo n p) ^ (W.card.choose 2) - (1 - v3PHi n p) ^ (W.card.choose 2))
      ≤ 3 * (v3L n ^ 9 / n) * (price n k p W.card * lr p W) := by
    intro W hW
    have h9 := (S.price_bounds (card_mem_sz hW)).1
    have := mul_le_mul_of_nonneg_left (S.lr_outer hW) h9
    linarith
  refine (Finset.sum_le_sum h8).trans ?_
  rw [← Finset.mul_sum, S.sum_labels]
  have h10 : ∀ u ∈ ({v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} : Finset ℕ),
      ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, price n k p W.card * lr p W
        ≤ 80 * v3TwoLayerT n p * Real.exp (κ * v3L n) := by
    intro u hu
    refine le_trans (le_of_eq ?_) (S.mu_price hQ hu)
    have e : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u, price n k p W.card * lr p W
        = price n k p u * (1 - p) ^ (u.choose 2) := by
      intro W hW; unfold lr; rw [(Finset.mem_powersetCard.mp hW).2]
    rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold v3Mu; ring
  have h11 := Finset.sum_le_sum h10
  rw [Finset.sum_const, nsmul_eq_mul] at h11
  have h12 : ((({v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} : Finset ℕ).card : ℕ) : ℝ) ≤ 3 := by
    exact_mod_cast Finset.card_le_three
  have hT0 := S.T_pos
  have hT := S.T_ge.2
  have hE := Real.exp_pos (κ * v3L n)
  calc _ ≤ 3 * (v3L n ^ 9 / n) * (3 * (80 * v3TwoLayerT n p * Real.exp (κ * v3L n))) := by
        refine mul_le_mul_of_nonneg_left (h11.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right h12 (by positivity)
    _ ≤ 3 * (v3L n ^ 9 / n) * (3 * (80 * n * Real.exp (κ * v3L n))) := by gcongr
    _ = 720 * (Real.exp (κ * v3L n) * v3L n ^ 9) := by field_simp; ring
    _ ≤ v3L n * (Real.exp (κ * v3L n) * v3L n ^ 9) := by gcongr; linarith [S.hL]
    _ = _ := by ring

/-- The annealed tail at the lower outer density. -/
theorem cutoff_lo (S : SZ n k p) :
    gnpExp n (v3PLo n p) (fun G => F n k p G - Phi n k p G) ≤ Real.exp (-(m0 n p : ℝ) / 10) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := S.outer
  have hp2 := S.p_le_half
  have hlo1 : v3PLo n p ≤ 1 := by rw [h3]; linarith
  have hw := wt_pos n k p (∅ : Finset (Finset (Fin n)))
  obtain ⟨hD, hm⟩ := S.demand_le'
  set U : Finset ℕ := {v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} with hU
  have hD0 : 0 ≤ demand n k p U := Finset.sum_nonneg fun u _ => (S.dem_pos u).le
  have h8 : ∀ G : SimpleGraph (Fin n), F n k p G - Phi n k p G
      ≤ (wt n k p ∅)⁻¹ * ∑ t ∈ Finset.Ioc (m0 n p) (mStar n p), ∑ M ∈ mt n U t,
          wt n k p M * (if matchingIndep G M then (1 : ℝ) else 0) := by
    intro G
    refine (log_sub_le (flZ_pos (wt_pos n k p) _) (S.flZ_mono _) hw (flZ_ge_empty _ _)).trans ?_
    refine mul_le_mul_of_nonneg_left ((S.flZ_diff_le _ (Finset.filter_subset _ _)).trans ?_)
      (inv_pos.mpr hw).le
    refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun M _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (wt_pos _ _ _ _).le
    split_ifs with h2 h3
    · exact le_rfl
    · exact absurd (fun W hW => (Finset.mem_filter.mp (h2 hW)).2) h3
    · exact zero_le_one
    · exact le_rfl
  refine (gnpExp_mono h5 hlo1 h8).trans ?_
  rw [gnpExp_mul_const]
  have h9 : gnpExp n (v3PLo n p) (fun G => ∑ t ∈ Finset.Ioc (m0 n p) (mStar n p), ∑ M ∈ mt n U t,
        wt n k p M * (if matchingIndep G M then (1 : ℝ) else 0))
      = ∑ t ∈ Finset.Ioc (m0 n p) (mStar n p), ∑ M ∈ mt n U t, wt n k p M * prM (v3PLo n p) M := by
    rw [gnpExp_eq_powersetExp, fl_exp_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [fl_exp_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [fl_exp_const_mul, ← gnpExp_eq_powersetExp (n := n) (v3PLo n p)
      (fun G => if matchingIndep G M then (1 : ℝ) else 0), avail_exp (mem_mt.mp hM).2.1]
  rw [h9]
  -- one label costs at most a factor `1.0001`
  set θ : ℝ := 10001 / 10000 with hθ
  have h10 : ∀ t ∈ Finset.Ioc (m0 n p) (mStar n p), ∑ M ∈ mt n U t, wt n k p M * prM (v3PLo n p) M
      ≤ wt n k p ∅ * ((θ * demand n k p U) ^ t / (t.factorial : ℝ)) := by
    intro t ht
    have ht2 := (Finset.mem_Ioc.mp ht).2
    have h11 : ∀ M ∈ mt n U t, wt n k p M * prM (v3PLo n p) M ≤ θ ^ t * ann n k p M := by
      intro M hM
      have hM' := mt_sub (n := n) (p := p) (Finset.Subset.refl U) (show t ≤ mStar n p + 1 by omega) hM
      have h12 : prM (v3PLo n p) M ≤ θ ^ t * prM p M := by
        unfold prM
        rw [← (mem_mt.mp hM).2.2, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine prod_le_real (fun W _ => pow_nonneg (by linarith) _) fun W hW => ?_
        have hWΛ : W ∈ labels n (v3ACut n p) := (mem_matchingsIn_iff.mp hM').1 hW
        obtain ⟨g1, g2⟩ := S.gap_small (Nat.cast_nonneg _) (S.lab_card_le hWΛ)
        have g3 : Real.exp (2 * gapD n p * ((W.card.choose 2 : ℕ) : ℝ)) ≤ θ := by
          have hg0 : 0 ≤ 2 * gapD n p * ((W.card.choose 2 : ℕ) : ℝ) := by positivity
          have h3 := exp_quad (x := 2 * gapD n p * ((W.card.choose 2 : ℕ) : ℝ))
            (by rw [abs_of_nonneg hg0]; linarith)
          rw [hθ]; nlinarith
        have := mul_le_mul_of_nonneg_left g3 (pow_nonneg (show 0 ≤ 1 - p by linarith) (W.card.choose 2))
        linarith [S.pow_lo (W.card.choose 2)]
      calc _ ≤ annW n k p (n - (matchingVerts M).card) (k - M.card) * (θ ^ t * prM p M) := by
            refine mul_le_mul (S.wt_le_annW hM') h12 ?_ (annW_pos _ _ _ _ _).le
            exact Finset.prod_nonneg fun W _ => pow_nonneg (by linarith) _
        _ = _ := by unfold ann; ring
    refine (Finset.sum_le_sum h11).trans ?_
    rw [← Finset.mul_sum]
    have h13 := S.annealed (Finset.Subset.refl U) (show t ≤ mStar n p + 1 by omega)
    calc _ ≤ θ ^ t * (wt n k p ∅ * (demand n k p U ^ t / (t.factorial : ℝ))) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have h14 := Finset.sum_le_sum h10
  rw [← Finset.mul_sum] at h14
  have h15 := poisson_tail (D := θ * demand n k p U) (m := m0 n p) (m' := mStar n p)
    (by positivity) (by omega) (by rw [hθ]; have : (0 : ℝ) ≤ m0 n p := Nat.cast_nonneg _; linarith)
  rw [inv_mul_le_iff₀ hw]
  exact h14.trans (mul_le_mul_of_nonneg_left h15 hw.le)

/-- **Lemma 16.7 for the mean of `𝔉_k`.** -/
theorem F_outer (S : SZ n k p) {κ : ℝ} (hQ : ∀ u ≤ v3ACut n p,
    (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ ≤ Real.exp (κ * v3L n)) :
    gnpExp n (v3PLo n p) (F n k p) - gnpExp n (v3PHi n p) (F n k p)
      ≤ Real.exp (κ * v3L n) * v3L n ^ 10 + 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := S.outer
  have h8 := S.Phi_outer hQ
  have h9 := S.cutoff_lo
  have h10 : Real.exp (-(m0 n p : ℝ) / 10) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : (0 : ℝ) ≤ m0 n p := Nat.cast_nonneg _
    linarith)
  have h11 : gnpExp n (v3PLo n p) (F n k p)
      = gnpExp n (v3PLo n p) (fun G => F n k p G - Phi n k p G) + gnpExp n (v3PLo n p) (Phi n k p) := by
    rw [← gnpExp_add]; congr 1; funext G; ring
  have h12 : gnpExp n (v3PHi n p) (Phi n k p) ≤ gnpExp n (v3PHi n p) (F n k p) :=
    gnpExp_mono (by rw [h4]; linarith [S.hp0]) h6 fun G => Phi_le_F S.s0_pos S.H_pos G
  linarith

/-- **Lemma 16.7 for `𝔉_k`**: the laws in `G(n, p)` and in `G(n, ⌊pN⌋)` are close. -/
theorem F_gnm (S : SZ n k p) {κ : ℝ} (hQ : ∀ u ≤ v3ACut n p,
    (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹ ≤ Real.exp (κ * v3L n)) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    gnmProb n (v3EdgeCount n p) (fun G => y + t ≤ F n k p G)
        ≤ gnpProb n p (fun G => y ≤ F n k p G)
          + ((Real.exp (κ * v3L n) * v3L n ^ 10 + 1) / t + 3 / Real.log (v3L n)) ∧
      gnpProb n p (fun G => y + t ≤ F n k p G)
        ≤ gnmProb n (v3EdgeCount n p) (fun G => y ≤ F n k p G)
          + ((Real.exp (κ * v3L n) * v3L n ^ 10 + 1) / t + 3 / Real.log (v3L n)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := S.outer
  have hp2 := S.p_le_half
  have hsw := fun z : ℝ => gnm_sandwich S.hp0 S.hp1.le (by linarith [Real.exp_one_lt_d9, S.hL]) h7 h5 h6
    (fun G => z ≤ F n k p G) (fun G₁ G₂ h12 h => h.trans (F_anti n k p _ _ h12))
  obtain ⟨d1, d2, d3, -⟩ := split_dens (r := v3PLo n p) (r' := p) (by rw [h3]; linarith)
    (by rw [h3]; linarith) S.hp1.le
  obtain ⟨e1, e2, e3, -⟩ := split_dens (r := p) (r' := v3PHi n p) (by rw [h4]; linarith) hp2 h6
  have hlo1 : v3PLo n p ≤ 1 := by rw [h3]; linarith
  have m1 := gnpExp_anti_dens d1 h5 hlo1 d2 d3 (F_anti n k p)
  have m2 := gnpExp_anti_dens e1 S.hp0.le S.hp1.le e2 e3 (F_anti n k p)
  have hF := S.F_outer hQ
  constructor
  · have a1 := mono_two_densities d1 h5 hlo1 d2 d3 (F_anti n k p) (y := y) ht
    have a2 := (hsw (y + t)).1
    have a3 : (gnpExp n (v3PLo n p) (F n k p) - gnpExp n p (F n k p)) / t
        ≤ (Real.exp (κ * v3L n) * v3L n ^ 10 + 1) / t := div_le_div_of_nonneg_right (by linarith) ht.le
    linarith
  · have a1 := mono_two_densities e1 S.hp0.le S.hp1.le e2 e3 (F_anti n k p) (y := y) ht
    have a2 := (hsw y).2
    have a3 : (gnpExp n p (F n k p) - gnpExp n (v3PHi n p) (F n k p)) / t
        ≤ (Real.exp (κ * v3L n) * v3L n ^ 10 + 1) / t := div_le_div_of_nonneg_right (by linarith) ht.le
    linarith

end SZ

end ChiGnpE2E.Corr
