module

public import ChiGnpE2E.V3TwoLayerInsert
import Mathlib.Tactic

/-!
# Two-Layer Overlap Coefficients & Overlap Sums (`V3TwoLayerOverlap`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Implements **Lemma 12.3 (Overlap Sums)** of Paper 13 v3
(*Sharp Concentration and Gaussian Fluctuations of the Chromatic Number of Random Graphs*):
1. Exact combinatorial graph-weight coefficients `overlapCoeff z h = ∑_{G ∈ noIsoGraphs h} z^{e(G)}`
   with `overlapCoeff_zero`, `overlapCoeff_one`, `overlapCoeff_two`, `overlapCoeff_le`,
   the exact binomial expansion `(1 + z)^{B_j} = ∑_{h=0}^j C(j, h) * overlapCoeff z h`,
   and the connected-graph bound `sum_connected_le_overlapCoeff`.
2. Regular histograms `isRegularHist` and factorial moments `histPsi a m h = ∑_i m_i C(i, h)`
   with total-mass bound `histPsi_le_total` and exponential-tail bound `histPsi_tail_le`
   (using `π_{i-1} / π_i < 8` from `V3TwoLayerInsert`).
3. **Lemma 12.3 (`v3_twoLayer_overlap_sums`):** all three overlap sum bounds:
   - (1) `∑_{2 ≤ h ≤ a - 2} C(u, h) h! Ψ_h a_h / v^h ≤ L^{20} / n` for `u ∈ {a, a - 1}`, `v ≥ n(1 - L^{-3})`,
   - (2) `∑_{0.85 s ≤ h ≤ a - 2} Ψ_h Ψ'_h / μ_h ≤ 10^{13} * T^2 / μ_{a-2} + exp(-s / 4)`,
   - (3) `∑_{3 ≤ h < 0.85 s} h! Ψ_h Ψ'_h a_h C_1^h / v^h ≤ n^{-1/2}` for `v ≥ n / C_1`, `1 ≤ C_1 ≤ L`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped Classical
open scoped BigOperators Classical

/-! ### Part 1: Exact Combinatorial Graph-Weight Coefficients `overlapCoeff` -/

/-- Simple graphs on `Fin h` with no isolated vertices. -/
noncomputable def noIsoGraphs (h : ℕ) : Finset (SimpleGraph (Fin h)) :=
  Finset.univ.filter fun G => ∀ v : Fin h, ∃ w : Fin h, G.Adj v w

/-- Combinatorial overlap coefficient `a_h(z) = ∑_{G ∈ noIsoGraphs h} z^{e(G)}`. -/
noncomputable def overlapCoeff (z : ℝ) (h : ℕ) : ℝ :=
  ∑ G ∈ noIsoGraphs h, z ^ G.edgeFinset.card

theorem overlapCoeff_nonneg {z : ℝ} (hz : 0 ≤ z) (h : ℕ) : 0 ≤ overlapCoeff z h :=
  Finset.sum_nonneg fun _ _ => pow_nonneg hz _

theorem overlapCoeff_zero (z : ℝ) : overlapCoeff z 0 = 1 := by
  unfold overlapCoeff noIsoGraphs
  have huniv : (Finset.univ.filter fun G : SimpleGraph (Fin 0) => ∀ v : Fin 0, ∃ w : Fin 0, G.Adj v w)
      = {⊥} := by
    ext G; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; ext v w; exact Fin.elim0 v
    · intro _ v; exact Fin.elim0 v
  rw [huniv, Finset.sum_singleton]
  have h0 : (⊥ : SimpleGraph (Fin 0)).edgeFinset.card = 0 := by
    rw [Finset.card_eq_zero]; ext e; induction e with | _ a b => exact Fin.elim0 a
  convert pow_zero z using 2
  convert h0

theorem overlapCoeff_one (z : ℝ) : overlapCoeff z 1 = 0 := by
  unfold overlapCoeff noIsoGraphs
  have hemp : (Finset.univ.filter fun G : SimpleGraph (Fin 1) => ∀ v : Fin 1, ∃ w : Fin 1, G.Adj v w) = ∅ := by
    ext G; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_forall]
    refine ⟨0, fun ⟨w, hw⟩ => ?_⟩
    have : w = 0 := Subsingleton.elim w 0
    subst this; exact G.irrefl hw
  rw [hemp, Finset.sum_empty]

theorem overlapCoeff_two (z : ℝ) : overlapCoeff z 2 = z := by
  unfold overlapCoeff noIsoGraphs
  have htop : (Finset.univ.filter fun G : SimpleGraph (Fin 2) => ∀ v : Fin 2, ∃ w : Fin 2, G.Adj v w) = {⊤} := by
    ext G; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      ext v w
      simp only [SimpleGraph.top_adj]
      constructor
      · exact G.ne_of_adj
      · intro hne
        rcases h v with ⟨u, hu⟩
        have hvu : v ≠ u := G.ne_of_adj hu
        have huw : u = w := by fin_cases v <;> fin_cases w <;> fin_cases u <;> simp_all
        rwa [← huw]
    · rintro rfl v
      fin_cases v
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
  rw [htop, Finset.sum_singleton]
  have hcard : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by
    have : (⊤ : SimpleGraph (Fin 2)).edgeFinset = edgePairs 2 := by
      ext e; simp [edgePairs]
    rw [this, card_edgePairs]; rfl
  convert pow_one z using 2
  convert hcard

/-- Exact sum over ALL graphs on `Fin j`: `∑ G, z^{e(G)} = (1 + z)^{C(j, 2)}`. -/
theorem sum_all_graphs_pow_edgeCard (z : ℝ) (j : ℕ) :
    ∑ G : SimpleGraph (Fin j), z ^ G.edgeFinset.card = (1 + z) ^ j.choose 2 := by
  have hbij : ∑ G : SimpleGraph (Fin j), z ^ G.edgeFinset.card
      = ∑ E ∈ (edgePairs j).powerset, z ^ E.card := by
    refine Finset.sum_nbij (fun G : SimpleGraph (Fin j) => G.edgeFinset) ?_ ?_ ?_ ?_
    · intro G _
      rw [Finset.mem_powerset]
      exact edgeFinset_subset_edgePairs G
    · intro G₁ _ G₂ _ heq
      exact SimpleGraph.edgeFinset_inj.mp heq
    · intro E hE
      have hEsub : E ⊆ edgePairs j := Finset.mem_powerset.mp (Finset.mem_coe.mp hE)
      exact ⟨graphOfFinset E, Finset.mem_coe.mpr (Finset.mem_univ _), edgeFinset_graphOfFinset hEsub⟩
    · intro G _; rfl
  rw [hbij]
  have hpow : ∀ (S : Finset (Sym2 (Fin j))), ∑ E ∈ S.powerset, z ^ E.card = (1 + z) ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert e S heS ih =>
      rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, Finset.card_insert_of_notMem heS]
      · have him : ∑ E ∈ S.powerset, z ^ (insert e E).card = z * ∑ E ∈ S.powerset, z ^ E.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun E hE => ?_
          have heE : e ∉ E := fun h => heS (Finset.mem_powerset.mp hE h)
          rw [Finset.card_insert_of_notMem heE, pow_succ']
        rw [him, ih, pow_succ]; ring
      · intro E₁ h₁ E₂ h₂ heq
        have h1 : e ∉ E₁ := fun h => heS (Finset.mem_powerset.mp h₁ h)
        have h2 : e ∉ E₂ := fun h => heS (Finset.mem_powerset.mp h₂ h)
        have := congrArg (fun T => T.erase e) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · rw [Finset.disjoint_left]
        intro T hT1 hT2
        rcases Finset.mem_image.mp hT2 with ⟨E, _, rfl⟩
        exact heS (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self e E))
  rw [hpow (edgePairs j), card_edgePairs]

theorem overlapCoeff_le {z : ℝ} (hz : 0 ≤ z) (h : ℕ) :
    overlapCoeff z h ≤ (1 + z) ^ h.choose 2 := by
  rw [← sum_all_graphs_pow_edgeCard]
  unfold overlapCoeff
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => pow_nonneg hz _

/-- Exact binomial expansion `(1 + z)^{C(j, 2)} = ∑_{h=0}^j C(j, h) * overlapCoeff z h`. -/
theorem one_add_pow_choose_two_eq_sum_overlapCoeff (z : ℝ) (j : ℕ) :
    (1 + z) ^ j.choose 2
      = ∑ h ∈ Finset.range (j + 1), (j.choose h : ℝ) * overlapCoeff z h := by
  rw [← sum_all_graphs_pow_edgeCard]
  let activeVerts : SimpleGraph (Fin j) → Finset (Fin j) :=
    fun G => Finset.univ.filter fun v => ∃ w : Fin j, G.Adj v w
  rw [← Finset.sum_fiberwise_of_maps_to (g := activeVerts)
    (t := (Finset.univ : Finset (Fin j)).powerset) (fun G _ => Finset.mem_powerset.mpr (Finset.subset_univ _))]
  -- Show each fiber `{G | activeVerts G = S}` sums to `overlapCoeff z S.card`!
  have hfiber : ∀ S : Finset (Fin j),
      ∑ G ∈ Finset.univ.filter (fun G => activeVerts G = S), z ^ G.edgeFinset.card
        = overlapCoeff z S.card := by
    intro S
    let eS : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
    let f : Fin S.card ↪ Fin j := eS.toEmbedding.trans (Function.Embedding.subtype _)
    have hfS : ∀ x, f x ∈ S := fun x => (eS x).2
    have hfsurj : ∀ u ∈ S, ∃ x, f x = u := fun u hu =>
      ⟨eS.symm ⟨u, hu⟩, congrArg Subtype.val (eS.apply_symm_apply ⟨u, hu⟩)⟩
    unfold overlapCoeff
    symm
    refine Finset.sum_nbij (fun H : SimpleGraph (Fin S.card) => H.map f) ?_ ?_ ?_ ?_
    · intro H hH
      have hH_noiso : ∀ a : Fin S.card, ∃ b : Fin S.card, H.Adj a b := (Finset.mem_filter.mp hH).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext u
      simp only [activeVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hw⟩
        obtain ⟨x, y, _, hx, _⟩ := (SimpleGraph.map_adj f H u w).mp hw
        rw [← hx]; exact hfS x
      · intro hu
        obtain ⟨x, hx⟩ := hfsurj u hu
        obtain ⟨y, hy⟩ := hH_noiso x
        exact ⟨f y, (SimpleGraph.map_adj f H u (f y)).mpr ⟨x, y, hy, hx, rfl⟩⟩
    · intro H₁ _ H₂ _ heq
      exact SimpleGraph.map_injective f heq
    · intro G hG
      have hact : activeVerts G = S := (Finset.mem_filter.mp (Finset.mem_coe.mp hG)).2
      have hadjS : ∀ u v, G.Adj u v → u ∈ S := fun u v huv =>
        hact ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, huv⟩
      refine ⟨G.comap f, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩), ?_⟩
      · have hx : f x ∈ activeVerts G := hact.symm ▸ hfS x
        obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨y, hy⟩ := hfsurj w (hadjS w _ hw.symm)
        refine ⟨y, ?_⟩
        rw [SimpleGraph.comap_adj, hy]; exact hw
      · ext u v
        rw [SimpleGraph.map_adj]
        constructor
        · rintro ⟨x, y, hxy, rfl, rfl⟩; exact hxy
        · intro huv
          obtain ⟨x, hx⟩ := hfsurj u (hadjS u v huv)
          obtain ⟨y, hy⟩ := hfsurj v (hadjS v u huv.symm)
          refine ⟨x, y, ?_, hx, hy⟩
          rw [SimpleGraph.comap_adj, hx, hy]; exact huv
    · intro H _
      congr 1
      convert (SimpleGraph.card_edgeFinset_map f H).symm
  rw [Finset.sum_congr rfl fun S _ => hfiber S]
  -- Group `S ∈ univ.powerset` by `S.card ∈ range (j + 1)`!
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (j + 1))
    (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hconst : ∑ S ∈ (Finset.univ : Finset (Fin j)).powerset.filter (fun S => S.card = h), overlapCoeff z S.card
      = ∑ S ∈ (Finset.univ : Finset (Fin j)).powerset.filter (fun S => S.card = h), overlapCoeff z h :=
    Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : ((Finset.univ : Finset (Fin j)).powerset.filter (fun S => S.card = h)).card = j.choose h := by
    rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hcard

/-- Every connected graph on `h ≥ 2` vertices has no isolated vertices, so its weight sum is `≤ overlapCoeff z h`. -/
theorem sum_connected_le_overlapCoeff {z : ℝ} (hz : 0 ≤ z) {h : ℕ} (hh : 2 ≤ h) :
    ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin h) => G.Connected), z ^ G.edgeFinset.card
      ≤ overlapCoeff z h := by
  unfold overlapCoeff noIsoGraphs
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hz _
  intro G hG
  have hconn : G.Connected := (Finset.mem_filter.mp hG).2
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun v => ?_⟩
  have hex : ∃ w : Fin h, w ≠ v := by
    by_cases hv : v = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [hv]; intro h0; have := congrArg Fin.val h0; simp at this⟩
    · exact ⟨⟨0, by omega⟩, fun h0 => hv h0.symm⟩
  rcases hex with ⟨w, hw⟩
  rcases hconn.preconnected v w with ⟨p⟩
  cases p with
  | nil => exact (hw rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩

/-! ### Part 2: Regular Histograms & Factorial Moments `histPsi` -/

/-- A real-valued histogram `m : ℕ → ℝ` supported on `[0, a - 2]` is `C_reg`-regular if
`m i ≤ 2 k π_i` for all `i ≤ a - 2` outside at most 3 exceptional sizes within distance 2 of `s = n/k`,
where `m i ≤ 2 k π_i + C_reg * L^2`. -/
def isRegularHist (n k : ℕ) (p C_reg : ℝ) (m : ℕ → ℝ) : Prop :=
  let a := v3ACut n p
  let q := v3q p
  let s := (n : ℝ) / (k : ℝ)
  (∀ i, 0 ≤ m i) ∧
  (∀ i, a - 2 < i → m i = 0) ∧
  ∃ E : Finset ℕ, E.card ≤ 3 ∧
    (∀ i ∈ E, |(i : ℝ) - s| ≤ 2) ∧
    (∀ i ∈ E, m i ≤ 2 * (k : ℝ) * v3PiExtrap (a - 2) q s i + C_reg * (v3L n) ^ 2) ∧
    (∀ i ≤ a - 2, i ∉ E → m i ≤ 2 * (k : ℝ) * v3PiExtrap (a - 2) q s i)

/-- Factorial moment `Ψ_h = ∑_{i=0}^{a - 2} m_i * C(i, h)` of a histogram supported on `[0, a - 2]`. -/
noncomputable def histPsi (a : ℕ) (m : ℕ → ℝ) (h : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (a - 1), m i * (i.choose h : ℝ)

theorem histPsi_nonneg (a : ℕ) {m : ℕ → ℝ} (hm : ∀ i, 0 ≤ m i) (h : ℕ) :
    0 ≤ histPsi a m h :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (Nat.cast_nonneg _)

theorem histPsi_zero_of_gt {a h : ℕ} (ha : 2 ≤ a) (hh : a - 2 < h) (m : ℕ → ℝ) :
    histPsi a m h = 0 := by
  unfold histPsi
  refine Finset.sum_eq_zero fun i hi => ?_
  have hlt : i < h := by have := Finset.mem_range.mp hi; omega
  rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

/-- Elementary binomial upper bound `C(i, h) ≤ i^(i - h)` for `h ≤ i`. -/
lemma choose_le_pow_sub {i h : ℕ} (hhi : h ≤ i) :
    (i.choose h : ℝ) ≤ (i : ℝ) ^ (i - h) := by
  rw [← Nat.choose_symm hhi]
  have h1 := choose_le_pow_div_factorial i (i - h)
  have hfac : (1 : ℝ) ≤ ((i - h).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (i - h)
  exact h1.trans (div_le_self (pow_nonneg (Nat.cast_nonneg i) _) hfac)

/-- Total-mass bound for a regular histogram: `∑ m_i ≤ 3 k` and `Ψ_h ≤ 3 k a^h / h!`. -/
theorem histPsi_le_total {n k h : ℕ} {p C_reg : ℝ} {m : ℕ → ℝ}
    (hL : 10 ^ 6 ≤ v3L n) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 8 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    (hC_nn : 0 ≤ C_reg) (hC_le : C_reg ≤ (v3L n) ^ 4)
    (hreg : isRegularHist n k p C_reg m) :
    histPsi (v3ACut n p) m h ≤ 3 * (k : ℝ) * ((v3ACut n p : ℝ) ^ h / (h.factorial : ℝ)) := by
  set L := v3L n
  set H := v3H p
  set q := v3q p
  set a := v3ACut n p
  set s := (n : ℝ) / (k : ℝ)
  have hL_pos : 0 < L := by dsimp only [L]; linarith only [hL]
  have hH_pos : 0 < H := v3H_pos hp0 (by linarith only [hp1])
  have hH_ge8 : (10 : ℝ) ^ 8 ≤ H := le_trans (le_max_left _ _) hH_lo
  have hH_geL : 100 * Real.log L ≤ H := le_trans (le_max_right _ _) hH_lo
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hloc := v3ACut_location_bounds (by linarith only [hL]) hp0 hp1 hH_geL (by linarith only [hH_hi, hL_pos]) hL_n
  have hs_bds := v3S0_and_v3D_bounds (by linarith only [hL]) hp0 hp1 hH_geL (by linarith only [hH_hi, hL_pos])
  have ha_ge10 : 10 ≤ a := by
    have hlogL_le : Real.log L ≤ L / 100 := by
      have h2 : L / 1000 > 0 := by positivity
      have h3 : Real.log L = Real.log (L / 1000) + Real.log 1000 := by
        rw [← Real.log_mul h2.ne' (by norm_num)]; congr 1; ring
      have h4 : Real.log (L / 1000) ≤ L / 1000 := by linarith only [Real.log_le_sub_one_of_pos h2]
      have h5 : Real.log 1000 ≤ 7 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he : (2.71 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h7]
        calc (1000 : ℝ) ≤ (2.71 : ℝ) ^ 7 := by norm_num
          _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
      linarith only [h3, h4, h5, hL]
    have hs₀_lo : H * L ≤ v3S0 n p := by nlinarith only [hs_bds.1, hlogL_le, hL, hH_pos]
    have : (10 : ℝ) ≤ (a : ℝ) := by nlinarith only [hloc.1.1, hs₀_lo, hL, hH_ge8]
    exact_mod_cast this
  have hL_neg13 : L ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hL]) (by norm_num)
  have hs_band1 : |s - v3S0 n p| ≤ 1 / 2 := hk_band.trans (by linarith only [hL_neg13])
  have hs_pos : 0 < s := by
    have hlogL_le : Real.log L ≤ L / 100 := by
      have h2 : L / 1000 > 0 := by positivity
      have h3 : Real.log L = Real.log (L / 1000) + Real.log 1000 := by
        rw [← Real.log_mul h2.ne' (by norm_num)]; congr 1; ring
      have h4 : Real.log (L / 1000) ≤ L / 1000 := by linarith only [Real.log_le_sub_one_of_pos h2]
      have h5 : Real.log 1000 ≤ 7 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he : (2.71 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h7]
        calc (1000 : ℝ) ≤ (2.71 : ℝ) ^ 7 := by norm_num
          _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
      linarith only [h3, h4, h5, hL]
    have hs₀_lo : H * L ≤ v3S0 n p := by nlinarith only [hs_bds.1, hlogL_le, hL, hH_pos]
    nlinarith only [(abs_le.mp hs_band1).1, hs₀_lo, hL, hH_ge8]
  have hs_lt_A : s < ((a - 2 : ℕ) : ℝ) := by
    have hA_cast : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ a)]; norm_num
    linarith only [(abs_le.mp hs_band1).2, hloc.1.1, hA_cast, hH_ge8]
  have hν_pos : 0 < v3SaddleNu (a - 2) q s := (v3SaddleNu_spec (by omega) q hs_pos hs_lt_A).1
  -- Show `∑ i ∈ range (a - 1), m i ≤ 3 * k`!
  rcases hreg with ⟨hm_nn, _, E, hE_card, _, hE_bd, hnotE_bd⟩
  have hsum_pi : ∑ i ∈ Finset.range (a - 1), v3PiExtrap (a - 2) q s i = 1 := by
    have hrew : a - 1 = (a - 2) + 1 := by omega
    rw [hrew]
    have h := tiltedPMF_sum_eq_one (a - 2) hν_pos q
    rw [← h]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ a - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    unfold v3PiExtrap tiltedPMF; simp only [hi_le, ↓reduceIte]
  have hsum_m : ∑ i ∈ Finset.range (a - 1), m i ≤ 3 * (k : ℝ) := by
    have hpt : ∀ i ∈ Finset.range (a - 1),
        m i ≤ 2 * (k : ℝ) * v3PiExtrap (a - 2) q s i + if i ∈ E then C_reg * L ^ 2 else 0 := by
      intro i hi
      have hi_le : i ≤ a - 2 := by have := Finset.mem_range.mp hi; omega
      by_cases hiE : i ∈ E
      · simp only [hiE, ↓reduceIte]; exact hE_bd i hiE
      · simp only [hiE, ↓reduceIte, add_zero]; exact hnotE_bd i hi_le hiE
    have hsum1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_pi, mul_one] at hsum1
    have hE_sum : ∑ i ∈ Finset.range (a - 1), (if i ∈ E then C_reg * L ^ 2 else 0) ≤ 3 * L ^ 6 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((Finset.range (a - 1)).filter (· ∈ E)).card ≤ 3 :=
        (Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2).trans hE_card
      have hcardR : (((Finset.range (a - 1)).filter (· ∈ E)).card : ℝ) ≤ 3 := by exact_mod_cast hcard_le
      calc (((Finset.range (a - 1)).filter (· ∈ E)).card : ℝ) * (C_reg * L ^ 2)
          ≤ 3 * (L ^ 4 * L ^ 2) := mul_le_mul hcardR (mul_le_mul_of_nonneg_right hC_le (sq_nonneg L)) (by positivity) (by norm_num)
        _ = 3 * L ^ 6 := by ring
    -- `3 * L^6 ≤ k`: `k = n / s ≥ n / (2 L^2)`, and `n = exp L ≥ 10 L^10` for `L ≥ 10^6`.
    have hn_ge_L10 : (10 : ℝ) * L ^ 10 ≤ (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hL_n
      have hL10 : L ^ 10 ≤ Real.exp L / 10 := by
        -- `Real.exp L ≥ L^12 / 12!` and `L^2 ≥ 10^{12} > 10 * 12! ≈ 4.8 * 10^9`!
        have hexp := Real.sum_le_exp_of_nonneg hL_pos.le 13
        have h12 : L ^ 12 / (Nat.factorial 12 : ℝ) ≤ Real.exp L := by
          have hmem : 12 ∈ Finset.range 13 := Finset.mem_range.mpr (by omega)
          have hterm := Finset.single_le_sum (f := fun j => L ^ j / (j.factorial : ℝ))
            (fun j _ => by positivity) hmem
          exact hterm.trans hexp
        have h12fac : (10 : ℝ) * (Nat.factorial 12 : ℝ) ≤ L ^ 2 := by
          have hfac_val : (Nat.factorial 12 : ℝ) = 479001600 := by norm_num [Nat.factorial]
          rw [hfac_val]; nlinarith only [hL]
        have hmul : 10 * L ^ 10 * (Nat.factorial 12 : ℝ) ≤ L ^ 12 := by
          have hrew : L ^ 12 = L ^ 10 * L ^ 2 := by ring
          rw [hrew]; nlinarith only [h12fac, pow_pos hL_pos 10]
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
        have hfac_pos : (0 : ℝ) < (Nat.factorial 12 : ℝ) := by positivity
        have h1 : 10 * L ^ 10 ≤ L ^ 12 / (Nat.factorial 12 : ℝ) := (le_div_iff₀ hfac_pos).mpr hmul
        linarith only [h1, h12]
      have hexp_n : Real.exp L = (n : ℝ) := Real.exp_log hn_pos
      linarith only [hL10, hexp_n]
    have hk_ge_3L6 : 3 * L ^ 6 ≤ (k : ℝ) := by
      have hs_le : s ≤ 2 * L ^ 2 := by
        have hs₀_le : v3S0 n p ≤ L ^ 2 := by nlinarith only [hs_bds.2.1, hH_hi, hL_pos]
        nlinarith only [(abs_le.mp hs_band1).2, hs₀_le, hL]
      have hnk : (n : ℝ) = (k : ℝ) * s := by dsimp only [s]; field_simp [hk_pos.ne']
      have h3 : 3 * L ^ 6 * (2 * L ^ 2) ≤ (n : ℝ) := by
        have h8 : L ^ 8 ≤ L ^ 10 := pow_le_pow_right₀ (by linarith only [hL]) (by omega)
        have hrew : 3 * L ^ 6 * (2 * L ^ 2) = 6 * L ^ 8 := by ring
        rw [hrew]; linarith only [h8, hn_ge_L10, pow_pos hL_pos 10]
      have hks : (k : ℝ) * s ≤ (k : ℝ) * (2 * L ^ 2) := mul_le_mul_of_nonneg_left hs_le hk_pos.le
      exact le_of_mul_le_mul_right (by linarith only [h3, hnk, hks]) (show (0 : ℝ) < 2 * L ^ 2 by positivity)
    linarith only [hsum1, hE_sum, hk_ge_3L6]
  unfold histPsi
  calc ∑ i ∈ Finset.range (a - 1), m i * (i.choose h : ℝ)
      ≤ ∑ i ∈ Finset.range (a - 1), m i * ((a : ℝ) ^ h / (h.factorial : ℝ)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hia : (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by have := Finset.mem_range.mp hi; omega : i ≤ a)
        have hch := (choose_le_pow_div_factorial i h).trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg i) hia h) (Nat.cast_nonneg _))
        exact mul_le_mul_of_nonneg_left hch (hm_nn i)
    _ = (∑ i ∈ Finset.range (a - 1), m i) * ((a : ℝ) ^ h / (h.factorial : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (3 * (k : ℝ)) * ((a : ℝ) ^ h / (h.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum_m (by positivity)

/-- Elementary polynomial-vs-exponential bound: for `L = log n ≥ 10^36`, `L^38 ≤ n`. -/
lemma v3L_pow38_le_n {n : ℕ} (hL : (10 : ℝ) ^ 36 ≤ v3L n) :
    (v3L n) ^ 38 ≤ (n : ℝ) := by
  set L := v3L n
  have hL_pos : 0 < L := by dsimp only [L]; linarith only [hL]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by
      have : (n : ℝ) ≤ 0 := hle
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
    subst hn0; dsimp only [L, v3L] at hL; norm_num at hL
  have h1 : L / 40 ≤ Real.exp (L / 40) := by linarith only [Real.add_one_le_exp (L / 40)]
  have h40 := pow_le_pow_left₀ (by positivity) h1 40
  rw [← Real.exp_natCast_mul, show ((40 : ℕ) : ℝ) * (L / 40) = L by push_cast; ring,
    show Real.exp L = (n : ℝ) from Real.exp_log hn_pos] at h40
  have h40p : (40 : ℝ) ^ 40 ≤ L ^ 2 := by
    have h1 : (40 : ℝ) ^ 40 ≤ (10 : ℝ) ^ 72 := by norm_num
    have h2 : (10 : ℝ) ^ 72 ≤ L ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hL 2
      linarith only [this, show ((10 : ℝ) ^ 36) ^ 2 = (10 : ℝ) ^ 72 by norm_num]
    linarith only [h1, h2]
  have hL38 : L ^ 38 ≤ (L / 40) ^ 40 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have hrew : L ^ 38 * (40 : ℝ) ^ 40 ≤ L ^ 38 * L ^ 2 :=
      mul_le_mul_of_nonneg_left h40p (by positivity)
    linarith only [hrew, show L ^ 38 * L ^ 2 = L ^ 40 by ring]
  exact hL38.trans h40

/-- Tail-regime factorial moment bound (`eq:v3-tl-Psi`):
For `L ≥ 10^36`, `max(10^24, 100 * log L) ≤ H ≤ L / 2`, `s + H < h ≤ a - 2`, and a regular histogram `m`:
`histPsi a m h ≤ 8 * exp 12 * v3TwoLayerT n p * a^(a - 2 - h)`. -/
theorem histPsi_tail_le {n k h : ℕ} {p C_reg : ℝ} {m : ℕ → ℝ}
    (hL : (10 : ℝ) ^ 36 ≤ v3L n) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 24 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    (hreg : isRegularHist n k p C_reg m)
    (hh_lo : (n : ℝ) / (k : ℝ) + v3H p < (h : ℝ))
    (hh_hi : h ≤ v3ACut n p - 2) :
    histPsi (v3ACut n p) m h
      ≤ 8 * Real.exp 12 * v3TwoLayerT n p * (v3ACut n p : ℝ) ^ (v3ACut n p - 2 - h) := by
  set L := v3L n
  set H := v3H p
  set q := v3q p
  set a := v3ACut n p
  set s := (n : ℝ) / (k : ℝ)
  have hH_ge24 : (10 : ℝ) ^ 24 ≤ H := le_trans (le_max_left _ _) hH_lo
  have hH_ge14 : (10 : ℝ) ^ 14 ≤ H := by linarith only [hH_ge24]
  have hH_ge8 : (10 : ℝ) ^ 8 ≤ H := by linarith only [hH_ge24]
  have hH_geL : 100 * Real.log L ≤ H := le_trans (le_max_right _ _) hH_lo
  have hL6 : (10 : ℝ) ^ 6 ≤ L := by linarith only [hL]
  have hL_pos : 0 < L := by dsimp only [L]; linarith only [hL6]
  have hH_pos : 0 < H := v3H_pos hp0 (by linarith only [hp1])
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hT0 : 0 ≤ v3TwoLayerT n p := by
    unfold v3TwoLayerT
    exact div_nonneg (by positivity) (mul_nonneg hL_pos.le (Real.rpow_nonneg hH_pos.le _))
  have hloc := v3ACut_location_bounds (by linarith only [hL6]) hp0 hp1 hH_geL (by linarith only [hH_hi, hL_pos]) hL_n
  have hs_bds := v3S0_and_v3D_bounds (by linarith only [hL6]) hp0 hp1 hH_geL (by linarith only [hH_hi, hL_pos])
  have ha_ge16 : 16 ≤ a := by
    have hlogL_le : Real.log L ≤ L / 100 := by
      have h2 : L / 1000 > 0 := by positivity
      have h3 : Real.log L = Real.log (L / 1000) + Real.log 1000 := by
        rw [← Real.log_mul h2.ne' (by norm_num)]; congr 1; ring
      have h4 : Real.log (L / 1000) ≤ L / 1000 := by linarith only [Real.log_le_sub_one_of_pos h2]
      have h5 : Real.log 1000 ≤ 7 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he : (2.71 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h7]
        calc (1000 : ℝ) ≤ (2.71 : ℝ) ^ 7 := by norm_num
          _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he.le 7
      linarith only [h3, h4, h5, hL6]
    have hs₀_lo : H * L ≤ v3S0 n p := by nlinarith only [hs_bds.1, hlogL_le, hL6, hH_pos]
    have : (16 : ℝ) ≤ (a : ℝ) := by nlinarith only [hloc.1.1, hs₀_lo, hL6, hH_ge8]
    exact_mod_cast this
  have hL_neg13 : L ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hL6]) (by norm_num)
  have hs_band1 : |s - v3S0 n p| ≤ 1 := hk_band.trans (by linarith only [hL_neg13])
  -- Bound `k * π_{a - 2} ≤ 2 * exp 12 * T` from `v3PiExtrap_asymp_TProxy`!
  have hpi_a2 : (k : ℝ) * v3PiExtrap (a - 2) q s (a - 2) ≤ 2 * Real.exp 12 * v3TwoLayerT n p := by
    have hasymp := v3PiExtrap_asymp_TProxy hL6 hp0 hp1 (max_le hH_ge14 hH_geL) hH_hi hL_n hk1 hk_band
      (Finset.mem_insert_self (v3ACut n p - 2) _)
    have hinv_sqH : 1 / Real.sqrt H ≤ (10 : ℝ) ^ (-12 : ℤ) := by
      have hsq : (10 : ℝ) ^ 12 ≤ Real.sqrt H := by
        rw [Real.le_sqrt (by positivity) hH_pos.le]
        linarith only [hH_ge24, show ((10 : ℝ) ^ 12) ^ 2 = (10 : ℝ) ^ 24 by norm_num]
      rw [show (10 : ℝ) ^ (-12 : ℤ) = 1 / (10 : ℝ) ^ 12 by norm_num]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
    have hL_13 : L ^ (-(1 / 3 : ℝ)) ≤ (10 : ℝ) ^ (-12 : ℤ) := by
      have h1 : L ^ (-(1 / 3 : ℝ)) ≤ ((10 : ℝ) ^ 36) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg hL_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hL (by norm_num))
      have h2 : ((10 : ℝ) ^ 36) ^ (-(1 / 3 : ℝ)) = (10 : ℝ) ^ (-12 : ℤ) := by
        rw [← Real.rpow_natCast (10 : ℝ) 36, ← Real.rpow_mul (by positivity),
          show ((36 : ℕ) : ℝ) * (-(1 / 3)) = ((-12 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      linarith only [h1, h2]
    have herr_le : (10 : ℝ) ^ 11 * (1 / Real.sqrt H + L ^ (-(1 / 3 : ℝ))) ≤ 1 / 2 := by
      have h1 : 1 / Real.sqrt H + L ^ (-(1 / 3 : ℝ)) ≤ 2 * (10 : ℝ) ^ (-12 : ℤ) := by linarith only [hinv_sqH, hL_13]
      have h2 : (10 : ℝ) ^ 11 * (2 * (10 : ℝ) ^ (-12 : ℤ)) = 1 / 5 := by norm_num
      nlinarith only [h1, h2]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith only [exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    have hT_pos : 0 < v3TProxy n p (a - 2) := by
      have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hL_n
      have hs₀0 : 0 < v3S0 n p := by
        have h2n : (2 : ℝ) ≤ (n : ℝ) := by
          have h1 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith only [hL6])
          linarith only [h1, hL_n]
        exact (v3S0_spec (by exact_mod_cast h2n) hp0 (by linarith only [hp1])).1
      unfold v3TProxy
      exact mul_pos (div_pos hn0 (mul_pos hs₀0 (Real.sqrt_pos.mpr (by positivity)))) (Real.exp_pos _)
    have hpi_pos : 0 < v3PiExtrap (a - 2) q s (a - 2) := by
      unfold v3PiExtrap
      have hs_pos : 0 < s := by
        have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hL_n
        exact div_pos this hk_pos
      have hs_lt : s < ((a - 2 : ℕ) : ℝ) := by
        have hA_cast : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ a)]; norm_num
        linarith only [(abs_le.mp hs_band1).2, hloc.1.1, hA_cast, hH_ge8]
      have hν := (v3SaddleNu_spec (by omega) q hs_pos hs_lt).1
      exact div_pos (tiltedWeight_pos hν q _) (tiltedZ_pos (a - 2) hν q)
    have hratio : (k : ℝ) * v3PiExtrap (a - 2) q s (a - 2) / v3TProxy n p (a - 2) ≤ 2 := by
      have hexp := Real.exp_le_exp.mpr ((abs_le.mp hasymp).2.trans (herr_le.trans hlog2))
      rwa [Real.exp_log (div_pos (mul_pos hk_pos hpi_pos) hT_pos), Real.exp_log (by norm_num)] at hexp
    have hT_ub := (hloc.2.2.2.2.1 (a - 2) (by simp [a])).2
    have h1 := (div_le_iff₀ hT_pos).mp hratio
    linarith only [h1, hT_ub]
  -- Iterated tail ratio `v3PiExtrap (a - 2) q s (a - 2 - r) ≤ 8^r * v3PiExtrap (a - 2) q s (a - 2)`!
  have hpi_iter : ∀ r : ℕ, r ≤ a - 2 - h →
      v3PiExtrap (a - 2) q s (a - 2 - r) ≤ 8 ^ r * v3PiExtrap (a - 2) q s (a - 2) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hr' : r ≤ a - 2 - h := by omega
      have hih := ih hr'
      set idx := a - 2 - r
      have hidx_lo : s ≤ (idx : ℝ) := by
        have : h ≤ idx := by dsimp only [idx]; omega
        have hR : (h : ℝ) ≤ (idx : ℝ) := by exact_mod_cast this
        linarith only [hR, hh_lo, hH_pos]
      have hidx_hi : idx ≤ a := by dsimp only [idx]; omega
      have hrat := v3_twoLayer_tail_ratio_lt_eight hL6 hp0 hp1 (max_le hH_ge8 hH_geL)
        (by linarith only [hH_hi, hL_pos]) hL_n hs_band1 hidx_lo hidx_hi
      have hpi_idx_pos : 0 < v3PiExtrap (a - 2) q s idx := by
        unfold v3PiExtrap
        have hs_pos : 0 < s := div_pos (lt_of_lt_of_le (by positivity) hL_n) hk_pos
        have hs_lt : s < ((a - 2 : ℕ) : ℝ) := by
          have hA_cast : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ a)]; norm_num
          linarith only [(abs_le.mp hs_band1).2, hloc.1.1, hA_cast, hH_ge8]
        have hν := (v3SaddleNu_spec (by omega) q hs_pos hs_lt).1
        exact div_pos (tiltedWeight_pos hν q _) (tiltedZ_pos (a - 2) hν q)
      have hstep : v3PiExtrap (a - 2) q s (idx - 1) ≤ 8 * v3PiExtrap (a - 2) q s idx :=
        (div_le_iff₀ hpi_idx_pos).mp hrat.le
      have hsub : a - 2 - (r + 1) = idx - 1 := by dsimp only [idx]; omega
      rw [hsub, pow_succ']
      rw [mul_assoc]
      exact hstep.trans (mul_le_mul_of_nonneg_left hih (by norm_num))
  -- Sum over `i ∈ Icc h (a - 2)` (since `i.choose h = 0` for `i < h` and no `i ≥ h` lies in `E`)!
  rcases hreg with ⟨hm_nn, _, E, _, hE_dist, _, hnotE_bd⟩
  set j := a - 2 - h
  have hsum_eq : histPsi a m h = ∑ r ∈ Finset.range (j + 1), m (a - 2 - r) * ((a - 2 - r).choose h : ℝ) := by
    unfold histPsi
    have hsplit : Finset.range (a - 1) = Finset.range h ∪ Finset.Icc h (a - 2) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range h) (Finset.Icc h (a - 2)) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ i ∈ Finset.range h, m i * (i.choose h : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero]
    rw [hzero, zero_add]
    refine Finset.sum_nbij (fun i => a - 2 - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro i₁ h₁ i₂ h₂ heq; simp only [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; dsimp only at heq; omega
    · intro r hr; simp only [Finset.mem_coe, Finset.mem_range] at hr
      exact ⟨a - 2 - r, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro i hi; simp only [Finset.mem_Icc] at hi
      have : a - 2 - (a - 2 - i) = i := by omega
      rw [this]
  rw [hsum_eq]
  have hterm : ∀ r ∈ Finset.range (j + 1),
      m (a - 2 - r) * ((a - 2 - r).choose h : ℝ)
        ≤ 4 * Real.exp 12 * v3TwoLayerT n p * (a : ℝ) ^ j * (8 / (a : ℝ)) ^ r := by
    intro r hr
    have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hnotE : a - 2 - r ∉ E := by
      intro hmem
      have hd := (abs_le.mp (hE_dist _ hmem)).2
      have hge : (h : ℝ) ≤ ((a - 2 - r : ℕ) : ℝ) := by exact_mod_cast (by omega : h ≤ a - 2 - r)
      linarith only [hd, hge, hh_lo, hH_ge8]
    have hm_le : m (a - 2 - r) ≤ 2 * (k : ℝ) * v3PiExtrap (a - 2) q s (a - 2 - r) :=
      hnotE_bd (a - 2 - r) (by omega) hnotE
    have hpi_le : 2 * (k : ℝ) * v3PiExtrap (a - 2) q s (a - 2 - r)
        ≤ 4 * Real.exp 12 * v3TwoLayerT n p * 8 ^ r := by
      have h1 := mul_le_mul_of_nonneg_left (hpi_iter r hr_le) (show 0 ≤ 2 * (k : ℝ) by positivity)
      have hrew : 2 * (k : ℝ) * (8 ^ r * v3PiExtrap (a - 2) q s (a - 2))
          = 2 * ((k : ℝ) * v3PiExtrap (a - 2) q s (a - 2)) * 8 ^ r := by ring
      rw [hrew] at h1
      calc 2 * (k : ℝ) * v3PiExtrap (a - 2) q s (a - 2 - r)
          ≤ 2 * ((k : ℝ) * v3PiExtrap (a - 2) q s (a - 2)) * 8 ^ r := h1
        _ ≤ 2 * (2 * Real.exp 12 * v3TwoLayerT n p) * 8 ^ r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_a2 (by norm_num)) (by positivity)
        _ = 4 * Real.exp 12 * v3TwoLayerT n p * 8 ^ r := by ring
    have hch_le : ((a - 2 - r).choose h : ℝ) ≤ (a : ℝ) ^ (j - r) := by
      have h1 := choose_le_pow_sub (show h ≤ a - 2 - r by omega)
      have hsub : a - 2 - r - h = j - r := by dsimp only [j]; omega
      rw [hsub] at h1
      exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : a - 2 - r ≤ a)) _)
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hpow_eq : 8 ^ r * (a : ℝ) ^ (j - r) = (a : ℝ) ^ j * (8 / (a : ℝ)) ^ r := by
      rw [div_pow]
      have hadd : (a : ℝ) ^ (j - r) * (a : ℝ) ^ r = (a : ℝ) ^ j := by rw [← pow_add, Nat.sub_add_cancel hr_le]
      field_simp [(pow_pos ha_pos r).ne']; linarith only [hadd]
    calc m (a - 2 - r) * ((a - 2 - r).choose h : ℝ)
        ≤ (4 * Real.exp 12 * v3TwoLayerT n p * 8 ^ r) * (a : ℝ) ^ (j - r) :=
          mul_le_mul (hm_le.trans hpi_le) hch_le (Nat.cast_nonneg _) (by positivity)
      _ = 4 * Real.exp 12 * v3TwoLayerT n p * (8 ^ r * (a : ℝ) ^ (j - r)) := by ring
      _ = 4 * Real.exp 12 * v3TwoLayerT n p * (a : ℝ) ^ j * (8 / (a : ℝ)) ^ r := by rw [hpow_eq]; ring
  calc ∑ r ∈ Finset.range (j + 1), m (a - 2 - r) * ((a - 2 - r).choose h : ℝ)
      ≤ ∑ r ∈ Finset.range (j + 1), 4 * Real.exp 12 * v3TwoLayerT n p * (a : ℝ) ^ j * (8 / (a : ℝ)) ^ r :=
        Finset.sum_le_sum hterm
    _ = 4 * Real.exp 12 * v3TwoLayerT n p * (a : ℝ) ^ j * ∑ r ∈ Finset.range (j + 1), (8 / (a : ℝ)) ^ r :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * Real.exp 12 * v3TwoLayerT n p * (a : ℝ) ^ j * 2 := by
        have ha16 : (16 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge16
        have hr_le : 8 / (a : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith only [ha16])]; linarith only [ha16]
        have hgeom := (sum_range_pow_le_inv_one_sub (by positivity) (by linarith only [hr_le]) (j + 1)).trans
          (by rw [div_le_iff₀ (by linarith only [hr_le])]; linarith only [hr_le] : 1 / (1 - 8 / (a : ℝ)) ≤ 2)
        exact mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 8 * Real.exp 12 * v3TwoLayerT n p * (a : ℝ) ^ j := by ring

/-! ### Part 3: Lemma 12.3 — All Three Overlap Sum Bounds -/

/-- Scalar facts shared by the three overlap sums, in terms of `L = log n`, `H = 1 / q`,
`s₀`, `s = n / k`, `z = exp q' - 1`, the cut `a` and the demand scale `T`. -/
structure OvFacts (n k : ℕ) (p q' L H q s₀ s z T : ℝ) (a : ℕ) : Prop where
  hL36 : (10 : ℝ) ^ 36 ≤ L
  hL6 : (10 : ℝ) ^ 6 ≤ L
  hL_pos : 0 < L
  hp1 : p ≤ 1 / 2
  hH_ge8 : (10 : ℝ) ^ 8 ≤ H
  hH_pos : 0 < H
  hH_hi : H ≤ L / 2
  hq_pos : 0 < q
  hq_eq : q = 1 / H
  hqdef : q = v3q p
  hqp : Real.exp (-q) = 1 - p
  hn_pos : (0 : ℝ) < (n : ℝ)
  hL_n : 100 * L ^ 4 ≤ (n : ℝ)
  hLn : Real.exp L = (n : ℝ)
  hk_pos : (0 : ℝ) < (k : ℝ)
  hk_le_n : (k : ℝ) ≤ (n : ℝ)
  hn_ge_L38 : L ^ 38 ≤ (n : ℝ)
  hlogL_pos : 0 < Real.log L
  hlogL_tiny : Real.log L ≤ L / 10000
  hs₀_pos : 0 < s₀
  hs₀_lo : H * L ≤ s₀
  hs₀_leL2 : s₀ ≤ L ^ 2
  hqs₀ : q * s₀ / 2 = Real.log ((n : ℝ) / s₀)
  hlog_lo : (97 / 100 : ℝ) * L ≤ Real.log ((n : ℝ) / s₀)
  hlog_hi : Real.log ((n : ℝ) / s₀) ≤ L
  ha_hi : (a : ℝ) ≤ s₀ + 2 * H + 4
  ha_le4L2 : (a : ℝ) ≤ 4 * L ^ 2
  ha_ge16 : 16 ≤ a
  hs_lo : s₀ - 1 / 2 ≤ s
  hs_hi : s ≤ s₀ + 1 / 2
  hs_ge_half : (1 / 2 : ℝ) * (H * L) ≤ s
  hs_pos : 0 < s
  hq'_diff : |q' - q| ≤ L ^ 10 / (n : ℝ)
  hq'_pos : 0 < q'
  hq'_le : q' ≤ (1001 / 1000 : ℝ) * q
  hz_nn : 0 ≤ z
  h1z : 1 + z = Real.exp q'
  hT_nn : 0 ≤ T
  hT_le : T ≤ (n : ℝ)
  hmu_a2 : (n : ℝ) ^ 2 / L ^ 6 ≤ v3Mu n p (a - 2)

/-- Factorial-moment facts for one regular histogram used in the three overlap sums. -/
structure OvHist (k a : ℕ) (s H T : ℝ) (m : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ m i
  tot : ∀ h, histPsi a m h ≤ 3 * (k : ℝ) * ((a : ℝ) ^ h / (h.factorial : ℝ))
  sum : ∑ i ∈ Finset.range (a - 1), m i ≤ 3 * (k : ℝ)
  tail : ∀ h : ℕ, s + H < (h : ℝ) → h ≤ a - 2 →
    histPsi a m h ≤ 8 * Real.exp 12 * T * (a : ℝ) ^ (a - 2 - h)

lemma ov_log_le_tiny {L : ℝ} (hL6 : (10 : ℝ) ^ 6 ≤ L) : Real.log L ≤ L / 10000 := by
  have h1 : L / 100000 > 0 := by linarith only [hL6]
  have h2 : Real.log L = Real.log (L / 100000) + Real.log 100000 := by
    rw [← Real.log_mul h1.ne' (by norm_num)]; congr 1; ring
  have h3 : Real.log (L / 100000) ≤ L / 100000 := by linarith only [Real.log_le_sub_one_of_pos h1]
  have h4 : Real.log 100000 ≤ 12 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.71 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h12 : Real.exp 12 = (Real.exp 1) ^ 12 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h12]
    calc (100000 : ℝ) ≤ (2.71 : ℝ) ^ 12 := by norm_num
      _ ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) he.le 12
  linarith only [h2, h3, h4, hL6]

lemma ov_self_le_pow {L : ℝ} (hL : 1 ≤ L) {j : ℕ} (hj : 1 ≤ j) : L ≤ L ^ j :=
  le_self_pow₀ hL (by omega)

set_option maxHeartbeats 800000 in
/-- The standing hypotheses of Lemma 12.3 give all scalar facts of `OvFacts`. -/
lemma ovFacts_of {n k : ℕ} {p q' : ℝ}
    (hL : (10 : ℝ) ^ 36 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 24 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    (hq'_diff : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ)) :
    OvFacts n k p q' (v3L n) (v3H p) (v3q p) (v3S0 n p) ((n : ℝ) / (k : ℝ))
      (Real.exp q' - 1) (v3TwoLayerT n p) (v3ACut n p) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    lt_of_lt_of_le (by have : 0 < v3L n := by linarith only [hL]
                       positivity) hL_n
  have hLn : Real.exp (v3L n) = (n : ℝ) := Real.exp_log hn_pos
  have hn_ge_L38 : (v3L n) ^ 38 ≤ (n : ℝ) := v3L_pow38_le_n hL
  have hH_pos : 0 < v3H p := v3H_pos hp0 (by linarith only [hp1])
  have hq_pos : 0 < v3q p := v3q_pos hp0 (by linarith only [hp1])
  have hq_eq : v3q p = 1 / v3H p := by unfold v3H; rw [one_div_one_div]
  have hqp : Real.exp (-v3q p) = 1 - p := by
    unfold v3q; rw [neg_neg, Real.exp_log (by linarith only [hp1])]
  have hloc := v3ACut_location_bounds (by linarith only [hL]) hp0 hp1 (le_trans (le_max_right _ _) hH_lo)
    (by linarith only [hH_hi, hL]) hL_n
  have hs_bds := v3S0_and_v3D_bounds (by linarith only [hL]) hp0 hp1 (le_trans (le_max_right _ _) hH_lo)
    (by linarith only [hH_hi, hL])
  have h2n : 2 ≤ n := by
    have h1 : v3L n ≤ (v3L n) ^ 38 := ov_self_le_pow (by linarith only [hL]) (by omega)
    have : (2 : ℝ) ≤ (n : ℝ) := by linarith only [h1, hL, hn_ge_L38]
    exact_mod_cast this
  have hspec := (v3S0_spec h2n hp0 (by linarith only [hp1])).2.2
  have ha_lo := hloc.1.1
  have ha_hi := hloc.1.2
  have hmu_a2 := hloc.2.2.2.1.2.2
  have hs1 := hs_bds.1
  have hs₀_hi := hs_bds.2.1
  have hlog_lo0 := hs_bds.2.2.1
  have hlog_hi := hs_bds.2.2.2.1
  clear hloc hs_bds
  have hT_eq : v3TwoLayerT n p = (n : ℝ) * Real.exp (-2 * v3H p) / (v3L n * (v3H p) ^ (3 / 2 : ℝ)) := rfl
  generalize v3TwoLayerT n p = T at *
  generalize hs_def : (n : ℝ) / (k : ℝ) = s at *
  generalize v3S0 n p = s₀ at *
  generalize v3H p = H at *
  generalize v3L n = L at *
  generalize v3ACut n p = a at *
  generalize hqdef : v3q p = q at hq_pos hq_eq hqp hq'_diff ⊢
  have hL6 : (10 : ℝ) ^ 6 ≤ L := by linarith only [hL]
  have hL_pos : 0 < L := by linarith only [hL6]
  have hH_ge24 : (10 : ℝ) ^ 24 ≤ H := le_trans (le_max_left _ _) hH_lo
  have hH_ge8 : (10 : ℝ) ^ 8 ≤ H := by linarith only [hH_ge24]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith only [hL6])
  have hlogL_tiny := ov_log_le_tiny hL6
  have hHL_pos : 0 < H * L := mul_pos hH_pos hL_pos
  have hHL8 : (10 : ℝ) ^ 8 * L ≤ H * L := mul_le_mul_of_nonneg_right hH_ge8 hL_pos.le
  have hs₀_lo : H * L ≤ s₀ := by
    refine le_trans ?_ hs1
    have : L ≤ 2 * (L - 3 * Real.log L) := by linarith only [hlogL_tiny, hL_pos]
    have := mul_le_mul_of_nonneg_left this hH_pos.le
    linarith only [this]
  have hs₀_leL2 : s₀ ≤ L ^ 2 := by
    have := mul_le_mul_of_nonneg_right hH_hi hL_pos.le
    linarith only [this, hs₀_hi]
  have hs₀_pos : 0 < s₀ := by linarith only [hs₀_lo, hHL_pos]
  have hLL2 : (10 : ℝ) ^ 6 * L ≤ L ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hL6 hL_pos.le
  have ha_le4L2 : (a : ℝ) ≤ 4 * L ^ 2 := by linarith only [ha_hi, hs₀_leL2, hH_hi, hL6, hLL2]
  have ha_ge16 : 16 ≤ a := by
    have : (16 : ℝ) ≤ (a : ℝ) := by linarith only [ha_lo, hs₀_lo, hHL8, hL6, hH_ge8]
    exact_mod_cast this
  have hL_neg13 : L ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hL6]) (by norm_num)
  have hs_band1 : |s - s₀| ≤ 1 / 2 := hk_band.trans (by linarith only [hL_neg13])
  have hs_lo : s₀ - 1 / 2 ≤ s := by linarith only [(abs_le.mp hs_band1).1]
  have hs_hi : s ≤ s₀ + 1 / 2 := by linarith only [(abs_le.mp hs_band1).2]
  have hs_ge_half : (1 / 2 : ℝ) * (H * L) ≤ s := by linarith only [hs_lo, hs₀_lo, hHL8, hL6]
  have hs_pos : 0 < s := by linarith only [hs_ge_half, hHL_pos]
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ s := by linarith only [hs_ge_half, hHL8, hL6]
    have hnk : (n : ℝ) = s * (k : ℝ) := (div_eq_iff hk_pos.ne').mp hs_def
    rw [hnk]; exact le_mul_of_one_le_left hk_pos.le h1
  have hsmall : L ^ 10 / (n : ℝ) ≤ (1 / 1000 : ℝ) * q := by
    have h2 : L ^ 10 / (n : ℝ) ≤ 1 / L ^ 28 := by
      rw [div_le_div_iff₀ hn_pos (pow_pos hL_pos 28)]
      have hrew : L ^ 10 * L ^ 28 = L ^ 38 := by ring
      linarith only [hn_ge_L38, hrew]
    have h3 : 1 / L ^ 28 ≤ (1 / 1000 : ℝ) * q := by
      rw [hq_eq, mul_one_div, div_le_div_iff₀ (pow_pos hL_pos 28) hH_pos]
      have h1 : L ^ 2 ≤ L ^ 28 := pow_le_pow_right₀ (by linarith only [hL6]) (by omega)
      linarith only [hH_hi, h1, hLL2, hL_pos]
    exact h2.trans h3
  have hq'_pos : 0 < q' := by linarith only [(abs_le.mp hq'_diff).1, hsmall, hq_pos]
  have hq'_le : q' ≤ (1001 / 1000 : ℝ) * q := by linarith only [(abs_le.mp hq'_diff).2, hsmall]
  have hden : 1 ≤ L * H ^ (3 / 2 : ℝ) := by
    have hH1 : 1 ≤ H ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith only [hH_ge8]) (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hL6]) hH1
  have hT_nn : 0 ≤ T := by
    rw [hT_eq]; exact div_nonneg (by positivity) (by linarith only [hden])
  have hT_le : T ≤ (n : ℝ) := by
    rw [hT_eq]
    have he1 : Real.exp (-2 * H) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hH_pos])
    calc (n : ℝ) * Real.exp (-2 * H) / (L * H ^ (3 / 2 : ℝ))
        ≤ ((n : ℝ) * 1) / 1 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he1 hn_pos.le) zero_lt_one hden
      _ = (n : ℝ) := by ring
  have hqs₀ : q * s₀ / 2 = Real.log ((n : ℝ) / s₀) := by
    have h1 : q * H = 1 := by rw [hq_eq]; exact one_div_mul_cancel hH_pos.ne'
    calc q * s₀ / 2 = q * (2 * H * Real.log ((n : ℝ) / s₀)) / 2 := by rw [← hspec]
      _ = (q * H) * Real.log ((n : ℝ) / s₀) := by ring
      _ = Real.log ((n : ℝ) / s₀) := by rw [h1, one_mul]
  exact {
    hL36 := hL, hL6 := hL6, hL_pos := hL_pos, hp1 := hp1, hH_ge8 := hH_ge8, hH_pos := hH_pos
    hH_hi := hH_hi, hq_pos := hq_pos, hq_eq := hq_eq, hqdef := hqdef.symm, hqp := hqp, hn_pos := hn_pos
    hL_n := hL_n, hLn := hLn, hk_pos := hk_pos, hk_le_n := hk_le_n, hn_ge_L38 := hn_ge_L38
    hlogL_pos := hlogL_pos, hlogL_tiny := hlogL_tiny, hs₀_pos := hs₀_pos, hs₀_lo := hs₀_lo
    hs₀_leL2 := hs₀_leL2, hqs₀ := hqs₀
    hlog_lo := by linarith only [hlog_lo0, hlogL_tiny, hL_pos]
    hlog_hi := hlog_hi, ha_hi := ha_hi, ha_le4L2 := ha_le4L2, ha_ge16 := ha_ge16
    hs_lo := hs_lo, hs_hi := hs_hi, hs_ge_half := hs_ge_half, hs_pos := hs_pos
    hq'_diff := hq'_diff, hq'_pos := hq'_pos, hq'_le := hq'_le
    hz_nn := by linarith only [Real.one_le_exp hq'_pos.le]
    h1z := by ring
    hT_nn := hT_nn, hT_le := hT_le, hmu_a2 := hmu_a2 }

/-- A regular histogram satisfies all factorial-moment facts of `OvHist`. -/
lemma ovHist_of {n k : ℕ} {p C_reg : ℝ} {m : ℕ → ℝ}
    (hL : (10 : ℝ) ^ 36 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 24 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    (hC_nn : 0 ≤ C_reg) (hC_le : C_reg ≤ (v3L n) ^ 4)
    (hreg : isRegularHist n k p C_reg m) :
    OvHist k (v3ACut n p) ((n : ℝ) / (k : ℝ)) (v3H p) (v3TwoLayerT n p) m := by
  have hH8 : max (10 ^ 8 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p :=
    le_trans (max_le_max (by norm_num) le_rfl) hH_lo
  have htot : ∀ h, histPsi (v3ACut n p) m h
      ≤ 3 * (k : ℝ) * ((v3ACut n p : ℝ) ^ h / (h.factorial : ℝ)) := fun h =>
    histPsi_le_total (by linarith only [hL]) hp0 hp1 hH8 hH_hi hL_n hk1 hk_band hC_nn hC_le hreg
  refine ⟨hreg.1, htot, ?_, fun h h1 h2 =>
    histPsi_tail_le hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band hreg h1 h2⟩
  have h0 := htot 0
  simpa [histPsi] using h0

section OvSums

variable {n k a : ℕ} {p q' L H q s₀ s z T : ℝ} {m m' : ℕ → ℝ}

lemma OvFacts.le_n (F : OvFacts n k p q' L H q s₀ s z T a) {h : ℕ} (hh : h ≤ a) : 2 * h ≤ n := by
  have h1 : (h : ℝ) ≤ 4 * L ^ 2 := le_trans (by exact_mod_cast hh) F.ha_le4L2
  have h2 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith only [F.hL6]) (by omega)
  have : (2 : ℝ) * (h : ℝ) ≤ (n : ℝ) := by linarith only [h1, h2, F.hL_n, pow_pos F.hL_pos 4]
  exact_mod_cast this

lemma OvFacts.mu_pos (F : OvFacts n k p q' L H q s₀ s z T a) {h : ℕ} (hh : h ≤ a) : 0 < v3Mu n p h := by
  have h1p : 0 < 1 - p := by linarith only [F.hp1]
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by have := F.le_n hh; omega))) (pow_pos h1p _)

lemma ov_sq_le {h : ℕ} (hh : (h : ℝ) ≤ 4 * L ^ 2) :
    (h : ℝ) ^ 2 ≤ 16 * L ^ 4 := by
  have := pow_le_pow_left₀ (Nat.cast_nonneg h) hh 2
  linarith only [this, show (4 * L ^ 2) ^ 2 = 16 * L ^ 4 by ring]

lemma OvFacts.exp_neg_two (F : OvFacts n k p q' L H q s₀ s z T a) :
    Real.exp (-2 * L) = 1 / (n : ℝ) ^ 2 := by
  rw [show -2 * L = -(((2 : ℕ) : ℝ) * L) by push_cast; ring, Real.exp_neg, one_div,
    Real.exp_natCast_mul, F.hLn]

lemma OvFacts.L3 (F : OvFacts n k p q' L H q s₀ s z T a) :
    0 < L ^ (-(3 : ℝ)) ∧ L ^ (-(3 : ℝ)) = 1 / L ^ 3 ∧ L ^ (-(3 : ℝ)) ≤ 1 / 2 := by
  have h3 : L ^ (-(3 : ℝ)) = 1 / L ^ 3 := by
    rw [Real.rpow_neg F.hL_pos.le, one_div]; norm_cast
  refine ⟨Real.rpow_pos_of_pos F.hL_pos _, h3, ?_⟩
  rw [h3, div_le_div_iff₀ (pow_pos F.hL_pos 3) (by norm_num)]
  have h1 : L ≤ L ^ 3 := ov_self_le_pow (by linarith only [F.hL6]) (by omega)
  linarith only [h1, F.hL6]

lemma ov_choose_two_le (h : ℕ) : (h.choose 2 : ℝ) ≤ (h : ℝ) ^ 2 / 2 := by
  have h2 := choose_le_pow_div_factorial h 2
  norm_num [Nat.factorial] at h2; exact h2

lemma OvFacts.coeff_exp (F : OvFacts n k p q' L H q s₀ s z T a) (h : ℕ) :
    overlapCoeff z h ≤ Real.exp (q' * (h.choose 2 : ℝ)) := by
  calc overlapCoeff z h ≤ (1 + z) ^ h.choose 2 := overlapCoeff_le F.hz_nn h
    _ = (Real.exp q') ^ h.choose 2 := by rw [F.h1z]
    _ = Real.exp (q' * (h.choose 2 : ℝ)) := by rw [← Real.exp_natCast_mul, mul_comm]

lemma OvFacts.coeff_exp_sq (F : OvFacts n k p q' L H q s₀ s z T a) (h : ℕ) :
    overlapCoeff z h ≤ Real.exp (q' * (h : ℝ) ^ 2 / 2) := by
  refine (F.coeff_exp h).trans (Real.exp_le_exp.mpr ?_)
  have := mul_le_mul_of_nonneg_left (ov_choose_two_le h) F.hq'_pos.le
  linarith only [this]

/-- `(n / v)^h ≤ e^{1/4}` for `h ≤ a` and `v ≥ n (1 - L^{-3})`. -/
lemma OvFacts.nv_pow (F : OvFacts n k p q' L H q s₀ s z T a) {h : ℕ} (hh_le4L2 : (h : ℝ) ≤ 4 * L ^ 2)
    {v : ℝ} (hv : (n : ℝ) * (1 - L ^ (-(3 : ℝ))) ≤ v) :
    0 < v ∧ ((n : ℝ) / v) ^ h ≤ Real.exp (1 / 4 : ℝ) := by
  have hL_pos := F.hL_pos
  have hL6 := F.hL6
  have hn_pos := F.hn_pos
  obtain ⟨hy_pos, hy_eq, hy_le⟩ := F.L3
  generalize L ^ (-(3 : ℝ)) = y at *
  have hv_pos : 0 < v := lt_of_lt_of_le (mul_pos hn_pos (by linarith only [hy_le])) hv
  refine ⟨hv_pos, ?_⟩
  have hnv : (n : ℝ) / v ≤ 1 + 2 * y := by
    rw [div_le_iff₀ hv_pos]
    have hge1 : 1 ≤ (1 - y) * (1 + 2 * y) := by
      have := mul_nonneg hy_pos.le (show 0 ≤ 1 - 2 * y by linarith only [hy_le])
      linarith only [this]
    have hstep := mul_le_mul_of_nonneg_right hv (show 0 ≤ 1 + 2 * y by linarith only [hy_pos])
    have := mul_le_mul_of_nonneg_left hge1 hn_pos.le
    linarith only [hstep, this]
  have hnv_exp : (n : ℝ) / v ≤ Real.exp (2 * y) :=
    hnv.trans (by linarith only [Real.add_one_le_exp (2 * y)])
  calc ((n : ℝ) / v) ^ h ≤ (Real.exp (2 * y)) ^ h := pow_le_pow_left₀ (by positivity) hnv_exp h
    _ = Real.exp ((h : ℝ) * (2 * y)) := by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp (1 / 4 : ℝ) := by
        apply Real.exp_le_exp.mpr
        rw [hy_eq]
        calc (h : ℝ) * (2 * (1 / L ^ 3)) ≤ (4 * L ^ 2) * (2 * (1 / L ^ 3)) := by gcongr
          _ = 8 / L := by field_simp; norm_num
          _ ≤ 1 / 4 := by rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith only [hL6]

/-- Shared bound `h! * a_h / v^h ≤ 2 / μ_h` for `h ≤ a - 2` and `v ≥ n (1 - L^{-3})` (`eq:v3-tl-ahmu`). -/
lemma OvFacts.coeff_div_mu (F : OvFacts n k p q' L H q s₀ s z T a) {h : ℕ} (hh : h ≤ a)
    {v : ℝ} (hv : (n : ℝ) * (1 - L ^ (-(3 : ℝ))) ≤ v) :
    (h.factorial : ℝ) * overlapCoeff z h / v ^ h ≤ 2 / v3Mu n p h := by
  have hh_le4L2 : (h : ℝ) ≤ 4 * L ^ 2 := le_trans (by exact_mod_cast hh) F.ha_le4L2
  obtain ⟨hv_pos, hnv_pow⟩ := F.nv_pow hh_le4L2 hv
  have hmu_pos := F.mu_pos hh
  have hL_pos := F.hL_pos
  have hL6 := F.hL6
  have hn_pos := F.hn_pos
  have hn_ge_L38 := F.hn_ge_L38
  have hq'_diff := F.hq'_diff
  have hmu_eq : v3Mu n p h = ((n.descFactorial h : ℝ) / (h.factorial : ℝ)) * Real.exp (-q * (h.choose 2 : ℝ)) := by
    unfold v3Mu
    have hch : (n.choose h : ℝ) = (n.descFactorial h : ℝ) / (h.factorial : ℝ) := by
      have hnat : n.choose h * h.factorial = n.descFactorial h := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      have hR : (n.choose h : ℝ) * (h.factorial : ℝ) = (n.descFactorial h : ℝ) := by exact_mod_cast hnat
      have hne : (h.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos h).ne'
      field_simp [hne]; linarith only [hR]
    have hexp : Real.exp (-q * (h.choose 2 : ℝ)) = (1 - p) ^ (h.choose 2) := by
      rw [mul_comm, Real.exp_natCast_mul, F.hqp]
    rw [hch, hexp]
  have hdesc_le : (n.descFactorial h : ℝ) ≤ (n : ℝ) ^ h := by exact_mod_cast Nat.descFactorial_le_pow n h
  have hqq_exp : Real.exp ((q' - q) * (h.choose 2 : ℝ)) ≤ Real.exp (1 / 4 : ℝ) := by
    apply Real.exp_le_exp.mpr
    have hB_le : (h.choose 2 : ℝ) ≤ 8 * L ^ 4 := by
      have h1 := ov_choose_two_le h
      have h2 := ov_sq_le hh_le4L2
      linarith only [h1, h2]
    calc (q' - q) * (h.choose 2 : ℝ) ≤ (L ^ 10 / (n : ℝ)) * (8 * L ^ 4) :=
          mul_le_mul (abs_le.mp hq'_diff).2 hB_le (Nat.cast_nonneg _) (by positivity)
      _ = 8 * L ^ 14 / (n : ℝ) := by ring
      _ ≤ 8 * L ^ 14 / L ^ 38 := div_le_div_of_nonneg_left (by positivity) (pow_pos hL_pos 38) hn_ge_L38
      _ = 8 / L ^ 24 := by field_simp
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (pow_pos hL_pos 24) (by norm_num)]
          have : L ≤ L ^ 24 := ov_self_le_pow (by linarith only [hL6]) (by omega)
          linarith only [this, hL6]
  have h2_ge : Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ 2 := by
    rw [← Real.exp_add, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
    linarith only [exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  rw [div_le_div_iff₀ (pow_pos hv_pos h) hmu_pos]
  calc (h.factorial : ℝ) * overlapCoeff z h * v3Mu n p h
      ≤ (h.factorial : ℝ) * Real.exp (q' * (h.choose 2 : ℝ))
          * (((n.descFactorial h : ℝ) / (h.factorial : ℝ)) * Real.exp (-q * (h.choose 2 : ℝ))) := by
        rw [← hmu_eq]; gcongr; exact F.coeff_exp h
    _ = (n.descFactorial h : ℝ) * Real.exp ((q' - q) * (h.choose 2 : ℝ)) := by
        have hfac_ne : (h.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos h).ne'
        have hexp : Real.exp (q' * (h.choose 2 : ℝ)) * Real.exp (-q * (h.choose 2 : ℝ))
            = Real.exp ((q' - q) * (h.choose 2 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        rw [← hexp]; field_simp
    _ ≤ (n : ℝ) ^ h * Real.exp (1 / 4 : ℝ) :=
        mul_le_mul hdesc_le hqq_exp (Real.exp_pos _).le (pow_nonneg hn_pos.le h)
    _ = ((n : ℝ) / v) ^ h * Real.exp (1 / 4 : ℝ) * v ^ h := by
        have := (pow_pos hv_pos h).ne'
        rw [div_pow]; field_simp
    _ ≤ Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) * v ^ h := by gcongr
    _ ≤ 2 * v ^ h := mul_le_mul_of_nonneg_right h2_ge (pow_nonneg hv_pos.le h)

/-- Lower bound for `log μ_h` in the middle regime `0.85 s ≤ h ≤ s + H`. -/
lemma OvFacts.log_mu_mid (F : OvFacts n k p q' L H q s₀ s z T a) {h : ℕ} (hha : h ≤ a)
    (hh_lo : (85 / 100 : ℝ) * s ≤ (h : ℝ)) (hh_hi : (h : ℝ) ≤ s + H) :
    (47 / 100 : ℝ) * s + (if (h : ℝ) - s₀ < 0 then (8 / 10 : ℝ) * (-((h : ℝ) - s₀)) * L else 0)
      ≤ Real.log (v3Mu n p h) := by
  have hL_pos := F.hL_pos
  have hL6 := F.hL6
  have hn_pos := F.hn_pos
  have hH_pos := F.hH_pos
  have hH_ge8 := F.hH_ge8
  have hs_pos := F.hs_pos
  have hs₀_pos := F.hs₀_pos
  have hs₀_lo := F.hs₀_lo
  have hs_lo := F.hs_lo
  have hs_hi := F.hs_hi
  have hs_ge_half := F.hs_ge_half
  have hq_pos := F.hq_pos
  have hq_eq := F.hq_eq
  have hqs₀ := F.hqs₀
  have hlogL_tiny := F.hlogL_tiny
  have hHL8 : (10 : ℝ) ^ 8 * L ≤ H * L := mul_le_mul_of_nonneg_right hH_ge8 hL_pos.le
  have hHL6 : H * (10 : ℝ) ^ 6 ≤ H * L := mul_le_mul_of_nonneg_left hL6 hH_pos.le
  have hh_le4L2 : (h : ℝ) ≤ 4 * L ^ 2 := le_trans (by exact_mod_cast hha) F.ha_le4L2
  have hh_ge1 : 1 ≤ h := by
    have : (1 : ℝ) ≤ (h : ℝ) := by linarith only [hh_lo, hs_ge_half, hHL8, hL6]
    exact_mod_cast this
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh_ge1
  have h2h_le_n : 2 * h ≤ n := F.le_n hha
  have h1p : 0 < 1 - p := by linarith only [F.hp1]
  have h4L : 4 * L ≤ (1 / 1000 : ℝ) * s := by linarith only [hs_ge_half, hHL8, hL_pos]
  set w := (h : ℝ) - s₀ with hw_def
  have hch := (log_choose_two_sided hh_ge1 h2h_le_n).1
  have hlog_mu : Real.log (v3Mu n p h) = Real.log (n.choose h : ℝ) - q * (h.choose 2 : ℝ) := by
    unfold v3Mu
    rw [Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne' (pow_pos h1p _).ne', Real.log_pow,
      ← F.hqp, Real.log_exp]
    ring
  have hB : (h.choose 2 : ℝ) = (h : ℝ) * ((h : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ h
  have hlog_split : Real.log ((n : ℝ) / (h : ℝ)) = Real.log ((n : ℝ) / s₀) - Real.log ((h : ℝ) / s₀) := by
    rw [Real.log_div hn_pos.ne' hh_pos.ne', Real.log_div hn_pos.ne' hs₀_pos.ne', Real.log_div hh_pos.ne' hs₀_pos.ne']; ring
  have hmain : (h : ℝ) * (1 - Real.log ((h : ℝ) / s₀) - q * w / 2) - 4 * L ≤ Real.log (v3Mu n p h) := by
    have herr : (h : ℝ) ^ 2 / (n : ℝ) + Real.log (2 * Real.pi * (h : ℝ)) / 2 + 1 ≤ 4 * L := by
      have h1 : (h : ℝ) ^ 2 / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        linarith only [ov_sq_le hh_le4L2, F.hL_n, pow_pos hL_pos 4]
      have h2 : Real.log (2 * Real.pi * (h : ℝ)) ≤ 3 * Real.log L := by
        have hle : 2 * Real.pi * (h : ℝ) ≤ L ^ 3 := by
          have h3 : 2 * Real.pi * (h : ℝ) ≤ 8 * (4 * L ^ 2) :=
            mul_le_mul (by linarith only [Real.pi_lt_four]) hh_le4L2 hh_pos.le (by norm_num)
          have h4 : 32 * L ^ 2 ≤ L * L ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith only [hL6]) (sq_nonneg L)
          linarith only [h3, h4, show L ^ 3 = L * L ^ 2 by ring]
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this; exact_mod_cast this
      linarith only [h1, h2, hL6, hlogL_tiny]
    have halg : (h : ℝ) * Real.log ((n : ℝ) / (h : ℝ)) + (h : ℝ) - q * ((h : ℝ) * ((h : ℝ) - 1) / 2)
        = (h : ℝ) * (1 - Real.log ((h : ℝ) / s₀) - q * w / 2) + q * (h : ℝ) / 2 := by
      rw [hlog_split, ← hqs₀, hw_def]; ring
    have hqh_nn : 0 ≤ q * (h : ℝ) / 2 := by positivity
    rw [hB] at hlog_mu
    linarith only [hlog_mu, hch, herr, halg, hqh_nn]
  split_ifs with hw_neg
  · -- `w < 0`: `-log(h / s₀) ≥ 0` and `-q h w / 2 = (h / s₀) * log(n / s₀) * (-w) ≥ 0.80 * (-w) * L`!
    have hlog_np : Real.log ((h : ℝ) / s₀) ≤ 0 := Real.log_nonpos (by positivity) (by rw [div_le_one hs₀_pos]; linarith only [hw_neg])
    have hh_ge84 : (84 / 100 : ℝ) * s₀ ≤ (h : ℝ) := by linarith only [hh_lo, hs_lo, hs₀_lo, hHL8, hL6]
    have hqw : (8 / 10 : ℝ) * (-w) * L ≤ (h : ℝ) * (-q * w / 2) := by
      have h1 : (h : ℝ) * (-q * w / 2) = ((h : ℝ) / s₀) * (q * s₀ / 2) * (-w) := by field_simp
      rw [h1, hqs₀]
      have hfrac : (84 / 100 : ℝ) ≤ (h : ℝ) / s₀ := by rw [le_div_iff₀ hs₀_pos]; exact hh_ge84
      have hprod : (8 / 10 : ℝ) * L ≤ ((h : ℝ) / s₀) * Real.log ((n : ℝ) / s₀) := by
        have := mul_le_mul hfrac F.hlog_lo (by positivity) (by positivity)
        linarith only [this, hL_pos]
      have := mul_le_mul_of_nonneg_right hprod (show 0 ≤ -w by linarith only [hw_neg])
      linarith only [this]
    have hneg : (h : ℝ) * Real.log ((h : ℝ) / s₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh_pos.le hlog_np
    linarith only [hmain, hneg, hqw, h4L, hh_lo, hs_pos]
  · -- `w ≥ 0`: `log(h / s₀) ≤ w / s₀ ≤ 1 / 100` and `q w / 2 ≤ (H + 1) / (2 H) ≤ 51 / 100`!
    push Not at hw_neg
    have hw_le : w ≤ H + 1 := by rw [hw_def]; linarith only [hh_hi, hs_hi]
    have hlog_le : Real.log ((h : ℝ) / s₀) ≤ 1 / 100 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (h : ℝ) / s₀ by positivity)
      have h2 : (h : ℝ) / s₀ - 1 = w / s₀ := by rw [hw_def]; field_simp
      have h3 : w / s₀ ≤ 1 / 100 := by
        rw [div_le_iff₀ hs₀_pos]; linarith only [hw_le, hs₀_lo, hHL6, hH_ge8]
      linarith only [h1, h2, h3]
    have hqw_le : q * w / 2 ≤ 51 / 100 := by
      have h1 := mul_le_mul_of_nonneg_left hw_le hq_pos.le
      have h2 : q * H = 1 := by rw [hq_eq]; exact one_div_mul_cancel hH_pos.ne'
      have h3 : q ≤ 1 / 100 := by
        rw [hq_eq]; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hH_ge8])
      linarith only [h1, h2, h3]
    have hcoeff : (48 / 100 : ℝ) ≤ 1 - Real.log ((h : ℝ) / s₀) - q * w / 2 := by linarith only [hlog_le, hqw_le]
    have hh_ge99s : (99 / 100 : ℝ) * s ≤ (h : ℝ) := by
      linarith only [hw_neg, hw_def, hs_hi, hs_ge_half, hHL8, hL6]
    have := mul_le_mul_of_nonneg_left hcoeff hh_pos.le
    linarith only [hmain, this, hh_ge99s, h4L, hs_pos]

/-- `C(t, h) ≤ exp((|h - s₀| + 2 H + 6) log(4 L²))` for `t ≤ a`. -/
lemma OvFacts.choose_mid (F : OvFacts n k p q' L H q s₀ s z T a) {h t : ℕ} (ht : t ≤ a) :
    (t.choose h : ℝ) ≤ Real.exp ((|(h : ℝ) - s₀| + 2 * H + 6) * Real.log (4 * L ^ 2)) := by
  have hL_pos := F.hL_pos
  by_cases hth : h ≤ t
  · have h1 := choose_le_pow_sub hth
    have hta : (t : ℝ) ≤ 4 * L ^ 2 := le_trans (by exact_mod_cast ht) F.ha_le4L2
    have h2 : (t : ℝ) ^ (t - h) ≤ (4 * L ^ 2) ^ (t - h) := pow_le_pow_left₀ (Nat.cast_nonneg t) hta _
    have hsub_le : ((t - h : ℕ) : ℝ) ≤ |(h : ℝ) - s₀| + 2 * H + 6 := by
      rw [Nat.cast_sub hth]
      have ht_le : (t : ℝ) ≤ s₀ + 2 * H + 4 := le_trans (by exact_mod_cast ht) F.ha_hi
      linarith only [ht_le, neg_le_abs ((h : ℝ) - s₀)]
    have h4L2_ge1 : 1 ≤ 4 * L ^ 2 := by
      have := one_le_pow₀ (n := 2) (show 1 ≤ L by linarith only [F.hL6])
      linarith only [this]
    have hlog_nn : 0 ≤ Real.log (4 * L ^ 2) := Real.log_nonneg h4L2_ge1
    calc (t.choose h : ℝ) ≤ (4 * L ^ 2) ^ (t - h) := h1.trans h2
      _ = Real.exp (((t - h : ℕ) : ℝ) * Real.log (4 * L ^ 2)) := by
          rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsub_le hlog_nn)
  · rw [Nat.choose_eq_zero_of_lt (by omega : t < h), Nat.cast_zero]; exact (Real.exp_pos _).le

/-- Shared middle-regime bound (`0.85 s ≤ h ≤ s + H`):
`C(t₁, h) * C(t₂, h) / μ_h ≤ exp(-0.40 * s)` for all `t₁, t₂ ≤ a`. -/
lemma OvFacts.mid_mu (F : OvFacts n k p q' L H q s₀ s z T a) {h : ℕ} (hha : h ≤ a)
    (hh_lo : (85 / 100 : ℝ) * s ≤ (h : ℝ)) (hh_hi : (h : ℝ) ≤ s + H)
    {t₁ t₂ : ℕ} (ht₁ : t₁ ≤ a) (ht₂ : t₂ ≤ a) :
    (t₁.choose h : ℝ) * (t₂.choose h : ℝ) / v3Mu n p h ≤ Real.exp (-(4 / 10 : ℝ) * s) := by
  have hlog_mu_lo := F.log_mu_mid hha hh_lo hh_hi
  have hc₁ := F.choose_mid (h := h) ht₁
  have hc₂ := F.choose_mid (h := h) ht₂
  have hmu_pos := F.mu_pos hha
  have hL_pos := F.hL_pos
  have hL6 := F.hL6
  have hH_pos := F.hH_pos
  have hH_ge8 := F.hH_ge8
  have hs_ge_half := F.hs_ge_half
  have hlogL_pos := F.hlogL_pos
  have hlogL_tiny := F.hlogL_tiny
  have hs_pos := F.hs_pos
  have hs_hi := F.hs_hi
  have hHL8 : (10 : ℝ) ^ 8 * L ≤ H * L := mul_le_mul_of_nonneg_right hH_ge8 hL_pos.le
  generalize hw_def : (h : ℝ) - s₀ = w at *
  have hlog4L2 : Real.log (4 * L ^ 2) ≤ 3 * Real.log L := by
    have hle : 4 * L ^ 2 ≤ L ^ 3 := by
      have h4 : 4 * L ^ 2 ≤ L * L ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hL6]) (sq_nonneg L)
      linarith only [h4, show L ^ 3 = L * L ^ 2 by ring]
    have h := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at h; exact_mod_cast h
  have hHlog : H * Real.log L ≤ H * L / 10000 := by
    have := mul_le_mul_of_nonneg_left hlogL_tiny hH_pos.le
    linarith only [this]
  have hHlogL : (2 * H + 6) * (3 * Real.log L) ≤ (1 / 100 : ℝ) * s := by
    linarith only [hHlog, hlogL_tiny, hs_ge_half, hHL8, hL_pos]
  have hw_bound : 2 * |w| * (3 * Real.log L) ≤ (if w < 0 then (8 / 10 : ℝ) * (-w) * L else 0) + (1 / 100 : ℝ) * s := by
    split_ifs with hw_neg
    · rw [abs_of_neg hw_neg]
      have h1 : 6 * Real.log L ≤ (8 / 10 : ℝ) * L := by linarith only [hlogL_tiny, hL_pos]
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ -w by linarith only [hw_neg])
      linarith only [this, hs_pos]
    · push Not at hw_neg
      rw [abs_of_nonneg hw_neg]
      have hw_le : w ≤ H + 1 := by linarith only [hh_hi, hs_hi, hw_def]
      have := mul_le_mul_of_nonneg_right hw_le hlogL_pos.le
      linarith only [this, hHlogL, hlogL_pos]
  have hexp_diff : 2 * ((|w| + 2 * H + 6) * Real.log (4 * L ^ 2)) - Real.log (v3Mu n p h) ≤ -(4 / 10 : ℝ) * s := by
    have hmul := mul_le_mul_of_nonneg_left hlog4L2 (show 0 ≤ |w| + 2 * H + 6 by positivity)
    linarith only [hlog_mu_lo, hmul, hHlogL, hw_bound, hs_pos]
  calc (t₁.choose h : ℝ) * (t₂.choose h : ℝ) / v3Mu n p h
      ≤ (Real.exp ((|w| + 2 * H + 6) * Real.log (4 * L ^ 2))
          * Real.exp ((|w| + 2 * H + 6) * Real.log (4 * L ^ 2))) / Real.exp (Real.log (v3Mu n p h)) := by
        rw [Real.exp_log hmu_pos]
        exact div_le_div_of_nonneg_right (mul_le_mul hc₁ hc₂ (Nat.cast_nonneg _) (Real.exp_pos _).le) hmu_pos.le
    _ = Real.exp (2 * ((|w| + 2 * H + 6) * Real.log (4 * L ^ 2)) - Real.log (v3Mu n p h)) := by
        rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    _ ≤ Real.exp (-(4 / 10 : ℝ) * s) := Real.exp_le_exp.mpr hexp_diff

/-- One step of the `μ` tail: `n^{9/10} μ_i ≤ μ_{i-1}` for `s ≤ i ≤ a`. -/
lemma OvFacts.mu_step (F : OvFacts n k p q' L H q s₀ s z T a) {i : ℕ} (hia : i ≤ a) (hs_le' : s ≤ (i : ℝ)) :
    (n : ℝ) ^ (9 / 10 : ℝ) * v3Mu n p i ≤ v3Mu n p (i - 1) := by
  have hL_pos := F.hL_pos
  have hL6 := F.hL6
  have hn_pos := F.hn_pos
  have hH_pos := F.hH_pos
  have hH_ge8 := F.hH_ge8
  have hs₀_pos := F.hs₀_pos
  have hs₀_lo := F.hs₀_lo
  have hs_lo := F.hs_lo
  have hs_ge_half := F.hs_ge_half
  have hq_pos := F.hq_pos
  have hq_eq := F.hq_eq
  have hHL8 : (10 : ℝ) ^ 8 * L ≤ H * L := mul_le_mul_of_nonneg_right hH_ge8 hL_pos.le
  have hi1 : 1 ≤ i := by
    have : (1 : ℝ) ≤ (i : ℝ) := by linarith only [hs_le', hs_ge_half, hL6, hHL8]
    exact_mod_cast this
  have hin : i ≤ n := by have := F.le_n hia; omega
  have hmu_i_pos : 0 < v3Mu n p i := F.mu_pos hia
  refine (le_div_iff₀ hmu_i_pos).mp ?_
  rw [v3Mu_pred_div_v3Mu hi1 hin (by linarith only [F.hp1]), ← F.hqdef]
  have hexp_s₀ : Real.exp (q * s₀) = ((n : ℝ) / s₀) ^ 2 := by
    rw [show q * s₀ = ((2 : ℕ) : ℝ) * Real.log ((n : ℝ) / s₀) by rw [← F.hqs₀]; push_cast; ring,
      Real.exp_natCast_mul, Real.exp_log (div_pos hn_pos hs₀_pos)]
  have hqi_ge : q * s₀ - 1 ≤ q * ((i - 1 : ℕ) : ℝ) := by
    have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi1, Nat.cast_one]
    have h1 : s₀ - 2 ≤ ((i - 1 : ℕ) : ℝ) := by linarith only [hcast, hs_le', hs_lo]
    have h2 := mul_le_mul_of_nonneg_left h1 hq_pos.le
    have h2q : 2 * q ≤ 1 := by
      have h3 : q ≤ 1 / 100 := by
        rw [hq_eq]; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hH_ge8])
      linarith only [h3]
    linarith only [h2, h2q]
  have hexp_ge : ((n : ℝ) / s₀) ^ 2 * Real.exp (-1) ≤ Real.exp (q * ((i - 1 : ℕ) : ℝ)) := by
    calc ((n : ℝ) / s₀) ^ 2 * Real.exp (-1) = Real.exp (q * s₀ - 1) := by
          rw [sub_eq_add_neg, Real.exp_add, hexp_s₀]
      _ ≤ Real.exp (q * ((i - 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hqi_ge
  have hi_ge : s₀ / 2 ≤ (i : ℝ) := by linarith only [hs_le', hs_lo, hs₀_lo, hL6, hHL8]
  have hden_le : ((n - i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n - i + 1 ≤ n by omega)
  have hden_pos : (0 : ℝ) < ((n - i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfrac_ge : s₀ / (2 * (n : ℝ)) ≤ (i : ℝ) / ((n - i + 1 : ℕ) : ℝ) := by
    calc s₀ / (2 * (n : ℝ)) = (s₀ / 2) / (n : ℝ) := by ring
      _ ≤ (i : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hi_ge hn_pos.le
      _ ≤ (i : ℝ) / ((n - i + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have he1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
    linarith only [Real.exp_one_lt_d9]
  have hprod_ge : (n : ℝ) / (6 * L ^ 2) ≤ ((i : ℝ) / ((n - i + 1 : ℕ) : ℝ)) * Real.exp (q * ((i - 1 : ℕ) : ℝ)) := by
    calc (n : ℝ) / (6 * L ^ 2) ≤ (n : ℝ) / (6 * s₀) :=
          div_le_div_of_nonneg_left hn_pos.le (by positivity) (by linarith only [F.hs₀_leL2])
      _ = (s₀ / (2 * (n : ℝ))) * (((n : ℝ) / s₀) ^ 2 * (1 / 3)) := by field_simp; norm_num
      _ ≤ ((i : ℝ) / ((n - i + 1 : ℕ) : ℝ)) * (((n : ℝ) / s₀) ^ 2 * Real.exp (-1)) :=
          mul_le_mul hfrac_ge (mul_le_mul_of_nonneg_left he1 (by positivity)) (by positivity) (by positivity)
      _ ≤ ((i : ℝ) / ((n - i + 1 : ℕ) : ℝ)) * Real.exp (q * ((i - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
  refine le_trans ?_ hprod_ge
  rw [le_div_iff₀ (by positivity)]
  have h1 : 6 * L ^ 2 ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
    have hpow : (6 * L ^ 2) ^ 10 ≤ (n : ℝ) := by
      have h6 : (6 : ℝ) ^ 10 ≤ L ^ 18 := by
        have ha : (6 : ℝ) ^ 10 ≤ L := by linarith only [F.hL36]
        exact ha.trans (ov_self_le_pow (by linarith only [hL6]) (by omega))
      have hrew : (6 * L ^ 2) ^ 10 = (6 : ℝ) ^ 10 * L ^ 20 := by ring
      rw [hrew]
      calc (6 : ℝ) ^ 10 * L ^ 20 ≤ L ^ 18 * L ^ 20 := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = L ^ 38 := by ring
        _ ≤ (n : ℝ) := F.hn_ge_L38
    have h := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_natCast (6 * L ^ 2) 10, ← Real.rpow_mul (by positivity)] at h
    norm_num at h ⊢; exact h
  have hmul : (n : ℝ) ^ (9 / 10 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hn_pos (9 / 10 : ℝ)).le
  linarith only [this, hmul]

/-- Shared `μ` tail decay: `μ_{a-2-r} ≥ n^{(9/10) r} * μ_{a - 2}` as long as `s ≤ a - 2 - r`. -/
lemma OvFacts.mu_tail (F : OvFacts n k p q' L H q s₀ s z T a) :
    ∀ r : ℕ, r ≤ a - 2 → (s ≤ ((a - 2 - r : ℕ) : ℝ)) →
      ((n : ℝ) ^ (9 / 10 : ℝ)) ^ r * v3Mu n p (a - 2) ≤ v3Mu n p (a - 2 - r) := by
  intro r
  induction r with
  | zero => intro _ _; simp
  | succ r ih =>
    intro hr hs_le
    have hr' : r ≤ a - 2 := by omega
    have hs_le' : s ≤ ((a - 2 - r : ℕ) : ℝ) := by
      have : a - 2 - (r + 1) ≤ a - 2 - r := by omega
      exact hs_le.trans (by exact_mod_cast this)
    have hih := ih hr' hs_le'
    have hstep := F.mu_step (i := a - 2 - r) (by omega) hs_le'
    have hsub : a - 2 - (r + 1) = a - 2 - r - 1 := by omega
    rw [hsub, pow_succ']
    calc (n : ℝ) ^ (9 / 10 : ℝ) * ((n : ℝ) ^ (9 / 10 : ℝ)) ^ r * v3Mu n p (a - 2)
        = (n : ℝ) ^ (9 / 10 : ℝ) * (((n : ℝ) ^ (9 / 10 : ℝ)) ^ r * v3Mu n p (a - 2)) := by ring
      _ ≤ (n : ℝ) ^ (9 / 10 : ℝ) * v3Mu n p (a - 2 - r) := mul_le_mul_of_nonneg_left hih (by positivity)
      _ ≤ v3Mu n p (a - 2 - r - 1) := hstep

/-- `a² / n^{9/10} ≤ 1 / 2`. -/
lemma OvFacts.a2_div (F : OvFacts n k p q' L H q s₀ s z T a) :
    (a : ℝ) ^ 2 / (n : ℝ) ^ (9 / 10 : ℝ) ≤ 1 / 2 := by
  have hL_pos := F.hL_pos
  have hL6 := F.hL6
  have hn_pos := F.hn_pos
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
  have h1 := ov_sq_le F.ha_le4L2
  have h2 : 32 * L ^ 4 ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by
    have hpow : (32 * L ^ 4) ^ 10 ≤ (n : ℝ) ^ 9 := by
      have h32 : (32 : ℝ) ^ 10 ≤ L ^ 2 := by
        have ha : (32 : ℝ) ^ 10 ≤ L := by linarith only [F.hL36]
        exact ha.trans (ov_self_le_pow (by linarith only [hL6]) (by omega))
      have hrew : (32 * L ^ 4) ^ 10 = (32 : ℝ) ^ 10 * L ^ 40 := by ring
      rw [hrew]
      have h42 : L ^ 42 ≤ L ^ 342 := pow_le_pow_right₀ (by linarith only [hL6]) (by omega)
      have hn9 : (L ^ 38) ^ 9 ≤ (n : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) F.hn_ge_L38 9
      calc (32 : ℝ) ^ 10 * L ^ 40 ≤ L ^ 2 * L ^ 40 := mul_le_mul_of_nonneg_right h32 (by positivity)
        _ = L ^ 42 := by ring
        _ ≤ L ^ 342 := h42
        _ = (L ^ 38) ^ 9 := by ring
        _ ≤ (n : ℝ) ^ 9 := hn9
    have h := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_natCast (32 * L ^ 4) 10, ← Real.rpow_natCast (n : ℝ) 9,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hn_pos.le] at h
    norm_num at h ⊢; exact h
  linarith only [h1, h2]

/-- Shared convex bound for `3 ≤ h < 0.85 s`: for `C₁ ∈ [1, L]`,
`((4 L² C₁)² / n)^h * exp(q' h² / 2) ≤ exp(-(28 / 10) L)`. -/
lemma OvFacts.low_convex (F : OvFacts n k p q' L H q s₀ s z T a) {C₁ : ℝ} (hC1_lo : 1 ≤ C₁) (hC1_hi : C₁ ≤ L)
    {h : ℕ} (hh3 : 3 ≤ h) (hh_lt : (h : ℝ) < (85 / 100 : ℝ) * s) :
    ((4 * L ^ 2 * C₁) ^ 2 / (n : ℝ)) ^ h * Real.exp (q' * (h : ℝ) ^ 2 / 2) ≤ Real.exp (-(28 / 10 : ℝ) * L) := by
  have hL_pos := F.hL_pos
  have hL6 := F.hL6
  have hn_pos := F.hn_pos
  have hH_pos := F.hH_pos
  have hH_ge8 := F.hH_ge8
  have hs_pos := F.hs_pos
  have hs_hi := F.hs_hi
  have hs_ge_half := F.hs_ge_half
  have hq_pos := F.hq_pos
  have hq'_pos := F.hq'_pos
  have hq'_le := F.hq'_le
  have hlogL_tiny := F.hlogL_tiny
  have hHL8 : (10 : ℝ) ^ 8 * L ≤ H * L := mul_le_mul_of_nonneg_right hH_ge8 hL_pos.le
  have hq_le1 : q ≤ 1 := by rw [F.hq_eq, div_le_one hH_pos]; linarith only [hH_ge8]
  have hC1_pos : 0 < C₁ := by linarith only [hC1_lo]
  have hlogn : Real.log (n : ℝ) = L := by rw [← F.hLn, Real.log_exp]
  have hlog_eq : ((4 * L ^ 2 * C₁) ^ 2 / (n : ℝ)) ^ h * Real.exp (q' * (h : ℝ) ^ 2 / 2)
      = Real.exp ((h : ℝ) * (2 * Real.log (4 * L ^ 2 * C₁) - L + q' * (h : ℝ) / 2)) := by
    rw [← Real.exp_log (show 0 < ((4 * L ^ 2 * C₁) ^ 2 / (n : ℝ)) ^ h by positivity),
      ← Real.exp_add, Real.log_pow, Real.log_div (by positivity) hn_pos.ne', Real.log_pow, hlogn]
    congr 1; push_cast; ring
  rw [hlog_eq]
  apply Real.exp_le_exp.mpr
  have hlog_ub : 2 * Real.log (4 * L ^ 2 * C₁) ≤ 8 * Real.log L := by
    have h1 : 4 * L ^ 2 * C₁ ≤ L ^ 4 := by
      have h4 : 4 * C₁ ≤ L ^ 2 := by
        have := mul_le_mul (show 4 ≤ L by linarith only [hL6]) hC1_hi hC1_pos.le hL_pos.le
        linarith only [this, sq L]
      have hrew : 4 * L ^ 2 * C₁ = (4 * C₁) * L ^ 2 := by ring
      have hrew2 : L ^ 4 = L ^ 2 * L ^ 2 := by ring
      rw [hrew, hrew2]; exact mul_le_mul_of_nonneg_right h4 (sq_nonneg L)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2; push_cast at h2; linarith only [h2]
  have hrew : (h : ℝ) * (2 * Real.log (4 * L ^ 2 * C₁) - L + q' * (h : ℝ) / 2)
      = (h : ℝ) * ((2 * Real.log (4 * L ^ 2 * C₁) - L) + q' / 2 * (h : ℝ)) := by ring
  rw [hrew]
  have hA_sharp : 2 * Real.log (4 * L ^ 2 * C₁) - L ≤ -(99 / 100 : ℝ) * L := by
    linarith only [hlog_ub, hlogL_tiny, hL_pos]
  generalize 2 * Real.log (4 * L ^ 2 * C₁) - L = A at hA_sharp ⊢
  have hB_pos : 0 < q' / 2 := by positivity
  have hB3 : q' / 2 ≤ 1 := by linarith only [hq'_le, hq_le1]
  have hBs : q' / 2 * ((85 / 100 : ℝ) * s) ≤ (87 / 100 : ℝ) * L := by
    have h1 := mul_le_mul_of_nonneg_right hq'_le hs_pos.le
    have h2 := mul_le_mul_of_nonneg_left hs_hi hq_pos.le
    linarith only [h1, h2, F.hqs₀, F.hlog_hi, hq_le1, hL6, hq_pos]
  generalize q' / 2 = D at hB_pos hB3 hBs ⊢
  have hf3_sharp : (3 : ℝ) * (A + D * 3) ≤ -(28 / 10 : ℝ) * L := by
    linarith only [hA_sharp, hB3, hL6]
  have hh3R : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh3
  have hfhi : ((85 / 100 : ℝ) * s) * (A + D * ((85 / 100 : ℝ) * s)) ≤ -(28 / 10 : ℝ) * L := by
    have hsum : A + D * ((85 / 100 : ℝ) * s) ≤ -(5 / 100 : ℝ) * L := by linarith only [hA_sharp, hBs, hL_pos]
    have h85s : (100 : ℝ) ≤ (85 / 100 : ℝ) * s := by linarith only [hs_ge_half, hL6, hHL8]
    have h1 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (85 / 100 : ℝ) * s by positivity)
    have h2 := mul_le_mul_of_nonneg_right h85s hL_pos.le
    linarith only [h1, h2, hL_pos]
  generalize (h : ℝ) = x at *
  generalize (85 / 100 : ℝ) * s = u at *
  have hxu : x ≤ u := hh_lt.le
  have hdiff_pos : 0 < u - 3 := by linarith only [hh3R, hh_lt]
  have hconv : x * (A + D * x)
      ≤ ((u - x) / (u - 3)) * (3 * (A + D * 3)) + ((x - 3) / (u - 3)) * (u * (A + D * u)) := by
    have hid : ((u - x) / (u - 3)) * (3 * (A + D * 3)) + ((x - 3) / (u - 3)) * (u * (A + D * u)) - x * (A + D * x)
        = D * (u - x) * (x - 3) := by
      have := hdiff_pos.ne'
      field_simp; ring
    have hnn : 0 ≤ D * (u - x) * (x - 3) := mul_nonneg (mul_nonneg hB_pos.le (by linarith only [hxu])) (by linarith only [hh3R])
    linarith only [hid, hnn]
  have hcomb : ((u - x) / (u - 3)) * (3 * (A + D * 3)) + ((x - 3) / (u - 3)) * (u * (A + D * u))
      ≤ -(28 / 10 : ℝ) * L := by
    have h1 := mul_le_mul_of_nonneg_left hf3_sharp (show 0 ≤ (u - x) / (u - 3) by exact div_nonneg (by linarith only [hxu]) hdiff_pos.le)
    have h2 := mul_le_mul_of_nonneg_left hfhi (show 0 ≤ (x - 3) / (u - 3) by exact div_nonneg (by linarith only [hh3R]) hdiff_pos.le)
    have hsum1 : (u - x) / (u - 3) + (x - 3) / (u - 3) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hdiff_pos.ne']; ring
    calc _ ≤ _ := add_le_add h1 h2
      _ = ((u - x) / (u - 3) + (x - 3) / (u - 3)) * (-(28 / 10 : ℝ) * L) := by ring
      _ = -(28 / 10 : ℝ) * L := by rw [hsum1, one_mul]
  exact hconv.trans hcomb

/-- Geometric sum over the tail regime: `∑ (1/2)^(a-2-h) ≤ 2`. -/
lemma ov_geom {a : ℕ} {S : Finset ℕ} (hS : ∀ h ∈ S, h ≤ a - 2) :
    ∑ h ∈ S, (1 / 2 : ℝ) ^ (a - 2 - h) ≤ 2 := by
  have hinj : Set.InjOn (fun h => a - 2 - h) ↑S := by
    intro h₁ h1 h₂ h2 heq
    have hm1 := hS h₁ (Finset.mem_coe.mp h1)
    have hm2 := hS h₂ (Finset.mem_coe.mp h2)
    dsimp only at heq; omega
  rw [← Finset.sum_image (f := fun j => (1 / 2 : ℝ) ^ j) (g := fun h => a - 2 - h) hinj]
  have hsub : S.image (fun h => a - 2 - h) ⊆ Finset.range (a + 1) := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨h, _, rfl⟩; rw [Finset.mem_range]; omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    ((sum_range_pow_le_inv_one_sub (by norm_num) (by norm_num) (a + 1)).trans (by norm_num))

lemma OvFacts.card_le (F : OvFacts n k p q' L H q s₀ s z T a) {S : Finset ℕ} (hS : ∀ h ∈ S, h ≤ a - 2) :
    (S.card : ℝ) ≤ 4 * L ^ 2 := by
  have ha := F.ha_ge16
  have h1 : S.card ≤ a := by
    have : S ⊆ Finset.range a := fun h hh => Finset.mem_range.mpr (by have := hS h hh; omega)
    simpa using Finset.card_le_card this
  exact le_trans (by exact_mod_cast h1) F.ha_le4L2

lemma OvFacts.v_ge_half (F : OvFacts n k p q' L H q s₀ s z T a) {v : ℝ}
    (hv : (n : ℝ) * (1 - L ^ (-(3 : ℝ))) ≤ v) : (n : ℝ) / 2 ≤ v := by
  have := mul_le_mul_of_nonneg_left F.L3.2.2 F.hn_pos.le
  linarith only [this, hv]

/-- `c L^j ≤ L^18` for small constants, divided by `n`. -/
lemma OvFacts.pow18 (F : OvFacts n k p q' L H q s₀ s z T a) {c : ℝ} (hc : c ≤ L) {j : ℕ} (hj : j ≤ 17) :
    c * L ^ j / (n : ℝ) ≤ L ^ 18 / (n : ℝ) := by
  refine div_le_div_of_nonneg_right ?_ F.hn_pos.le
  have h1 : L ^ j ≤ L ^ 17 := pow_le_pow_right₀ (by linarith only [F.hL6]) hj
  calc c * L ^ j ≤ L * L ^ 17 := mul_le_mul hc h1 (pow_nonneg F.hL_pos.le _) F.hL_pos.le
    _ = L ^ 18 := by ring

/-- Part (1), term `h = 2`. -/
lemma OvFacts.part1_two (F : OvFacts n k p q' L H q s₀ s z T a) (M : OvHist k a s H T m) {u : ℕ} (hu_le_a : u ≤ a)
    {v : ℝ} (hv : (n : ℝ) * (1 - L ^ (-(3 : ℝ))) ≤ v) :
    (u.choose 2 : ℝ) * ((2 : ℕ).factorial : ℝ) * histPsi a m 2 * overlapCoeff z 2 / v ^ 2 ≤ L ^ 18 / (n : ℝ) := by
  have hn_pos := F.hn_pos
  have hL_pos := F.hL_pos
  have hk_le_n := F.hk_le_n
  have hz_nn := F.hz_nn
  have hq'_pos := F.hq'_pos
  have hv_ge_half := F.v_ge_half hv
  rw [overlapCoeff_two]
  have hPsi2 := M.tot 2
  have hch2 := ov_choose_two_le u
  have hz_le : z ≤ 1 := by
    have hq'1 : q' ≤ 1 / 2 := by
      have hq1 : q ≤ 1 / 100 := by
        rw [F.hq_eq]; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [F.hH_ge8])
      linarith only [F.hq'_le, hq1]
    have h1 := exp_le_one_add_add_sq hq'_pos.le (by linarith only [hq'1])
    have h2 := mul_le_mul hq'1 hq'1 hq'_pos.le (by norm_num)
    linarith only [h1, h2, F.h1z, hq'1, sq q']
  have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  have ha4 := ov_sq_le F.ha_le4L2
  have hu4 : (u : ℝ) ^ 2 ≤ 16 * L ^ 4 := ov_sq_le (le_trans (by exact_mod_cast hu_le_a) F.ha_le4L2)
  calc (u.choose 2 : ℝ) * ((2 : ℕ).factorial : ℝ) * histPsi a m 2 * z / v ^ 2
      ≤ ((u : ℝ) ^ 2 / 2) * 2 * (3 * (k : ℝ) * ((a : ℝ) ^ 2 / 2)) * 1 / ((n : ℝ) / 2) ^ 2 := by
        rw [hfac2] at hPsi2 ⊢
        exact div_le_div₀ (by positivity)
          (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hch2 (by norm_num)) hPsi2
            (histPsi_nonneg a M.nn 2) (by positivity)) hz_le hz_nn (by positivity))
          (by positivity) (pow_le_pow_left₀ (by positivity) hv_ge_half 2)
    _ ≤ ((16 * L ^ 4) / 2) * 2 * (3 * (n : ℝ) * ((16 * L ^ 4) / 2)) * 1 / ((n : ℝ) / 2) ^ 2 := by gcongr
    _ = 1536 * L ^ 8 / (n : ℝ) := by field_simp; norm_num
    _ ≤ L ^ 18 / (n : ℝ) := F.pow18 (by linarith only [F.hL6]) (by omega)

/-- Part (1), low regime `3 ≤ h < 0.85 s`. -/
lemma OvFacts.part1_low (F : OvFacts n k p q' L H q s₀ s z T a) (M : OvHist k a s H T m) {u : ℕ} (hu_le_a : u ≤ a)
    {v : ℝ} (hv : (n : ℝ) * (1 - L ^ (-(3 : ℝ))) ≤ v) {S2 : Finset ℕ}
    (hS2 : ∀ h ∈ S2, h ≤ a - 2 ∧ 3 ≤ h ∧ (h : ℝ) < (85 / 100 : ℝ) * s) :
    ∑ h ∈ S2, (u.choose h : ℝ) * (h.factorial : ℝ) * histPsi a m h * overlapCoeff z h / v ^ h
      ≤ L ^ 18 / (n : ℝ) := by
  have hn_pos := F.hn_pos
  have hL_pos := F.hL_pos
  have hL6 := F.hL6
  have hk_pos := F.hk_pos
  have hk_le_n := F.hk_le_n
  have hz_nn := F.hz_nn
  have hv_ge_half := F.v_ge_half hv
  have ha_le4L2 := F.ha_le4L2
  have hu_le4L2 : (u : ℝ) ≤ 4 * L ^ 2 := le_trans (by exact_mod_cast hu_le_a) ha_le4L2
  have hpt : ∀ h ∈ S2,
      (u.choose h : ℝ) * (h.factorial : ℝ) * histPsi a m h * overlapCoeff z h / v ^ h
        ≤ 3 * (n : ℝ) * Real.exp (-(28 / 10 : ℝ) * L) := by
    intro h hh
    have hS2m := hS2 h hh
    have hPsi := M.tot h
    have hch := choose_le_pow_div_factorial u h
    have hfac_ge1 : (1 : ℝ) ≤ (h.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos h
    have hconv := F.low_convex (C₁ := 2) (by norm_num) (by linarith only [hL6]) hS2m.2.1 hS2m.2.2
    have hexp_h := F.coeff_exp_sq h
    have hu_pow : (u : ℝ) ^ h * (a : ℝ) ^ h / ((n : ℝ) / 2) ^ h ≤ ((4 * L ^ 2 * 2) ^ 2 / (n : ℝ)) ^ h := by
      have h1 : (u : ℝ) ^ h * (a : ℝ) ^ h / ((n : ℝ) / 2) ^ h = (2 * (u : ℝ) * (a : ℝ) / (n : ℝ)) ^ h := by
        rw [← mul_pow, ← div_pow]; congr 1; field_simp
      rw [h1]
      refine pow_le_pow_left₀ (by positivity) ?_ h
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      have hm := mul_le_mul hu_le4L2 ha_le4L2 (Nat.cast_nonneg a) (by positivity)
      linarith only [hm, show (4 * L ^ 2 * 2) ^ 2 = 4 * (4 * L ^ 2 * (4 * L ^ 2)) by ring,
        show 0 ≤ 4 * L ^ 2 * (4 * L ^ 2) by positivity]
    calc (u.choose h : ℝ) * (h.factorial : ℝ) * histPsi a m h * overlapCoeff z h / v ^ h
        ≤ ((u : ℝ) ^ h / (h.factorial : ℝ)) * (h.factorial : ℝ)
            * (3 * (k : ℝ) * ((a : ℝ) ^ h / (h.factorial : ℝ))) * Real.exp (q' * (h : ℝ) ^ 2 / 2) / ((n : ℝ) / 2) ^ h := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ (by positivity) hv_ge_half h)
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hch (Nat.cast_nonneg _)) hPsi
            (histPsi_nonneg a M.nn h) (by positivity)) hexp_h (overlapCoeff_nonneg hz_nn h) (by positivity)
      _ = 3 * (k : ℝ) / (h.factorial : ℝ) * ((u : ℝ) ^ h * (a : ℝ) ^ h / ((n : ℝ) / 2) ^ h) * Real.exp (q' * (h : ℝ) ^ 2 / 2) := by
          have hne : (h.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos h).ne'
          field_simp
      _ ≤ 3 * (n : ℝ) / 1 * ((4 * L ^ 2 * 2) ^ 2 / (n : ℝ)) ^ h * Real.exp (q' * (h : ℝ) ^ 2 / 2) := by
          have h1 : 3 * (k : ℝ) / (h.factorial : ℝ) ≤ 3 * (n : ℝ) / 1 :=
            div_le_div₀ (by positivity) (by linarith only [hk_le_n]) zero_lt_one hfac_ge1
          gcongr
      _ = 3 * (n : ℝ) * (((4 * L ^ 2 * 2) ^ 2 / (n : ℝ)) ^ h * Real.exp (q' * (h : ℝ) ^ 2 / 2)) := by ring
      _ ≤ 3 * (n : ℝ) * Real.exp (-(28 / 10 : ℝ) * L) := mul_le_mul_of_nonneg_left hconv (by positivity)
  have hcard_le : (S2.card : ℝ) ≤ 4 * L ^ 2 := F.card_le fun h hh => (hS2 h hh).1
  calc ∑ h ∈ S2, (u.choose h : ℝ) * (h.factorial : ℝ) * histPsi a m h * overlapCoeff z h / v ^ h
      ≤ ∑ _h ∈ S2, 3 * (n : ℝ) * Real.exp (-(28 / 10 : ℝ) * L) := Finset.sum_le_sum hpt
    _ = (S2.card : ℝ) * (3 * (n : ℝ) * Real.exp (-(28 / 10 : ℝ) * L)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * L ^ 2) * (3 * (n : ℝ) * Real.exp (-(28 / 10 : ℝ) * L)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ ≤ L ^ 18 / (n : ℝ) := by
        have hexp_le : Real.exp (-(28 / 10 : ℝ) * L) ≤ 1 / (n : ℝ) ^ 2 := by
          rw [← F.exp_neg_two]; exact Real.exp_le_exp.mpr (by linarith only [hL_pos])
        calc (4 * L ^ 2) * (3 * (n : ℝ) * Real.exp (-(28 / 10 : ℝ) * L))
            ≤ (4 * L ^ 2) * (3 * (n : ℝ) * (1 / (n : ℝ) ^ 2)) := by gcongr
          _ = 12 * L ^ 2 / (n : ℝ) := by field_simp; norm_num
          _ ≤ L ^ 18 / (n : ℝ) := F.pow18 (by linarith only [hL6]) (by omega)

/-- `exp(-0.4 s) ≤ exp(-10 L)`. -/
lemma OvFacts.exp_s (F : OvFacts n k p q' L H q s₀ s z T a) : 10 * L ≤ (1 / 100 : ℝ) * s := by
  have hHL8 : (10 : ℝ) ^ 8 * L ≤ H * L := mul_le_mul_of_nonneg_right F.hH_ge8 F.hL_pos.le
  linarith only [hHL8, F.hs_ge_half, F.hL_pos]

/-- Part (1), middle regime `0.85 s ≤ h ≤ s + H`. -/
lemma OvFacts.part1_mid (F : OvFacts n k p q' L H q s₀ s z T a) (M : OvHist k a s H T m) {u : ℕ} (hu_le_a : u ≤ a)
    {v : ℝ} (hv : (n : ℝ) * (1 - L ^ (-(3 : ℝ))) ≤ v) {S3 : Finset ℕ}
    (hS3 : ∀ h ∈ S3, h ≤ a - 2 ∧ (85 / 100 : ℝ) * s ≤ (h : ℝ) ∧ (h : ℝ) ≤ s + H) :
    ∑ h ∈ S3, (u.choose h : ℝ) * (h.factorial : ℝ) * histPsi a m h * overlapCoeff z h / v ^ h
      ≤ L ^ 18 / (n : ℝ) := by
  have hn_pos := F.hn_pos
  have hL_pos := F.hL_pos
  have hL6 := F.hL6
  have hk_pos := F.hk_pos
  have hk_le_n := F.hk_le_n
  have hpt : ∀ h ∈ S3,
      (u.choose h : ℝ) * (h.factorial : ℝ) * histPsi a m h * overlapCoeff z h / v ^ h
        ≤ 6 * (n : ℝ) * Real.exp (-(4 / 10 : ℝ) * s) := by
    intro h hh
    have hS3m := hS3 h hh
    have hha : h ≤ a := by omega
    have hah := F.coeff_div_mu hha hv
    have hPsi_div : (u.choose h : ℝ) * histPsi a m h / v3Mu n p h
        ≤ 3 * (k : ℝ) * Real.exp (-(4 / 10 : ℝ) * s) := by
      unfold histPsi
      rw [Finset.mul_sum, Finset.sum_div]
      have hterm_i : ∀ i ∈ Finset.range (a - 1),
          (u.choose h : ℝ) * (m i * (i.choose h : ℝ)) / v3Mu n p h
            ≤ m i * Real.exp (-(4 / 10 : ℝ) * s) := by
        intro i hi
        have hia : i ≤ a := by have := Finset.mem_range.mp hi; omega
        have hmid := F.mid_mu hha hS3m.2.1 hS3m.2.2 hu_le_a hia
        have hrew : (u.choose h : ℝ) * (m i * (i.choose h : ℝ)) / v3Mu n p h
            = m i * ((u.choose h : ℝ) * (i.choose h : ℝ) / v3Mu n p h) := by ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left hmid (M.nn i)
      have hsum_m := M.sum
      calc ∑ i ∈ Finset.range (a - 1), (u.choose h : ℝ) * (m i * (i.choose h : ℝ)) / v3Mu n p h
          ≤ ∑ i ∈ Finset.range (a - 1), m i * Real.exp (-(4 / 10 : ℝ) * s) := Finset.sum_le_sum hterm_i
        _ = (∑ i ∈ Finset.range (a - 1), m i) * Real.exp (-(4 / 10 : ℝ) * s) := (Finset.sum_mul _ _ _).symm
        _ ≤ (3 * (k : ℝ)) * Real.exp (-(4 / 10 : ℝ) * s) := mul_le_mul_of_nonneg_right hsum_m (Real.exp_pos _).le
    have hrew : (u.choose h : ℝ) * (h.factorial : ℝ) * histPsi a m h * overlapCoeff z h / v ^ h
        = ((u.choose h : ℝ) * histPsi a m h) * ((h.factorial : ℝ) * overlapCoeff z h / v ^ h) := by ring
    rw [hrew]
    calc ((u.choose h : ℝ) * histPsi a m h) * ((h.factorial : ℝ) * overlapCoeff z h / v ^ h)
        ≤ ((u.choose h : ℝ) * histPsi a m h) * (2 / v3Mu n p h) :=
          mul_le_mul_of_nonneg_left hah (mul_nonneg (Nat.cast_nonneg _) (histPsi_nonneg a M.nn h))
      _ = 2 * ((u.choose h : ℝ) * histPsi a m h / v3Mu n p h) := by ring
      _ ≤ 2 * (3 * (k : ℝ) * Real.exp (-(4 / 10 : ℝ) * s)) := mul_le_mul_of_nonneg_left hPsi_div (by norm_num)
      _ = 6 * (k : ℝ) * Real.exp (-(4 / 10 : ℝ) * s) := by ring
      _ ≤ 6 * (n : ℝ) * Real.exp (-(4 / 10 : ℝ) * s) :=
          mul_le_mul_of_nonneg_right (by linarith only [hk_le_n]) (Real.exp_pos _).le
  have hcard_le : (S3.card : ℝ) ≤ 4 * L ^ 2 := F.card_le fun h hh => (hS3 h hh).1
  calc ∑ h ∈ S3, (u.choose h : ℝ) * (h.factorial : ℝ) * histPsi a m h * overlapCoeff z h / v ^ h
      ≤ ∑ _h ∈ S3, 6 * (n : ℝ) * Real.exp (-(4 / 10 : ℝ) * s) := Finset.sum_le_sum hpt
    _ = (S3.card : ℝ) * (6 * (n : ℝ) * Real.exp (-(4 / 10 : ℝ) * s)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * L ^ 2) * (6 * (n : ℝ) * Real.exp (-(4 / 10 : ℝ) * s)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ ≤ L ^ 18 / (n : ℝ) := by
        have hexp_le : Real.exp (-(4 / 10 : ℝ) * s) ≤ 1 / (n : ℝ) ^ 2 := by
          rw [← F.exp_neg_two]; exact Real.exp_le_exp.mpr (by linarith only [F.exp_s, hL_pos])
        calc (4 * L ^ 2) * (6 * (n : ℝ) * Real.exp (-(4 / 10 : ℝ) * s))
            ≤ (4 * L ^ 2) * (6 * (n : ℝ) * (1 / (n : ℝ) ^ 2)) := by gcongr
          _ = 24 * L ^ 2 / (n : ℝ) := by field_simp; norm_num
          _ ≤ L ^ 18 / (n : ℝ) := F.pow18 (by linarith only [hL6]) (by omega)

lemma ov_exp12_le : Real.exp 12 ≤ 200000 := by
  have he : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
  have h12 : Real.exp 12 = (Real.exp 1) ^ 12 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h12]
  calc (Real.exp 1) ^ 12 ≤ (2.72 : ℝ) ^ 12 := pow_le_pow_left₀ (Real.exp_pos 1).le he 12
    _ ≤ 200000 := by norm_num

/-- `μ_h ≥ n^{(9/10)(a-2-h)} μ_{a-2}` in the tail regime. -/
lemma OvFacts.mu_tail2 (F : OvFacts n k p q' L H q s₀ s z T a) {h : ℕ} (hh_le : h ≤ a - 2) (hlo : s + H < (h : ℝ)) :
    ((n : ℝ) ^ (9 / 10 : ℝ)) ^ (a - 2 - h) * v3Mu n p (a - 2) ≤ v3Mu n p h := by
  have hsub : a - 2 - (a - 2 - h) = h := by omega
  have h1 := F.mu_tail (a - 2 - h) (by omega) (by rw [hsub]; linarith only [hlo, F.hH_pos])
  rwa [hsub] at h1

/-- Part (1), tail regime `s + H < h ≤ a - 2`. -/
lemma OvFacts.part1_tail (F : OvFacts n k p q' L H q s₀ s z T a) (M : OvHist k a s H T m) {u : ℕ} (hu_le_a : u ≤ a)
    {v : ℝ} (hv : (n : ℝ) * (1 - L ^ (-(3 : ℝ))) ≤ v) {S4 : Finset ℕ}
    (hS4 : ∀ h ∈ S4, h ≤ a - 2 ∧ s + H < (h : ℝ)) :
    ∑ h ∈ S4, (u.choose h : ℝ) * (h.factorial : ℝ) * histPsi a m h * overlapCoeff z h / v ^ h
      ≤ L ^ 18 / (n : ℝ) := by
  have hn_pos := F.hn_pos
  have hL_pos := F.hL_pos
  have hL6 := F.hL6
  have hz_nn := F.hz_nn
  have hT_nn := F.hT_nn
  have ha_ge16 := F.ha_ge16
  have ha2_div := F.a2_div
  have hv_pos : 0 < v := by linarith only [F.v_ge_half hv, hn_pos]
  have hmu_a2_pos : 0 < v3Mu n p (a - 2) := F.mu_pos (by omega)
  have hpt : ∀ h ∈ S4,
      (u.choose h : ℝ) * (h.factorial : ℝ) * histPsi a m h * overlapCoeff z h / v ^ h
        ≤ (16 * Real.exp 12 * T * (a : ℝ) ^ 2 / v3Mu n p (a - 2)) * (1 / 2 : ℝ) ^ (a - 2 - h) := by
    intro h hh
    have hS4m := hS4 h hh
    have hh_le : h ≤ a - 2 := hS4m.1
    have hah := F.coeff_div_mu (h := h) (by omega) hv
    have hPsi := M.tail h hS4m.2 hh_le
    have hmu_ge := F.mu_tail2 hh_le hS4m.2
    have hPsi_nn := histPsi_nonneg a M.nn h
    have hah_nn := overlapCoeff_nonneg hz_nn h
    have hch_u : (u.choose h : ℝ) ≤ (a : ℝ) ^ (a - 2 - h + 2) := by
      by_cases hhu : h ≤ u
      · have h1 := (choose_le_pow_sub hhu).trans (pow_le_pow_left₀ (Nat.cast_nonneg u) (show (u : ℝ) ≤ (a : ℝ) by exact_mod_cast hu_le_a) _)
        exact h1.trans (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ a)) (by omega))
      · rw [Nat.choose_eq_zero_of_lt (by omega : u < h), Nat.cast_zero]; positivity
    generalize a - 2 - h = j at hPsi hmu_ge hch_u ⊢
    have hrew : (u.choose h : ℝ) * (h.factorial : ℝ) * histPsi a m h * overlapCoeff z h / v ^ h
        = ((u.choose h : ℝ) * histPsi a m h) * ((h.factorial : ℝ) * overlapCoeff z h / v ^ h) := by ring
    rw [hrew]
    calc ((u.choose h : ℝ) * histPsi a m h) * ((h.factorial : ℝ) * overlapCoeff z h / v ^ h)
        ≤ ((a : ℝ) ^ (j + 2) * (8 * Real.exp 12 * T * (a : ℝ) ^ j)) * (2 / v3Mu n p h) :=
          mul_le_mul (mul_le_mul hch_u hPsi hPsi_nn (by positivity))
            hah (by positivity) (by positivity)
      _ ≤ ((a : ℝ) ^ (j + 2) * (8 * Real.exp 12 * T * (a : ℝ) ^ j))
            * (2 / (((n : ℝ) ^ (9 / 10 : ℝ)) ^ j * v3Mu n p (a - 2))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hmu_ge) (by positivity)
      _ = (16 * Real.exp 12 * T * (a : ℝ) ^ 2 / v3Mu n p (a - 2)) * ((a : ℝ) ^ 2 / (n : ℝ) ^ (9 / 10 : ℝ)) ^ j := by
          rw [div_pow, pow_add, ← pow_mul, mul_comm 2 j, pow_mul]; field_simp; ring
      _ ≤ (16 * Real.exp 12 * T * (a : ℝ) ^ 2 / v3Mu n p (a - 2)) * (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha2_div j) (by positivity)
  have hsum_geom : ∑ h ∈ S4, (1 / 2 : ℝ) ^ (a - 2 - h) ≤ 2 := ov_geom fun h hh => (hS4 h hh).1
  calc ∑ h ∈ S4, (u.choose h : ℝ) * (h.factorial : ℝ) * histPsi a m h * overlapCoeff z h / v ^ h
      ≤ ∑ h ∈ S4, (16 * Real.exp 12 * T * (a : ℝ) ^ 2 / v3Mu n p (a - 2)) * (1 / 2 : ℝ) ^ (a - 2 - h) :=
        Finset.sum_le_sum hpt
    _ = (16 * Real.exp 12 * T * (a : ℝ) ^ 2 / v3Mu n p (a - 2)) * ∑ h ∈ S4, (1 / 2 : ℝ) ^ (a - 2 - h) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (16 * Real.exp 12 * T * (a : ℝ) ^ 2 / v3Mu n p (a - 2)) * 2 :=
        mul_le_mul_of_nonneg_left hsum_geom (by positivity)
    _ ≤ L ^ 18 / (n : ℝ) := by
        have ha2 := ov_sq_le F.ha_le4L2
        have hnum : 32 * Real.exp 12 * T * (a : ℝ) ^ 2 ≤ 102400000 * (n : ℝ) * L ^ 4 := by
          have h1 := mul_le_mul (mul_le_mul ov_exp12_le F.hT_le hT_nn (by norm_num)) ha2 (by positivity) (by positivity)
          linarith only [h1]
        calc (16 * Real.exp 12 * T * (a : ℝ) ^ 2 / v3Mu n p (a - 2)) * 2
            = (32 * Real.exp 12 * T * (a : ℝ) ^ 2) / v3Mu n p (a - 2) := by ring
          _ ≤ (102400000 * (n : ℝ) * L ^ 4) / ((n : ℝ) ^ 2 / L ^ 6) :=
              div_le_div₀ (by positivity) hnum (by positivity) F.hmu_a2
          _ = 102400000 * L ^ 10 / (n : ℝ) := by field_simp
          _ ≤ L ^ 18 / (n : ℝ) := F.pow18 (by linarith only [F.hL36]) (by omega)

/-- Part (1) of Lemma 12.3. -/
lemma OvFacts.part1 (F : OvFacts n k p q' L H q s₀ s z T a) (M : OvHist k a s H T m) {u : ℕ} (hu_le_a : u ≤ a)
    {v : ℝ} (hv : (n : ℝ) * (1 - L ^ (-(3 : ℝ))) ≤ v) :
    ∑ h ∈ Finset.Icc 2 (a - 2),
        (u.choose h : ℝ) * (h.factorial : ℝ) * histPsi a m h * overlapCoeff z h / v ^ h
      ≤ L ^ 20 / (n : ℝ) := by
  have hL_pos := F.hL_pos
  have hL6 := F.hL6
  have ha_ge16 := F.ha_ge16
  have h1 := F.part1_two M hu_le_a hv
  have h2 := F.part1_low M hu_le_a hv
    (S2 := (Finset.Icc 3 (a - 2)).filter fun h : ℕ => (h : ℝ) < (85 / 100 : ℝ) * s)
    (fun h hh => by
      have h1 := Finset.mem_filter.mp hh
      exact ⟨(Finset.mem_Icc.mp h1.1).2, (Finset.mem_Icc.mp h1.1).1, h1.2⟩)
  have h3 := F.part1_mid M hu_le_a hv
    (S3 := ((Finset.Icc 3 (a - 2)).filter fun h : ℕ => ¬ (h : ℝ) < (85 / 100 : ℝ) * s).filter
      fun h : ℕ => (h : ℝ) ≤ s + H)
    (fun h hh => by
      have h1 := Finset.mem_filter.mp hh
      have h2 := Finset.mem_filter.mp h1.1
      exact ⟨(Finset.mem_Icc.mp h2.1).2, not_lt.mp h2.2, h1.2⟩)
  have h4 := F.part1_tail M hu_le_a hv
    (S4 := ((Finset.Icc 3 (a - 2)).filter fun h : ℕ => ¬ (h : ℝ) < (85 / 100 : ℝ) * s).filter
      fun h : ℕ => ¬ (h : ℝ) ≤ s + H)
    (fun h hh => by
      have h1 := Finset.mem_filter.mp hh
      have h2 := Finset.mem_filter.mp h1.1
      exact ⟨(Finset.mem_Icc.mp h2.1).2, not_le.mp h1.2⟩)
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 2 ≤ a - 2),
    show Finset.Ioc 2 (a - 2) = Finset.Icc 3 (a - 2) from rfl,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 3 (a - 2)) (fun h : ℕ => (h : ℝ) < (85 / 100 : ℝ) * s),
    ← Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 3 (a - 2)).filter fun h : ℕ => ¬ (h : ℝ) < (85 / 100 : ℝ) * s) (fun h : ℕ => (h : ℝ) ≤ s + H)]
  have h5 : 4 * L ^ 18 ≤ L ^ 20 := by
    have : 4 ≤ L ^ 2 := le_trans (by linarith only [hL6]) (ov_self_le_pow (j := 2) (by linarith only [hL6]) (by omega))
    have := mul_le_mul_of_nonneg_right this (pow_nonneg hL_pos.le 18)
    linarith only [this, show L ^ 2 * L ^ 18 = L ^ 20 by ring]
  have hdiv := div_le_div_of_nonneg_right h5 F.hn_pos.le
  rw [mul_div_assoc] at hdiv
  linarith only [h1, h2, h3, h4, hdiv]

/-- Part (2), middle regime. -/
lemma OvFacts.part2_mid (F : OvFacts n k p q' L H q s₀ s z T a) (M : OvHist k a s H T m) (M' : OvHist k a s H T m')
    {A1 : Finset ℕ} (hS : ∀ h ∈ A1, h ≤ a - 2 ∧ (85 / 100 : ℝ) * s ≤ (h : ℝ) ∧ (h : ℝ) ≤ s + H) :
    ∑ h ∈ A1, histPsi a m h * histPsi a m' h / v3Mu n p h ≤ Real.exp (-s / 4) := by
  have hn_pos := F.hn_pos
  have hL_pos := F.hL_pos
  have hL6 := F.hL6
  have hk_pos := F.hk_pos
  have hk_le_n := F.hk_le_n
  have hsum_m := M.sum
  have hsum_m' := M'.sum
  have hpt : ∀ h ∈ A1, histPsi a m h * histPsi a m' h / v3Mu n p h
      ≤ 9 * (n : ℝ) ^ 2 * Real.exp (-(4 / 10 : ℝ) * s) := by
    intro h hh
    have h1 := hS h hh
    have hha : h ≤ a := by omega
    unfold histPsi
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_div]
    have hinner : ∀ i ∈ Finset.range (a - 1),
        (∑ j ∈ Finset.range (a - 1), m i * (i.choose h : ℝ) * (m' j * (j.choose h : ℝ))) / v3Mu n p h
          ≤ m i * (∑ j ∈ Finset.range (a - 1), m' j) * Real.exp (-(4 / 10 : ℝ) * s) := by
      intro i hi
      rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hia : i ≤ a := by have := Finset.mem_range.mp hi; omega
      have hja : j ≤ a := by have := Finset.mem_range.mp hj; omega
      have hmid := F.mid_mu hha h1.2.1 h1.2.2 hia hja
      have hrew : m i * (i.choose h : ℝ) * (m' j * (j.choose h : ℝ)) / v3Mu n p h
          = (m i * m' j) * ((i.choose h : ℝ) * (j.choose h : ℝ) / v3Mu n p h) := by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_left hmid (mul_nonneg (M.nn i) (M'.nn j))
    calc ∑ i ∈ Finset.range (a - 1),
            (∑ j ∈ Finset.range (a - 1), m i * (i.choose h : ℝ) * (m' j * (j.choose h : ℝ))) / v3Mu n p h
        ≤ ∑ i ∈ Finset.range (a - 1), m i * (∑ j ∈ Finset.range (a - 1), m' j) * Real.exp (-(4 / 10 : ℝ) * s) :=
          Finset.sum_le_sum hinner
      _ = (∑ i ∈ Finset.range (a - 1), m i) * (∑ j ∈ Finset.range (a - 1), m' j) * Real.exp (-(4 / 10 : ℝ) * s) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ (3 * (k : ℝ)) * (3 * (k : ℝ)) * Real.exp (-(4 / 10 : ℝ) * s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hsum_m hsum_m' (Finset.sum_nonneg fun j _ => M'.nn j) (by positivity)) (Real.exp_pos _).le
      _ ≤ 9 * (n : ℝ) ^ 2 * Real.exp (-(4 / 10 : ℝ) * s) := by
          have hsq : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hk_pos.le hk_le_n 2
          have hrew : (3 * (k : ℝ)) * (3 * (k : ℝ)) = 9 * (k : ℝ) ^ 2 := by ring
          rw [hrew]; exact mul_le_mul_of_nonneg_right (by linarith only [hsq]) (Real.exp_pos _).le
  have hcard_le : (A1.card : ℝ) ≤ 4 * L ^ 2 := F.card_le fun h hh => (hS h hh).1
  calc ∑ h ∈ A1, histPsi a m h * histPsi a m' h / v3Mu n p h
      ≤ ∑ _h ∈ A1, 9 * (n : ℝ) ^ 2 * Real.exp (-(4 / 10 : ℝ) * s) := Finset.sum_le_sum hpt
    _ = (A1.card : ℝ) * (9 * (n : ℝ) ^ 2 * Real.exp (-(4 / 10 : ℝ) * s)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * L ^ 2) * (9 * (n : ℝ) ^ 2 * Real.exp (-(4 / 10 : ℝ) * s)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ ≤ Real.exp (-s / 4) := by
        have h36 : 36 * L ^ 2 * (n : ℝ) ^ 2 ≤ Real.exp (3 * L) := by
          have h1 : 36 * L ^ 2 ≤ (n : ℝ) := by
            have ha : 36 * L ^ 2 ≤ L ^ 38 := by
              have h2 : L ^ 2 ≤ L ^ 37 := pow_le_pow_right₀ (by linarith only [hL6]) (by omega)
              have h38 : L ^ 38 = L * L ^ 37 := by ring
              have := mul_le_mul (show 36 ≤ L by linarith only [hL6]) h2 (by positivity) hL_pos.le
              linarith only [this, h38]
            linarith only [ha, F.hn_ge_L38]
          have h2 : Real.exp (3 * L) = (n : ℝ) ^ 3 := by
            rw [show (3 : ℝ) * L = ((3 : ℕ) : ℝ) * L by norm_num, Real.exp_natCast_mul, F.hLn]
          rw [h2, show (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        calc (4 * L ^ 2) * (9 * (n : ℝ) ^ 2 * Real.exp (-(4 / 10 : ℝ) * s))
            = (36 * L ^ 2 * (n : ℝ) ^ 2) * Real.exp (-(4 / 10 : ℝ) * s) := by ring
          _ ≤ Real.exp (3 * L) * Real.exp (-(4 / 10 : ℝ) * s) := mul_le_mul_of_nonneg_right h36 (Real.exp_pos _).le
          _ = Real.exp (3 * L - (4 / 10 : ℝ) * s) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-s / 4) := Real.exp_le_exp.mpr (by linarith only [F.exp_s, hL_pos, F.hs_pos])

/-- Part (2), tail regime. -/
lemma OvFacts.part2_tail (F : OvFacts n k p q' L H q s₀ s z T a) (M : OvHist k a s H T m) (M' : OvHist k a s H T m')
    {A2 : Finset ℕ} (hS : ∀ h ∈ A2, h ≤ a - 2 ∧ s + H < (h : ℝ)) :
    ∑ h ∈ A2, histPsi a m h * histPsi a m' h / v3Mu n p h ≤ (10 : ℝ) ^ 13 * T ^ 2 / v3Mu n p (a - 2) := by
  have hn_pos := F.hn_pos
  have hT_nn := F.hT_nn
  have ha2_div := F.a2_div
  have hmu_a2_pos : 0 < v3Mu n p (a - 2) := F.mu_pos (by omega)
  have hpt : ∀ h ∈ A2,
      histPsi a m h * histPsi a m' h / v3Mu n p h
        ≤ (64 * Real.exp 24 * T ^ 2 / v3Mu n p (a - 2)) * (1 / 2 : ℝ) ^ (a - 2 - h) := by
    intro h hh
    have h1 := hS h hh
    have hPsi := M.tail h h1.2 h1.1
    have hPsi' := M'.tail h h1.2 h1.1
    have hmu_ge := F.mu_tail2 h1.1 h1.2
    have hPsi_nn' := histPsi_nonneg a M'.nn h
    generalize a - 2 - h = j at hPsi hPsi' hmu_ge ⊢
    have he24 : Real.exp 12 * Real.exp 12 = Real.exp 24 := by rw [← Real.exp_add]; congr 1; norm_num
    calc histPsi a m h * histPsi a m' h / v3Mu n p h
        ≤ (8 * Real.exp 12 * T * (a : ℝ) ^ j) * (8 * Real.exp 12 * T * (a : ℝ) ^ j)
            / (((n : ℝ) ^ (9 / 10 : ℝ)) ^ j * v3Mu n p (a - 2)) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hPsi hPsi' hPsi_nn' (by positivity))
            (by positivity) hmu_ge
      _ = (64 * Real.exp 24 * T ^ 2 / v3Mu n p (a - 2)) * ((a : ℝ) ^ 2 / (n : ℝ) ^ (9 / 10 : ℝ)) ^ j := by
          rw [div_pow, ← pow_mul, mul_comm 2 j, pow_mul, ← he24]; field_simp; ring
      _ ≤ (64 * Real.exp 24 * T ^ 2 / v3Mu n p (a - 2)) * (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha2_div j) (by positivity)
  have hsum_geom : ∑ h ∈ A2, (1 / 2 : ℝ) ^ (a - 2 - h) ≤ 2 := ov_geom fun h hh => (hS h hh).1
  have he24_le : 128 * Real.exp 24 ≤ (10 : ℝ) ^ 13 := by
    have he : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
    have h24 : Real.exp 24 = (Real.exp 1) ^ 24 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h24]
    have hpow : (Real.exp 1) ^ 24 ≤ (2.72 : ℝ) ^ 24 := pow_le_pow_left₀ (Real.exp_pos 1).le he 24
    have hnum : (128 : ℝ) * (2.72 : ℝ) ^ 24 ≤ (10 : ℝ) ^ 13 := by norm_num
    linarith only [hpow, hnum]
  calc ∑ h ∈ A2, histPsi a m h * histPsi a m' h / v3Mu n p h
      ≤ ∑ h ∈ A2, (64 * Real.exp 24 * T ^ 2 / v3Mu n p (a - 2)) * (1 / 2 : ℝ) ^ (a - 2 - h) :=
        Finset.sum_le_sum hpt
    _ = (64 * Real.exp 24 * T ^ 2 / v3Mu n p (a - 2)) * ∑ h ∈ A2, (1 / 2 : ℝ) ^ (a - 2 - h) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (64 * Real.exp 24 * T ^ 2 / v3Mu n p (a - 2)) * 2 :=
        mul_le_mul_of_nonneg_left hsum_geom (by positivity)
    _ = (128 * Real.exp 24) * (T ^ 2 / v3Mu n p (a - 2)) := by ring
    _ ≤ (10 : ℝ) ^ 13 * (T ^ 2 / v3Mu n p (a - 2)) := mul_le_mul_of_nonneg_right he24_le (by positivity)
    _ = (10 : ℝ) ^ 13 * T ^ 2 / v3Mu n p (a - 2) := by ring

/-- Part (3) of Lemma 12.3. -/
lemma OvFacts.part3 (F : OvFacts n k p q' L H q s₀ s z T a) (M : OvHist k a s H T m) (M' : OvHist k a s H T m')
    {C₁ v : ℝ} (hC1_lo : 1 ≤ C₁) (hC1_hi : C₁ ≤ L) (hv : (n : ℝ) / C₁ ≤ v) {S : Finset ℕ}
    (hS : ∀ h ∈ S, h ≤ a - 2 ∧ 3 ≤ h ∧ (h : ℝ) < (85 / 100 : ℝ) * s) :
    ∑ h ∈ S, (h.factorial : ℝ) * histPsi a m h * histPsi a m' h * overlapCoeff z h * C₁ ^ h / v ^ h
      ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn_pos := F.hn_pos
  have hL_pos := F.hL_pos
  have hL6 := F.hL6
  have hk_pos := F.hk_pos
  have hk_le_n := F.hk_le_n
  have hz_nn := F.hz_nn
  have ha_le4L2 := F.ha_le4L2
  have hC1_pos : 0 < C₁ := by linarith only [hC1_lo]
  have hv_pos : 0 < v := lt_of_lt_of_le (div_pos hn_pos hC1_pos) hv
  have hpt : ∀ h ∈ S,
      (h.factorial : ℝ) * histPsi a m h * histPsi a m' h * overlapCoeff z h * C₁ ^ h / v ^ h
        ≤ 9 * (n : ℝ) ^ 2 * Real.exp (-(28 / 10 : ℝ) * L) := by
    intro h hh
    have hSm := hS h hh
    have hPsi := M.tot h
    have hPsi' := M'.tot h
    have hfac_ge1 : (1 : ℝ) ≤ (h.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos h
    have hexp_h := F.coeff_exp_sq h
    have hconv := F.low_convex hC1_lo hC1_hi hSm.2.1 hSm.2.2
    have hbase_pow : ((a : ℝ) ^ h * (a : ℝ) ^ h * C₁ ^ h) / ((n : ℝ) / C₁) ^ h
        ≤ ((4 * L ^ 2 * C₁) ^ 2 / (n : ℝ)) ^ h := by
      have h1 : ((a : ℝ) ^ h * (a : ℝ) ^ h * C₁ ^ h) / ((n : ℝ) / C₁) ^ h
          = (((a : ℝ) * C₁) ^ 2 / (n : ℝ)) ^ h := by
        rw [← mul_pow, ← mul_pow, ← div_pow]; congr 1; field_simp
      rw [h1]
      refine pow_le_pow_left₀ (by positivity) ?_ h
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ha_le4L2 hC1_pos.le) 2
    calc (h.factorial : ℝ) * histPsi a m h * histPsi a m' h * overlapCoeff z h * C₁ ^ h / v ^ h
        ≤ (h.factorial : ℝ) * (3 * (k : ℝ) * ((a : ℝ) ^ h / (h.factorial : ℝ)))
            * (3 * (k : ℝ) * ((a : ℝ) ^ h / (h.factorial : ℝ))) * Real.exp (q' * (h : ℝ) ^ 2 / 2)
            * C₁ ^ h / ((n : ℝ) / C₁) ^ h := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ (by positivity) hv h)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hPsi (Nat.cast_nonneg _)) hPsi'
              (histPsi_nonneg a M'.nn h) (by positivity)) hexp_h (overlapCoeff_nonneg hz_nn h) (by positivity))
            (pow_nonneg hC1_pos.le h)
      _ = (9 * (k : ℝ) ^ 2 / (h.factorial : ℝ))
            * (((a : ℝ) ^ h * (a : ℝ) ^ h * C₁ ^ h) / ((n : ℝ) / C₁) ^ h)
            * Real.exp (q' * (h : ℝ) ^ 2 / 2) := by
          have hne : (h.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos h).ne'
          field_simp; ring
      _ ≤ (9 * (n : ℝ) ^ 2 / 1) * ((4 * L ^ 2 * C₁) ^ 2 / (n : ℝ)) ^ h * Real.exp (q' * (h : ℝ) ^ 2 / 2) := by
          have h1 : 9 * (k : ℝ) ^ 2 / (h.factorial : ℝ) ≤ 9 * (n : ℝ) ^ 2 / 1 :=
            div_le_div₀ (by positivity) (by linarith only [pow_le_pow_left₀ hk_pos.le hk_le_n 2]) zero_lt_one hfac_ge1
          gcongr
      _ = 9 * (n : ℝ) ^ 2 * (((4 * L ^ 2 * C₁) ^ 2 / (n : ℝ)) ^ h * Real.exp (q' * (h : ℝ) ^ 2 / 2)) := by ring
      _ ≤ 9 * (n : ℝ) ^ 2 * Real.exp (-(28 / 10 : ℝ) * L) := mul_le_mul_of_nonneg_left hconv (by positivity)
  have hcard_le : (S.card : ℝ) ≤ 4 * L ^ 2 := F.card_le fun h hh => (hS h hh).1
  calc ∑ h ∈ S, (h.factorial : ℝ) * histPsi a m h * histPsi a m' h * overlapCoeff z h * C₁ ^ h / v ^ h
      ≤ ∑ _h ∈ S, 9 * (n : ℝ) ^ 2 * Real.exp (-(28 / 10 : ℝ) * L) := Finset.sum_le_sum hpt
    _ = (S.card : ℝ) * (9 * (n : ℝ) ^ 2 * Real.exp (-(28 / 10 : ℝ) * L)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * L ^ 2) * (9 * (n : ℝ) ^ 2 * Real.exp (-(28 / 10 : ℝ) * L)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        -- `36 L^2 ≤ n^{3/10}` (since `n ≥ L^{38}`!) and `n^{2.3} * n^{-2.8} = n^{-1/2}`!
        have h36 : 36 * L ^ 2 ≤ (n : ℝ) ^ (3 / 10 : ℝ) := by
          have hpow : (36 * L ^ 2) ^ 10 ≤ (n : ℝ) ^ 3 := by
            have h36p : (36 : ℝ) ^ 10 ≤ L ^ 2 := by
              have ha : (36 : ℝ) ^ 10 ≤ L := by linarith only [F.hL36]
              exact ha.trans (ov_self_le_pow (by linarith only [hL6]) (by omega))
            have hrew : (36 * L ^ 2) ^ 10 = (36 : ℝ) ^ 10 * L ^ 20 := by ring
            rw [hrew]
            have h22 : L ^ 22 ≤ L ^ 114 := pow_le_pow_right₀ (by linarith only [hL6]) (by omega)
            have hn3 : (L ^ 38) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) F.hn_ge_L38 3
            calc (36 : ℝ) ^ 10 * L ^ 20 ≤ L ^ 2 * L ^ 20 := mul_le_mul_of_nonneg_right h36p (by positivity)
              _ = L ^ 22 := by ring
              _ ≤ L ^ 114 := h22
              _ = (L ^ 38) ^ 3 := by ring
              _ ≤ (n : ℝ) ^ 3 := hn3
          have h := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 10)
          rw [← Real.rpow_natCast (36 * L ^ 2) 10, ← Real.rpow_natCast (n : ℝ) 3,
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul hn_pos.le] at h
          norm_num at h ⊢; exact h
        have hexp_rpow : Real.exp (-(28 / 10 : ℝ) * L) = (n : ℝ) ^ (-(28 / 10 : ℝ)) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm, show Real.log (n : ℝ) = L by rw [← F.hLn, Real.log_exp]]
        rw [hexp_rpow]
        calc (4 * L ^ 2) * (9 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-(28 / 10 : ℝ)))
            = (36 * L ^ 2) * (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(28 / 10 : ℝ)) := by
              rw [Real.rpow_two]; ring
          _ ≤ (n : ℝ) ^ (3 / 10 : ℝ) * (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(28 / 10 : ℝ)) := by gcongr
          _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num

end OvSums

/-- **Lemma 12.3 (Overlap Sums — All 3 Parts):**
For `L ≥ 10^36`, `0 < p ≤ 1/2`, `max(10^24, 100 * log L) ≤ H ≤ L / 2`, `100 * L^4 ≤ n`,
central `k` with `|n / k - s₀| ≤ L^{-1/3} / 2`, `|q' - q| ≤ L^{10} / n`, `z = exp q' - 1`,
and `C_reg`-regular histograms `m, m'` (`0 ≤ C_reg ≤ L^4`):
1. For `u ∈ {a, a - 1}` and `v ≥ n * (1 - L^{-3})`:
   `∑_{h ∈ Icc 2 (a - 2)} C(u, h) * h! * Ψ_h * a_h(z) / v^h ≤ L^{20} / n`.
2. `∑_{0.85 s ≤ h ≤ a - 2} Ψ_h * Ψ'_h / μ_h ≤ 10^{13} * T^2 / μ_{a - 2} + exp(-s / 4)`.
3. For `1 ≤ C_1 ≤ L` and `v ≥ n / C_1`:
   `∑_{3 ≤ h < 0.85 s} h! * Ψ_h * Ψ'_h * a_h(z) * C_1^h / v^h ≤ n^{-1/2}`. -/
theorem v3_twoLayer_overlap_sums {n k : ℕ} {p q' C_reg : ℝ} {m m' : ℕ → ℝ}
    (hL : (10 : ℝ) ^ 36 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 24 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    (hq'_diff : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ))
    (hC_nn : 0 ≤ C_reg) (hC_le : C_reg ≤ (v3L n) ^ 4)
    (hreg : isRegularHist n k p C_reg m)
    (hreg' : isRegularHist n k p C_reg m') :
    let L := v3L n
    let a := v3ACut n p
    let s := (n : ℝ) / (k : ℝ)
    let z := Real.exp q' - 1
    (∀ u : ℕ, (u = a ∨ u = a - 1) → ∀ v : ℝ, (n : ℝ) * (1 - L ^ (-(3 : ℝ))) ≤ v →
      ∑ h ∈ Finset.Icc 2 (a - 2),
          (u.choose h : ℝ) * (h.factorial : ℝ) * histPsi a m h * overlapCoeff z h / v ^ h
        ≤ L ^ 20 / (n : ℝ)) ∧
    (∑ h ∈ (Finset.range (a - 1)).filter (fun h : ℕ => (85 / 100 : ℝ) * s ≤ (h : ℝ)),
        histPsi a m h * histPsi a m' h / v3Mu n p h
      ≤ (10 : ℝ) ^ 13 * (v3TwoLayerT n p) ^ 2 / v3Mu n p (a - 2) + Real.exp (-s / 4)) ∧
    (∀ C₁ v : ℝ, 1 ≤ C₁ → C₁ ≤ L → (n : ℝ) / C₁ ≤ v →
      ∑ h ∈ (Finset.Icc 3 (a - 2)).filter (fun h : ℕ => (h : ℝ) < (85 / 100 : ℝ) * s),
          (h.factorial : ℝ) * histPsi a m h * histPsi a m' h * overlapCoeff z h * C₁ ^ h / v ^ h
        ≤ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  intro L a s z
  have F := ovFacts_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band hq'_diff
  have M := ovHist_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band hC_nn hC_le hreg
  have M' := ovHist_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band hC_nn hC_le hreg'
  refine ⟨fun u hu v hv => F.part1 M (by rcases hu with rfl | rfl <;> omega) hv, ?_,
    fun C₁ v hC1_lo hC1_hi hv => F.part3 M M' hC1_lo hC1_hi hv fun h hh => ?_⟩
  · rw [← Finset.sum_filter_add_sum_filter_not _ (fun h : ℕ => (h : ℝ) ≤ s + v3H p), add_comm]
    have ha := F.ha_ge16
    refine add_le_add (F.part2_tail M M' fun h hh => ?_) (F.part2_mid M M' fun h hh => ?_)
    · have h1 := Finset.mem_filter.mp hh
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp h1.1).1
      exact ⟨by omega, not_le.mp h1.2⟩
    · have h1 := Finset.mem_filter.mp hh
      have h3 := Finset.mem_filter.mp h1.1
      have h2 := Finset.mem_range.mp h3.1
      exact ⟨by omega, h3.2, h1.2⟩
  · have h1 := Finset.mem_filter.mp hh
    exact ⟨(Finset.mem_Icc.mp h1.1).2, (Finset.mem_Icc.mp h1.1).1, h1.2⟩

end ChiGnpE2E
