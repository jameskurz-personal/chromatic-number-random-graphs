module

public import ChiGnpE2E.V3TwoLayerOverlap
public import ChiGnpE2E.V3TwoLayerNearPairs
import Mathlib.Tactic

/-!
# Two-Layer Coupling, Exponential Edge-Tilt, `ρ̂_u`, and Rounded Histograms (`V3TwoLayerHist`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Foundational machinery for Section 12.3 (Proposition 12.1) and Section 12.4 of Paper 13 v3:
1. Exact two-stage discrete Bernoulli coupling `gnpExp_sup_eq` (`G(n, p') = G(n, p) ⊔ G(n, r)`).
2. Exact exponential edge-tilt `gnpExp_exp_mul_edgeCard` (`E_p[e^{θ e(G)} f(G)] = λ^N E_{p'}[f(G)]`).
3. Astra C1-compliant deterministic insertion maximum `v3RhoHat`, floored normalizer `v3RkPlus`,
   label-insertion domination `v3RkFamily_union_le_prod_rhoHat` & `v3RkPlus_sdiff_le_prod_rhoHat`,
   and monotone coupling perturbation bound `abs_gnpExp_ratio_pow_sub_le`.
4. Exact Gaussian tail/center bounds on `tiltedPMF`, rounded histogram `twoLayerHist`,
   `𝒮`-independent regular upper-envelope histogram `upperEnvelopeHist`, pair-count stability
   `|F_𝒮 - F_*| ≤ L^{16} m_cap`, multinomial coloring count `histColorings`, and exact
   weight ratio bound `c_𝒮 = w_𝒮 / φ_𝒮 ≤ exp(60 * L * √(H * L))`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-! ### Part 1: Two-Stage Graph Coupling & Exponential Edge-Tilt -/

/-- Exact 1-element decomposition of `powersetExp (insert e S) p f`. -/
private lemma powersetExp_insert_hist {α : Type*} [DecidableEq α] {e : α} {S : Finset α} (he : e ∉ S)
    (p : ℝ) (f : Finset α → ℝ) :
    powersetExp (insert e S) p f
      = p * powersetExp S p (fun T => f (insert e T))
        + (1 - p) * powersetExp S p f := by
  have hsub : ({e} : Finset α) ⊆ insert e S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self e S)
  rw [powersetExp_split (insert e S) {e} hsub p f]
  have hsdiff : insert e S \ {e} = S := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hx, hne⟩; exact (hne rfl).elim; exact hx
    · intro hx; exact ⟨Or.inr hx, fun h => he (h ▸ hx)⟩
  rw [hsdiff]
  have hpow : ({e} : Finset α).powerset = {∅, {e}} := by
    ext U; simp only [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  rw [hpow, Finset.sum_pair (Finset.singleton_nonempty e).ne_empty.symm]
  have hw0 : bernoulliWeight ({e} : Finset α) p ∅ = 1 - p := by unfold bernoulliWeight; simp
  have hw1 : bernoulliWeight ({e} : Finset α) p {e} = p := by unfold bernoulliWeight; simp
  rw [hw0, hw1]
  have h1 : powersetExp S p (fun V => f (∅ ∪ V)) = powersetExp S p f := by
    unfold powersetExp; refine Finset.sum_congr rfl fun V _ => by simp
  have h2 : powersetExp S p (fun V => f ({e} ∪ V)) = powersetExp S p (fun V => f (insert e V)) := by
    unfold powersetExp; refine Finset.sum_congr rfl fun V _ => by simp
  rw [h1, h2]; ring

/-- Exact 2-stage union coupling on `powersetExp`:
for `p' = p + r - p * r`, `E_{S, p'}[f(T)] = E_{S, p}[E_{S, r}[f(A ∪ B)]]`. -/
theorem powersetExp_union_eq {α : Type*} [DecidableEq α] (S : Finset α) (p r : ℝ)
    (f : Finset α → ℝ) :
    powersetExp S (p + r - p * r) f
      = powersetExp S p (fun A => powersetExp S r (fun B => f (A ∪ B))) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    unfold powersetExp
    simp [bernoulliWeight]
  | @insert e S he ih =>
    rw [powersetExp_insert_hist he (p + r - p * r) f]
    rw [powersetExp_insert_hist he p (fun A => powersetExp (insert e S) r (fun B => f (A ∪ B)))]
    have h1 : powersetExp S p (fun A => powersetExp (insert e S) r (fun B => f (insert e A ∪ B)))
        = powersetExp S (p + r - p * r) (fun T => f (insert e T)) := by
      have hinner : ∀ A : Finset α, powersetExp (insert e S) r (fun B => f (insert e A ∪ B))
          = powersetExp S r (fun B => f (insert e (A ∪ B))) := by
        intro A
        rw [powersetExp_insert_hist he r (fun B => f (insert e A ∪ B))]
        have ha : (fun B => f (insert e A ∪ insert e B)) = fun B => f (insert e (A ∪ B)) := by
          ext B; congr 1; ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        have hb : (fun B => f (insert e A ∪ B)) = fun B => f (insert e (A ∪ B)) := by
          ext B; congr 1; exact Finset.insert_union e A B
        rw [ha, hb]; ring
      simp_rw [hinner]
      exact (ih (fun T => f (insert e T))).symm
    have h2 : powersetExp S p (fun A => powersetExp (insert e S) r (fun B => f (A ∪ B)))
        = r * powersetExp S (p + r - p * r) (fun T => f (insert e T))
          + (1 - r) * powersetExp S (p + r - p * r) f := by
      have hinner : ∀ A : Finset α, powersetExp (insert e S) r (fun B => f (A ∪ B))
          = r * powersetExp S r (fun B => f (insert e (A ∪ B)))
            + (1 - r) * powersetExp S r (fun B => f (A ∪ B)) := by
        intro A
        rw [powersetExp_insert_hist he r (fun B => f (A ∪ B))]
        have ha : (fun B => f (A ∪ insert e B)) = fun B => f (insert e (A ∪ B)) := by
          ext B; congr 1; exact Finset.union_insert e A B
        rw [ha]
      simp_rw [hinner]
      have hlin : powersetExp S p (fun A => r * powersetExp S r (fun B => f (insert e (A ∪ B)))
            + (1 - r) * powersetExp S r (fun B => f (A ∪ B)))
          = r * powersetExp S p (fun A => powersetExp S r (fun B => f (insert e (A ∪ B))))
            + (1 - r) * powersetExp S p (fun A => powersetExp S r (fun B => f (A ∪ B))) := by
        unfold powersetExp
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ r, mul_comm _ (1 - r),
          mul_assoc, ← Finset.mul_sum]
      rw [hlin, ← ih (fun T => f (insert e T)), ← ih f]
    rw [h1, h2]; ring

/-- **Exact 2-Stage Discrete Coupling on `SimpleGraph (Fin n)`:**
If `p' = p + r - p * r`, then `G(n, p')` has the exact law of `G ⊔ H` for independent
`G ~ G(n, p)` and `H ~ G(n, r)`. -/
theorem gnpExp_sup_eq (n : ℕ) (p r : ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    gnpExp n (p + r - p * r) f = gnpExp n p (fun G => gnpExp n r (fun H => f (G ⊔ H))) := by
  rw [gnpExp_eq_powersetExp, powersetExp_union_eq (edgePairs n) p r]
  rw [gnpExp_eq_powersetExp]
  unfold powersetExp
  refine Finset.sum_congr rfl fun A hA => ?_
  congr 1
  dsimp only
  rw [gnpExp_eq_powersetExp]
  unfold powersetExp
  refine Finset.sum_congr rfl fun B hB => ?_
  congr 1
  have hsup : graphOfFinset A ⊔ graphOfFinset B = graphOfFinset (A ∪ B) := by
    ext u v
    simp only [SimpleGraph.sup_adj, graphOfFinset, SimpleGraph.fromEdgeSet_adj,
      Finset.mem_coe, Finset.mem_union]
    tauto
  dsimp only
  rw [hsup]

/-- **Exact Exponential Edge-Tilt Identity (`eq:v3-tl-tilt`):**
For `p ∈ (0, 1)`, `θ : ℝ`, `λ := 1 - p + p * exp θ`, `p' := p * exp θ / λ`:
`E_p[exp(θ * e(G)) * f(G)] = λ^N * E_{p'}[f(G)]` and `1 - p' = (1 - p) / λ`. -/
theorem gnpExp_exp_mul_edgeCard (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (θ : ℝ)
    (f : SimpleGraph (Fin n) → ℝ) :
    let lam := 1 - p + p * Real.exp θ
    let p' := p * Real.exp θ / lam
    0 < lam ∧ 0 < p' ∧ p' < 1 ∧ 1 - p' = (1 - p) / lam ∧
    gnpExp n p (fun G => Real.exp (θ * (G.edgeFinset.card : ℝ)) * f G)
      = lam ^ (n.choose 2) * gnpExp n p' f := by
  intro lam p'
  have hlam_pos : 0 < lam := by dsimp only [lam]; have := Real.exp_pos θ; nlinarith only [hp0, hp1, this]
  have hp'_pos : 0 < p' := by dsimp only [p']; positivity
  have h1mp' : 1 - p' = (1 - p) / lam := by
    dsimp only [p', lam]; field_simp [hlam_pos.ne']; ring
  have hp'_lt1 : p' < 1 := by
    have : 0 < 1 - p' := by rw [h1mp']; exact div_pos (by linarith only [hp1]) hlam_pos
    linarith only [this]
  refine ⟨hlam_pos, hp'_pos, hp'_lt1, h1mp', ?_⟩
  unfold gnpExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun G _ => ?_
  have hcard_le : G.edgeFinset.card ≤ n.choose 2 := by
    rw [← card_edgePairs]; exact Finset.card_le_card (edgeFinset_subset_edgePairs G)
  have hwt : gnpWeight n p G * Real.exp (θ * (G.edgeFinset.card : ℝ))
      = lam ^ (n.choose 2) * gnpWeight n p' G := by
    unfold gnpWeight
    have hexp_pow : Real.exp (θ * (G.edgeFinset.card : ℝ)) = (Real.exp θ) ^ G.edgeFinset.card := by
      rw [mul_comm, Real.exp_natCast_mul]
    rw [hexp_pow, h1mp', div_pow, div_pow]
    have hlam_split : lam ^ (n.choose 2) = lam ^ G.edgeFinset.card * lam ^ (n.choose 2 - G.edgeFinset.card) := by
      rw [← pow_add, Nat.add_sub_of_le hcard_le]
    rw [hlam_split]
    rw [mul_pow]
    field_simp
  calc gnpWeight n p G * (Real.exp (θ * (G.edgeFinset.card : ℝ)) * f G)
      = (gnpWeight n p G * Real.exp (θ * (G.edgeFinset.card : ℝ))) * f G := by ring
    _ = (lam ^ (n.choose 2) * gnpWeight n p' G) * f G := by rw [hwt]
    _ = lam ^ (n.choose 2) * (gnpWeight n p' G * f G) := by ring

/-! ### Part 2: Deterministic Insertion Max `v3RhoHat` & Floored Normalizer `v3RkPlus` -/

/-- **Astra C1-Compliant Deterministic Maximum Insertion Ratio `ρ̂_u`:**
Maximum of `exp(S(n - y - u, k - r - 1) - S(n - y, k - r))` over ALL feasible count pairs `(r, y)`
admitting a further disjoint `u`-label under the cutoff `m_cap` (`r < m_cap`, `y ≤ a * r`). -/
noncomputable def v3RhoHat (n k a m_cap u : ℕ) (q : ℝ) : ℝ :=
  let S := ((Finset.range m_cap) ×ˢ (Finset.range (a * m_cap + 1))).filter (fun ry => ry.2 ≤ a * ry.1)
  if h : S.Nonempty then
    S.sup' h (fun ry =>
      Real.exp (v3SInt (a - 2) q (n - (ry.2 + u)) (k - (ry.1 + 1))
        - v3SInt (a - 2) q (n - ry.2) (k - ry.1)))
  else 0

lemma v3RhoHat_nonneg (n k a m_cap u : ℕ) (q : ℝ) : 0 ≤ v3RhoHat n k a m_cap u q := by
  unfold v3RhoHat
  dsimp only
  split_ifs with h
  · rcases h with ⟨ry, hry⟩
    exact (Real.exp_pos _).le.trans (Finset.le_sup' (f := fun ry : ℕ × ℕ =>
      Real.exp (v3SInt (a - 2) q (n - (ry.2 + u)) (k - (ry.1 + 1))
        - v3SInt (a - 2) q (n - ry.2) (k - ry.1))) hry)
  · exact le_rfl

/-- Exact single-label insertion domination using `v3RhoHat`:
for any family `F ⊆ twoLayerLabels n a` and `W ∈ twoLayerLabels n a` with `W ∉ F`:
`v3RkFamily (insert W F) ≤ (1 + v3RhoHat n k a m_cap W.card q) * v3RkFamily F`. -/
theorem v3RkFamily_insert_le_rhoHat {n k a m_cap : ℕ} {q : ℝ}
    {F : Finset (Finset (Fin n))} (hF : F ⊆ twoLayerLabels n a)
    {W : Finset (Fin n)} (hW : W ∈ twoLayerLabels n a) (hW_not : W ∉ F) :
    v3RkFamily n k a m_cap q (insert W F)
      ≤ (1 + v3RhoHat n k a m_cap W.card q) * v3RkFamily n k a m_cap q F := by
  have _ := hW
  refine v3RkFamily_insert_le n k a m_cap q F W (v3RhoHat_nonneg n k a m_cap W.card q) ?_
  intro 𝒮 h𝒮 hdisj hcard
  have h𝒮_sub : 𝒮 ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp h𝒮).1
  have hW_notS : W ∉ 𝒮 := fun h => hW_not (h𝒮_sub h)
  have hverts_le : (matchingVerts 𝒮).card ≤ a * 𝒮.card := by
    unfold matchingVerts
    calc (𝒮.biUnion id).card ≤ ∑ U ∈ 𝒮, U.card := Finset.card_biUnion_le
      _ ≤ ∑ _U ∈ 𝒮, a := Finset.sum_le_sum fun U hU => by
          have hU_lab := hF (h𝒮_sub hU)
          rcases Finset.mem_union.mp hU_lab with h | h <;>
              (have := (Finset.mem_powersetCard.mp h).2; omega)
      _ = 𝒮.card * a := by rw [Finset.sum_const, smul_eq_mul]
      _ = a * 𝒮.card := mul_comm _ _
  have hry_mem : (𝒮.card, (matchingVerts 𝒮).card) ∈ ((Finset.range m_cap) ×ˢ (Finset.range (a * m_cap + 1))).filter
      (fun ry => ry.2 ≤ a * ry.1) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by
        have : a * 𝒮.card ≤ a * m_cap := Nat.mul_le_mul_left a (by omega)
        omega)⟩, hverts_le⟩
  have hcard_ins : (insert W 𝒮).card = 𝒮.card + 1 := Finset.card_insert_of_notMem hW_notS
  have hverts_ins : (matchingVerts (insert W 𝒮)).card = (matchingVerts 𝒮).card + W.card := by
    unfold matchingVerts
    rw [Finset.biUnion_insert, id_eq, Finset.card_union_of_disjoint]
    · exact Nat.add_comm _ _
    · rw [Finset.disjoint_biUnion_right]; exact fun U hU => (hdisj U hU).symm
  have hrho_ge : Real.exp (v3SInt (a - 2) q (n - ((matchingVerts 𝒮).card + W.card)) (k - (𝒮.card + 1))
        - v3SInt (a - 2) q (n - (matchingVerts 𝒮).card) (k - 𝒮.card))
      ≤ v3RhoHat n k a m_cap W.card q := by
    unfold v3RhoHat
    dsimp only
    rw [dite_eq_left ⟨_, hry_mem⟩]
    exact Finset.le_sup' (f := fun ry : ℕ × ℕ =>
      Real.exp (v3SInt (a - 2) q (n - (ry.2 + W.card)) (k - (ry.1 + 1))
        - v3SInt (a - 2) q (n - ry.2) (k - ry.1))) hry_mem
  unfold matchingWeight
  rw [hcard_ins, hverts_ins]
  have hid : Real.exp (v3SInt (a - 2) q (n - ((matchingVerts 𝒮).card + W.card)) (k - (𝒮.card + 1)))
      = Real.exp (v3SInt (a - 2) q (n - ((matchingVerts 𝒮).card + W.card)) (k - (𝒮.card + 1))
          - v3SInt (a - 2) q (n - (matchingVerts 𝒮).card) (k - 𝒮.card))
        * Real.exp (v3SInt (a - 2) q (n - (matchingVerts 𝒮).card) (k - 𝒮.card)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right hrho_ge (Real.exp_pos _).le

/-- Products of factors `≥ 1` are monotone in the index set. -/
lemma prod_le_prod_subset_hist {ι : Type*} [DecidableEq ι] {s t : Finset ι} {f : ι → ℝ} (h : s ⊆ t)
    (hf : ∀ i, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff h]
  refine le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => zero_le_one.trans (hf i)) ?_
  exact Finset.prod_induction f (fun x => 1 ≤ x)
    (fun _ _ h1 h2 => one_le_mul_of_one_le_of_one_le h1 h2) le_rfl fun i _ => hf i

/-- Multi-label insertion domination: inserting any subset `D ⊆ twoLayerLabels n a` into `F`
multiplies `v3RkFamily` by at most `∏ W ∈ D \ F, (1 + v3RhoHat ... W.card)`. -/
theorem v3RkFamily_union_le_prod_rhoHat {n k a m_cap : ℕ} {q : ℝ}
    {F D : Finset (Finset (Fin n))} (hF : F ⊆ twoLayerLabels n a) (hD : D ⊆ twoLayerLabels n a) :
    v3RkFamily n k a m_cap q (F ∪ D)
      ≤ (∏ W ∈ D \ F, (1 + v3RhoHat n k a m_cap W.card q)) * v3RkFamily n k a m_cap q F := by
  have hrew : F ∪ D = F ∪ (D \ F) := Finset.union_sdiff_self_eq_union.symm
  rw [hrew]
  clear hrew
  set E := D \ F
  have hE_sub : E ⊆ twoLayerLabels n a := Finset.sdiff_subset.trans hD
  have hE_disj : Disjoint E F := Finset.sdiff_disjoint
  clear_value E
  induction E using Finset.induction_on with
  | empty => simp
  | @insert W E' hnot ih =>
    have hW_mem : W ∈ twoLayerLabels n a := hE_sub (Finset.mem_insert_self W E')
    have hE'_sub : E' ⊆ twoLayerLabels n a := (Finset.subset_insert W E').trans hE_sub
    have hW_notF : W ∉ F := Finset.disjoint_left.mp hE_disj (Finset.mem_insert_self W E')
    have hE'_disj : Disjoint E' F := hE_disj.mono_left (Finset.subset_insert W E')
    have hW_notU : W ∉ F ∪ E' := by
      simp only [Finset.mem_union, not_or]; exact ⟨hW_notF, hnot⟩
    have hU_sub : F ∪ E' ⊆ twoLayerLabels n a := Finset.union_subset hF hE'_sub
    rw [Finset.union_insert, Finset.prod_insert hnot]
    have hstep := v3RkFamily_insert_le_rhoHat (n := n) (k := k) (a := a) (m_cap := m_cap) (q := q) hU_sub hW_mem hW_notU
    have h1_nn : 0 ≤ 1 + v3RhoHat n k a m_cap W.card q := by linarith only [v3RhoHat_nonneg n k a m_cap W.card q]
    calc v3RkFamily n k a m_cap q (insert W (F ∪ E'))
        ≤ (1 + v3RhoHat n k a m_cap W.card q) * v3RkFamily n k a m_cap q (F ∪ E') := hstep
      _ ≤ (1 + v3RhoHat n k a m_cap W.card q)
            * ((∏ U ∈ E', (1 + v3RhoHat n k a m_cap U.card q)) * v3RkFamily n k a m_cap q F) :=
          mul_le_mul_of_nonneg_left (ih hE'_sub hE'_disj) h1_nn
      _ = _ := by ring

/-- Floored two-layer normalizer `ℜ^+ := max(ℜ_k, C)` (with `C = exp(K * D)`). -/
noncomputable def v3RkPlus (n k a m_cap : ℕ) (q C : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  max (v3Rk n k a m_cap q G) C

lemma v3RkPlus_pos (n k a m_cap : ℕ) (q C : ℝ) (G : SimpleGraph (Fin n)) :
    0 < v3RkPlus n k a m_cap q C G :=
  lt_of_lt_of_le (v3Rk_pos n k a m_cap q G) (le_max_left _ _)

lemma v3RkPlus_antitone (n k a m_cap : ℕ) (q C : ℝ) {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ ≤ G₂) :
    v3RkPlus n k a m_cap q C G₂ ≤ v3RkPlus n k a m_cap q C G₁ :=
  max_le_max (v3Rk_antitone n k a m_cap q h) le_rfl

/-- Exact edge-deletion effect on `v3RkPlus`: deleting any edge set `E` creates only labels `W`
with `∅ ≠ E(G[W]) ⊆ E`, multiplying `v3RkPlus` by at most `∏_W (1 + ρ̂_{|W|})`. -/
theorem v3RkPlus_sdiff_le_prod_rhoHat (n k a m_cap : ℕ) (q : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (G : SimpleGraph (Fin n)) (E : Finset (Sym2 (Fin n))) :
    let G' := graphOfFinset (G.edgeFinset \ E)
    let created := (twoLayerLabels n a).filter
      (fun W => (indepEdges W ∩ G.edgeFinset).Nonempty ∧ indepEdges W ∩ G.edgeFinset ⊆ E)
    v3RkPlus n k a m_cap q C G'
      ≤ (∏ W ∈ created, (1 + v3RhoHat n k a m_cap W.card q)) * v3RkPlus n k a m_cap q C G := by
  intro G' created
  have hE'_sub : G.edgeFinset \ E ⊆ edgePairs n := Finset.sdiff_subset.trans (edgeFinset_subset_edgePairs G)
  have hG'_edges : G'.edgeFinset = G.edgeFinset \ E := edgeFinset_graphOfFinset hE'_sub
  have hfam_sub : twoLayerLabelsOf a G' ⊆ twoLayerLabelsOf a G ∪ created := by
    intro W hW
    have hWm := Finset.mem_filter.mp hW
    by_cases hG : Disjoint (indepEdges W) G.edgeFinset
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hWm.1, (isIndepSet_iff_disjoint_edgeFinset G W).mpr hG⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hWm.1, ?_, ?_⟩)
      · rw [Finset.not_disjoint_iff] at hG
        rcases hG with ⟨e, heW, heG⟩
        exact ⟨e, Finset.mem_inter.mpr ⟨heW, heG⟩⟩
      · intro e he
        have hem := Finset.mem_inter.mp he
        by_contra heE
        have heG' : e ∈ G'.edgeFinset := by rw [hG'_edges]; exact Finset.mem_sdiff.mpr ⟨hem.2, heE⟩
        exact Finset.disjoint_left.mp ((isIndepSet_iff_disjoint_edgeFinset G' W).mp hWm.2) hem.1 heG'
  have hmono : v3Rk n k a m_cap q G' ≤ v3RkFamily n k a m_cap q (twoLayerLabelsOf a G ∪ created) := by
    exact v3RkFamily_mono n k a m_cap q hfam_sub
  have hunion := v3RkFamily_union_le_prod_rhoHat (n := n) (k := k) (a := a) (m_cap := m_cap) (q := q)
    (F := twoLayerLabelsOf a G) (D := created) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hprod_ge : ∏ W ∈ created \ twoLayerLabelsOf a G, (1 + v3RhoHat n k a m_cap W.card q)
      ≤ ∏ W ∈ created, (1 + v3RhoHat n k a m_cap W.card q) := by
    refine prod_le_prod_subset_hist Finset.sdiff_subset fun W => ?_
    linarith only [v3RhoHat_nonneg n k a m_cap W.card q]
  have hprod_ge1 : 1 ≤ ∏ W ∈ created, (1 + v3RhoHat n k a m_cap W.card q) := by
    simpa using prod_le_prod_subset_hist (Finset.empty_subset created)
      (f := fun W => 1 + v3RhoHat n k a m_cap W.card q)
      fun W => by linarith only [v3RhoHat_nonneg n k a m_cap W.card q]
  have hRk_le : v3Rk n k a m_cap q G'
      ≤ (∏ W ∈ created, (1 + v3RhoHat n k a m_cap W.card q)) * v3Rk n k a m_cap q G := by
    calc v3Rk n k a m_cap q G'
        ≤ v3RkFamily n k a m_cap q (twoLayerLabelsOf a G ∪ created) := hmono
      _ ≤ (∏ W ∈ created \ twoLayerLabelsOf a G, (1 + v3RhoHat n k a m_cap W.card q)) * v3Rk n k a m_cap q G := hunion
      _ ≤ (∏ W ∈ created, (1 + v3RhoHat n k a m_cap W.card q)) * v3Rk n k a m_cap q G :=
          mul_le_mul_of_nonneg_right hprod_ge (v3Rk_pos n k a m_cap q G).le
  unfold v3RkPlus
  refine max_le ?_ ?_
  · exact hRk_le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith only [hprod_ge1]))
  · calc C = 1 * C := (one_mul C).symm
      _ ≤ (∏ W ∈ created, (1 + v3RhoHat n k a m_cap W.card q)) * C := mul_le_mul_of_nonneg_right hprod_ge1 hC
      _ ≤ (∏ W ∈ created, (1 + v3RhoHat n k a m_cap W.card q)) * max (v3Rk n k a m_cap q G) C :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith only [hprod_ge1])

/-- `k π_u ≤ 2 e^{12} T` (and `π_u > 0`) for the three top sizes `u ∈ {a - 2, a - 1, a}`. -/
lemma k_mul_pi_le_T {n k u : ℕ} {p : ℝ}
    (hL : (10 : ℝ) ^ 36 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 24 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    (hu : u ∈ ({v3ACut n p - 2, v3ACut n p - 1, v3ACut n p} : Finset ℕ)) :
    0 < v3PiExtrap (v3ACut n p - 2) (v3q p) ((n : ℝ) / (k : ℝ)) u ∧
    (k : ℝ) * v3PiExtrap (v3ACut n p - 2) (v3q p) ((n : ℝ) / (k : ℝ)) u
      ≤ 2 * Real.exp 12 * v3TwoLayerT n p := by
  have F := ovFacts_of (q' := v3q p) hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band
    (by rw [sub_self, abs_zero]; exact div_nonneg (pow_nonneg (by linarith only [hL]) _) (Nat.cast_nonneg _))
  have hH_ge24 : (10 : ℝ) ^ 24 ≤ v3H p := le_trans (le_max_left _ _) hH_lo
  have hH_geL : 100 * Real.log (v3L n) ≤ v3H p := le_trans (le_max_right _ _) hH_lo
  have hL6 := F.hL6
  have hL_pos := F.hL_pos
  have hH_pos := F.hH_pos
  have ha_ge := F.ha_ge16
  have hloc := v3ACut_location_bounds (by linarith only [hL6]) hp0 hp1 hH_geL (by linarith only [hH_hi, hL_pos]) hL_n
  have ha_lo := hloc.1.1
  have hT_bds := hloc.2.2.2.2.1 u hu
  clear hloc
  have hasymp := v3PiExtrap_asymp_TProxy hL6 hp0 hp1
    (max_le (by linarith only [hH_ge24]) hH_geL) hH_hi hL_n hk1 hk_band hu
  dsimp only at hasymp ha_lo hT_bds
  have hT0 : 0 < v3TwoLayerT n p := by
    unfold v3TwoLayerT
    exact div_pos (mul_pos F.hn_pos (Real.exp_pos _)) (mul_pos hL_pos (Real.rpow_pos_of_pos hH_pos _))
  have hT_pos : 0 < v3TProxy n p u := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hT0) hT_bds.1
  have hpi_pos : 0 < v3PiExtrap (v3ACut n p - 2) (v3q p) ((n : ℝ) / (k : ℝ)) u := by
    unfold v3PiExtrap
    have hs_lt : (n : ℝ) / (k : ℝ) < ((v3ACut n p - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ v3ACut n p)]
      push_cast
      linarith only [F.hs_hi, ha_lo, hH_ge24]
    have hν := (v3SaddleNu_spec (by omega) (v3q p) F.hs_pos hs_lt).1
    exact div_pos (tiltedWeight_pos hν _ _) (tiltedZ_pos _ hν _)
  refine ⟨hpi_pos, ?_⟩
  have hsqH_ge : (10 : ℝ) ^ 12 ≤ Real.sqrt (v3H p) := by
    rw [Real.le_sqrt (by positivity) hH_pos.le]; linarith only [hH_ge24]
  have hL13_le : (v3L n) ^ (-(1 / 3 : ℝ)) ≤ 1 / (10 : ℝ) ^ 12 := by
    have h1 : ((10 : ℝ) ^ 36) ^ (-(1 / 3 : ℝ)) = 1 / (10 : ℝ) ^ 12 := by
      rw [← Real.rpow_natCast (10 : ℝ) 36, ← Real.rpow_mul (by norm_num),
        show ((36 : ℕ) : ℝ) * (-(1 / 3)) = ((-12 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      norm_num
    rw [← h1]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hL (by norm_num)
  have h1 : 1 / Real.sqrt (v3H p) ≤ 1 / (10 : ℝ) ^ 12 := one_div_le_one_div_of_le (by positivity) hsqH_ge
  have hlog_hi := (abs_le.mp hasymp).2
  have hhalf : Real.log ((k : ℝ) * v3PiExtrap (v3ACut n p - 2) (v3q p) ((n : ℝ) / (k : ℝ)) u / v3TProxy n p u)
      ≤ 1 / 2 := by linarith only [hlog_hi, h1, hL13_le]
  have hrat := Real.exp_le_exp.mpr hhalf
  rw [Real.exp_log (div_pos (mul_pos F.hk_pos hpi_pos) hT_pos)] at hrat
  have h2 := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h3 := (div_le_iff₀ hT_pos).mp (hrat.trans h2)
  have h4 : (1 + 1 / 2 + (1 / 2 : ℝ) ^ 2) * v3TProxy n p u ≤ 2 * v3TProxy n p u :=
    mul_le_mul_of_nonneg_right (by norm_num) hT_pos.le
  linarith only [h3, h4, hT_bds.2]

/-- Upper bound on `v3RhoHat` and `eq:v3-tl-cost` from Lemma 12.1 (`v3_twoLayer_insertion_identity`)
and `v3PiExtrap_asymp_TProxy` + `v3ACut_location_bounds`. -/
theorem v3RhoHat_le_of_insertion {n k u : ℕ} {p : ℝ}
    (hL : (10 : ℝ) ^ 36 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 24 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    (hu : u = v3ACut n p ∨ u = v3ACut n p - 1) :
    let L := v3L n
    let H := v3H p
    let q := v3q p
    let a := v3ACut n p
    let m_cap := v3TwoLayerMCap n p
    let ρ_u := (k : ℝ) * v3PiExtrap (a - 2) q ((n : ℝ) / (k : ℝ)) u / v3Mu n p u
    v3RhoHat n k a m_cap u q ≤ ρ_u * Real.exp (L ^ 8 * Real.exp (-H)) ∧
    Real.log (1 + v3RhoHat n k a m_cap u q) * v3Mu n p u ≤ 4 * Real.exp 12 * v3TwoLayerT n p := by
  intro L H q a m_cap ρ_u
  have F := ovFacts_of (q' := v3q p) hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band
    (by rw [sub_self, abs_zero]; exact div_nonneg (pow_nonneg (by linarith only [hL]) _) (Nat.cast_nonneg _))
  have hL6 : (10 : ℝ) ^ 6 ≤ L := F.hL6
  have hH_geL : 100 * Real.log L ≤ H := le_trans (le_max_right _ _) hH_lo
  have hH_lo8 : max (10 ^ 8 : ℝ) (100 * Real.log L) ≤ H := max_le F.hH_ge8 hH_geL
  have hL_pos : 0 < L := F.hL_pos
  have ha_ge : 16 ≤ a := F.ha_ge16
  have hmu_pos : 0 < v3Mu n p u := F.mu_pos (by change u ≤ a; change u = a ∨ u = a - 1 at hu; omega)
  have hu_mem : u ∈ ({v3ACut n p - 2, v3ACut n p - 1, v3ACut n p} : Finset ℕ) := by
    rcases hu with rfl | rfl <;> simp
  obtain ⟨hpi_pos, hkpi_le⟩ := k_mul_pi_le_T hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band hu_mem
  have hρ_pos : 0 < ρ_u := div_pos (mul_pos F.hk_pos hpi_pos) hmu_pos
  have hrho_hat_le : v3RhoHat n k a m_cap u q ≤ ρ_u * Real.exp (L ^ 8 * Real.exp (-H)) := by
    unfold v3RhoHat
    dsimp only
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun ry hry => ?_
      have hm := Finset.mem_filter.mp hry
      have hp := Finset.mem_product.mp hm.1
      have hr : ry.1 ≤ m_cap := le_of_lt (Finset.mem_range.mp hp.1)
      have hy : ry.2 ≤ a * ry.1 := hm.2
      have hins := (v3_twoLayer_insertion_identity hL6 hp0 hp1 hH_lo8 hH_hi hL_n hk1 hk_band hr hy hu).2.2.1
      have hsub_le := (abs_le.mp hins).2
      have hcast_eq : n - (ry.2 + u) = n - ry.2 - u ∧ k - (ry.1 + 1) = k - ry.1 - 1 := ⟨by omega, by omega⟩
      rw [hcast_eq.1, hcast_eq.2]
      calc Real.exp (v3SInt (a - 2) q (n - ry.2 - u) (k - ry.1 - 1) - v3SInt (a - 2) q (n - ry.2) (k - ry.1))
          ≤ Real.exp (Real.log ρ_u + L ^ 8 * Real.exp (-H)) := Real.exp_le_exp.mpr (by linarith only [hsub_le])
        _ = ρ_u * Real.exp (L ^ 8 * Real.exp (-H)) := by rw [Real.exp_add, Real.exp_log hρ_pos]
    · positivity
  refine ⟨hrho_hat_le, ?_⟩
  have hlog_le : Real.log (1 + v3RhoHat n k a m_cap u q) ≤ v3RhoHat n k a m_cap u q := by
    have hnn := v3RhoHat_nonneg n k a m_cap u q
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + v3RhoHat n k a m_cap u q by linarith only [hnn])]
  have hexp_err : Real.exp (L ^ 8 * Real.exp (-H)) ≤ 2 := by
    have hL8 : L ^ 8 * Real.exp (-H) ≤ 1 / 2 := by
      have h1 : L ^ 100 ≤ Real.exp H := by
        have h2 : ((100 : ℕ) : ℝ) * Real.log L ≤ H := by push_cast; exact hH_geL
        calc L ^ 100 = Real.exp (((100 : ℕ) : ℝ) * Real.log L) := by
              rw [Real.exp_natCast_mul, Real.exp_log hL_pos]
          _ ≤ Real.exp H := Real.exp_le_exp.mpr h2
      have h3 : 2 * L ^ 8 ≤ L ^ 100 := by
        have h4 : L ^ 9 ≤ L ^ 100 := pow_le_pow_right₀ (by linarith only [hL6]) (by omega)
        have h5 : 2 * L ^ 8 ≤ L * L ^ 8 := mul_le_mul_of_nonneg_right (by linarith only [hL6]) (by positivity)
        linarith only [h4, h5, show L * L ^ 8 = L ^ 9 by ring]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos H) (by norm_num)]
      linarith only [h1, h3]
    exact (Real.exp_le_exp.mpr hL8).trans (by
      have := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num); linarith only [this])
  have hρmu : ρ_u * v3Mu n p u = (k : ℝ) * v3PiExtrap (a - 2) q ((n : ℝ) / (k : ℝ)) u := by
    dsimp only [ρ_u]; exact div_mul_cancel₀ _ hmu_pos.ne'
  have hT_nn : 0 ≤ v3TwoLayerT n p := F.hT_nn
  calc Real.log (1 + v3RhoHat n k a m_cap u q) * v3Mu n p u
      ≤ v3RhoHat n k a m_cap u q * v3Mu n p u := mul_le_mul_of_nonneg_right hlog_le hmu_pos.le
    _ ≤ (ρ_u * Real.exp (L ^ 8 * Real.exp (-H))) * v3Mu n p u := mul_le_mul_of_nonneg_right hrho_hat_le hmu_pos.le
    _ = (ρ_u * v3Mu n p u) * Real.exp (L ^ 8 * Real.exp (-H)) := by ring
    _ ≤ (2 * Real.exp 12 * v3TwoLayerT n p) * 2 := by
        rw [hρmu]; exact mul_le_mul hkpi_le hexp_err (Real.exp_pos _).le (by positivity)
    _ = 4 * Real.exp 12 * v3TwoLayerT n p := by ring

/-- Product expectation of a finite sum of product-form indicators under independent
`G ~ G(n, p)`, `H ~ G(n, r)`. -/
lemma gnpExp_gnpExp_sum_indicator {n : ℕ} (p r c : ℝ) {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (A B : ι → SimpleGraph (Fin n) → Prop) :
    gnpExp n p (fun G => gnpExp n r (fun H => c * ∑ W ∈ S, if A W G ∧ B W H then w W else 0))
      = c * ∑ W ∈ S, w W * gnpProb n p (A W) * gnpProb n r (B W) := by
  have hprob : ∀ (x : ℝ) (E : SimpleGraph (Fin n) → Prop),
      gnpProb n x E = ∑ G : SimpleGraph (Fin n), if E G then gnpWeight n x G else 0 := by
    intro x E; unfold gnpProb; rw [Finset.sum_filter]
  have hinner : ∀ G : SimpleGraph (Fin n),
      gnpExp n r (fun H => c * ∑ W ∈ S, if A W G ∧ B W H then w W else 0)
        = c * ∑ W ∈ S, (if A W G then w W else 0) * gnpProb n r (B W) := by
    intro G
    unfold gnpExp
    simp_rw [hprob, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun H _ => ?_
    by_cases h1 : A W G <;> by_cases h2 : B W H <;> simp [h1, h2]
    ring
  simp_rw [hinner]
  unfold gnpExp
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [hprob p (A W), Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun G _ => ?_
  by_cases h1 : A W G <;> simp [h1]
  ring

/-- Weighted label sum: `P(W indep) = (1 - p)^{C(|W|, 2)}` and `P(W hit) ≤ r C(|W|, 2)`. -/
lemma sum_labels_prob_le (n a : ℕ) {p r : ℝ} (hp : 0 ≤ 1 - p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha2 : 2 ≤ a)
    (w : ℕ → ℝ) (hw : ∀ u, 0 ≤ w u) :
    ∑ W ∈ twoLayerLabels n a, w W.card
        * gnpProb n p (fun G => Disjoint (indepEdges W) G.edgeFinset)
        * gnpProb n r (fun H => ¬ Disjoint (indepEdges W) H.edgeFinset)
      ≤ r * (w a * v3Mu n p a * (a.choose 2 : ℝ)
          + w (a - 1) * v3Mu n p (a - 1) * ((a - 1).choose 2 : ℝ)) := by
  -- Evaluate the probabilities for each `W ∈ twoLayerLabels n a`:
  have hW_prob : ∀ W ∈ twoLayerLabels n a,
      gnpProb n p (fun G => Disjoint (indepEdges W) G.edgeFinset) = (1 - p) ^ (W.card.choose 2) ∧
      gnpProb n r (fun H => ¬ Disjoint (indepEdges W) H.edgeFinset) ≤ r * (W.card.choose 2 : ℝ) := by
    intro W _
    constructor
    · rw [← gnpProb_isIndepSet p W]
      congr 1; ext G; exact (isIndepSet_iff_disjoint_edgeFinset G W).symm
    · have hprob : gnpProb n r (fun H => Disjoint (indepEdges W) H.edgeFinset) = (1 - r) ^ (W.card.choose 2) := by
        rw [← gnpProb_isIndepSet r W]
        congr 1; ext G; exact (isIndepSet_iff_disjoint_edgeFinset G W).symm
      rw [gnpProb_compl, hprob]
      -- Bernoulli inequality `1 - (1 - r)^m ≤ r * m`!
      have hbern : ∀ m : ℕ, 1 - (1 - r) ^ m ≤ r * (m : ℝ) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, Nat.cast_add, Nat.cast_one]
          have hpow_le : (1 - r) ^ m ≤ 1 := pow_le_one₀ (by linarith only [hr1]) (by linarith only [hr0])
          nlinarith only [ih, hr0, hr1, hpow_le]
      exact hbern (W.card.choose 2)
  -- Split `twoLayerLabels n a` into sizes `a` and `a - 1`:
  have hsplit_lab : twoLayerLabels n a
      = (Finset.univ : Finset (Fin n)).powersetCard a ∪ (Finset.univ : Finset (Fin n)).powersetCard (a - 1) := rfl
  have hdisj_lab : Disjoint ((Finset.univ : Finset (Fin n)).powersetCard a)
      ((Finset.univ : Finset (Fin n)).powersetCard (a - 1)) := by
    rw [Finset.disjoint_left]; intro W h1 h2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    omega
  rw [hsplit_lab, Finset.sum_union hdisj_lab]
  have hpart : ∀ u : ℕ, (u = a ∨ u = a - 1) →
      ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
        w W.card
        * gnpProb n p (fun G => Disjoint (indepEdges W) G.edgeFinset)
        * gnpProb n r (fun H => ¬ Disjoint (indepEdges W) H.edgeFinset)
      ≤ r * (w u * v3Mu n p u * (u.choose 2 : ℝ)) := by
    intro u hu
    calc _ ≤ ∑ _W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
              w u * (1 - p) ^ (u.choose 2) * (r * (u.choose 2 : ℝ)) := by
          refine Finset.sum_le_sum fun W hW => ?_
          have hWc : W.card = u := (Finset.mem_powersetCard.mp hW).2
          have hWmem : W ∈ twoLayerLabels n a := by
            rw [hsplit_lab]; rcases hu with rfl | rfl
            · exact Finset.mem_union_left _ hW
            · exact Finset.mem_union_right _ hW
          have hwp := hW_prob W hWmem
          rw [hWc] at hwp ⊢
          rw [hwp.1]
          have hlog_nn : 0 ≤ w u := hw u
          have hpow_nn : 0 ≤ (1 - p) ^ (u.choose 2) := pow_nonneg hp _
          exact mul_le_mul_of_nonneg_left hwp.2 (mul_nonneg hlog_nn hpow_nn)
      _ = ((n.choose u : ℝ)) * (w u * (1 - p) ^ (u.choose 2) * (r * (u.choose 2 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = r * (w u * v3Mu n p u * (u.choose 2 : ℝ)) := by
          unfold v3Mu; ring
  have ha_p := hpart a (Or.inl rfl)
  have hb_p := hpart (a - 1) (Or.inr rfl)
  linarith only [ha_p, hb_p]

/-- **Monotone Coupling Perturbation Bound (`eq:v3-tl-q`), arbitrary weight parameter `q`:**
For `0 < p ≤ p' < 1`, `C > 0`, and `i ∈ {1, 2}`, shifting edge probability from `p` to `p'`
changes `E[(ℜ_k / ℜ^+)^i]` by at most
`i * ((p' - p) / (1 - p)) * ∑_{u ∈ {a, a - 1}} log(1 + ρ̂_u) * μ_u * C(u, 2)`. -/
theorem abs_gnpExp_ratio_pow_sub_le_gen (n k a m_cap : ℕ) (q : ℝ) {p p' C : ℝ}
    (hp0 : 0 ≤ p) (hp_le : p ≤ p') (hp'1 : p' < 1) (hC : 0 < C)
    (ha2 : 2 ≤ a) (i : ℕ) (hi : i = 1 ∨ i = 2) :
    let f : SimpleGraph (Fin n) → ℝ := fun G => (v3Rk n k a m_cap q G / v3RkPlus n k a m_cap q C G) ^ i
    |gnpExp n p' f - gnpExp n p f|
      ≤ (i : ℝ) * ((p' - p) / (1 - p)) *
          (Real.log (1 + v3RhoHat n k a m_cap a q) * v3Mu n p a * (a.choose 2 : ℝ)
            + Real.log (1 + v3RhoHat n k a m_cap (a - 1) q) * v3Mu n p (a - 1) * ((a - 1).choose 2 : ℝ)) := by
  intro f
  have h1mp_pos : 0 < 1 - p := by linarith only [hp_le, hp'1]
  set r := (p' - p) / (1 - p)
  have hr0 : 0 ≤ r := div_nonneg (by linarith only [hp_le]) h1mp_pos.le
  have hr1 : r ≤ 1 := by
    dsimp only [r]; rw [div_le_one h1mp_pos]; linarith only [hp'1]
  have hp'_eq : p' = p + r - p * r := by dsimp only [r]; field_simp [h1mp_pos.ne']; ring
  have hcouple : gnpExp n p' f = gnpExp n p (fun G => gnpExp n r (fun H => f (G ⊔ H))) := by
    conv_lhs => rw [hp'_eq]; exact gnpExp_sup_eq n p r f
  -- Pointwise: `0 ≤ f G - f (G ⊔ H) ≤ i * (log (R G) - log (R (G ⊔ H)))`!
  have hpt : ∀ G H : SimpleGraph (Fin n),
      0 ≤ f G - f (G ⊔ H) ∧
      f G - f (G ⊔ H) ≤ (i : ℝ) * (Real.log (v3Rk n k a m_cap q G) - Real.log (v3Rk n k a m_cap q (G ⊔ H))) := by
    intro G H
    have hRG_pos : 0 < v3Rk n k a m_cap q G := v3Rk_pos n k a m_cap q G
    have hRGH_pos : 0 < v3Rk n k a m_cap q (G ⊔ H) := v3Rk_pos n k a m_cap q (G ⊔ H)
    have hR_le : v3Rk n k a m_cap q (G ⊔ H) ≤ v3Rk n k a m_cap q G := v3Rk_antitone n k a m_cap q le_sup_left
    have hratio : ∀ G₀ : SimpleGraph (Fin n),
        v3Rk n k a m_cap q G₀ / v3RkPlus n k a m_cap q C G₀ = min 1 (v3Rk n k a m_cap q G₀ / C) := by
      intro G₀
      unfold v3RkPlus
      by_cases h : v3Rk n k a m_cap q G₀ ≤ C
      · rw [max_eq_right h, min_eq_right ((div_le_one hC).mpr h)]
      · push Not at h
        rw [max_eq_left h.le, div_self (v3Rk_pos n k a m_cap q G₀).ne', min_eq_left ((one_le_div hC).mpr h.le)]
    set x := v3Rk n k a m_cap q G / v3RkPlus n k a m_cap q C G
    set y := v3Rk n k a m_cap q (G ⊔ H) / v3RkPlus n k a m_cap q C (G ⊔ H)
    have hx_le1 : x ≤ 1 := by dsimp only [x]; rw [hratio G]; exact min_le_left _ _
    have hy_nn : 0 ≤ y := div_nonneg hRGH_pos.le (v3RkPlus_pos n k a m_cap q C (G ⊔ H)).le
    have hy_le_x : y ≤ x := by
      dsimp only [x, y]; rw [hratio G, hratio (G ⊔ H)]
      exact min_le_min_left 1 (div_le_div_of_nonneg_right hR_le hC.le)
    have hxy_log : x - y ≤ Real.log (v3Rk n k a m_cap q G) - Real.log (v3Rk n k a m_cap q (G ⊔ H)) := by
      -- Since `y / x ≥ R(G ⊔ H) / R(G)`, `x - y = x * (1 - y / x) ≤ 1 - R(G ⊔ H) / R(G) ≤ -log(R(G ⊔ H) / R(G))`!
      have h1 : x - y ≤ 1 - v3Rk n k a m_cap q (G ⊔ H) / v3Rk n k a m_cap q G := by
        dsimp only [x, y]; rw [hratio G, hratio (G ⊔ H)]
        by_cases hG_le : v3Rk n k a m_cap q G ≤ C
        · have hGH_le : v3Rk n k a m_cap q (G ⊔ H) ≤ C := hR_le.trans hG_le
          rw [min_eq_right ((div_le_one hC).mpr hG_le), min_eq_right ((div_le_one hC).mpr hGH_le)]
          have hsub : v3Rk n k a m_cap q G / C - v3Rk n k a m_cap q (G ⊔ H) / C
              = (v3Rk n k a m_cap q G / C) * (1 - v3Rk n k a m_cap q (G ⊔ H) / v3Rk n k a m_cap q G) := by
            field_simp [hC.ne', hRG_pos.ne']
          rw [hsub]
          exact mul_le_of_le_one_left (sub_nonneg.mpr ((div_le_one hRG_pos).mpr hR_le)) ((div_le_one hC).mpr hG_le)
        · push Not at hG_le
          rw [min_eq_left ((one_le_div hC).mpr hG_le.le)]
          by_cases hGH_le : v3Rk n k a m_cap q (G ⊔ H) ≤ C
          · rw [min_eq_right ((div_le_one hC).mpr hGH_le)]
            have : v3Rk n k a m_cap q (G ⊔ H) / v3Rk n k a m_cap q G ≤ v3Rk n k a m_cap q (G ⊔ H) / C :=
              div_le_div_of_nonneg_left hRGH_pos.le hC hG_le.le
            linarith only [this]
          · push Not at hGH_le
            rw [min_eq_left ((one_le_div hC).mpr hGH_le.le), sub_self]
            exact sub_nonneg.mpr ((div_le_one hRG_pos).mpr hR_le)
      have h2 := Real.log_le_sub_one_of_pos (div_pos hRGH_pos hRG_pos)
      rw [Real.log_div hRGH_pos.ne' hRG_pos.ne'] at h2
      linarith only [h1, h2]
    dsimp only [f]
    rcases hi with rfl | rfl
    · simp only [pow_one, Nat.cast_one, one_mul]
      exact ⟨by linarith only [hy_le_x], hxy_log⟩
    · simp only [Nat.cast_ofNat]
      refine ⟨by nlinarith only [hy_nn, hy_le_x], ?_⟩
      have hdiff : x ^ 2 - y ^ 2 = (x + y) * (x - y) := by ring
      have hsum_le2 : x + y ≤ 2 := by linarith only [hx_le1, hy_le_x]
      have hnn : 0 ≤ x - y := by linarith only [hy_le_x]
      nlinarith only [hdiff, hsum_le2, hnn, hxy_log]
  -- Bound `log(R G) - log(R (G ⊔ H)) ≤ ∑ W ∈ twoLayerLabels, 1_{W indep in G ∧ W not indep in H} * log(1 + ρ̂_{|W|})`!
  have hlog_le : ∀ G H : SimpleGraph (Fin n),
      Real.log (v3Rk n k a m_cap q G) - Real.log (v3Rk n k a m_cap q (G ⊔ H))
        ≤ ∑ W ∈ twoLayerLabels n a,
            if Disjoint (indepEdges W) G.edgeFinset ∧ ¬ Disjoint (indepEdges W) H.edgeFinset
            then Real.log (1 + v3RhoHat n k a m_cap W.card q) else 0 := by
    intro G H
    let D := (twoLayerLabels n a).filter (fun W => Disjoint (indepEdges W) G.edgeFinset ∧ ¬ Disjoint (indepEdges W) H.edgeFinset)
    have hsub : twoLayerLabelsOf a G ⊆ twoLayerLabelsOf a (G ⊔ H) ∪ D := by
      intro W hW
      have hm := Finset.mem_filter.mp hW
      by_cases hH : Disjoint (indepEdges W) H.edgeFinset
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm.1, ?_⟩)
        have h1 := (isIndepSet_iff_disjoint_edgeFinset H W).mpr hH
        intro u hu v hv huv
        rcases huv with h | h
        · exact hm.2 u hu v hv h
        · exact h1 u hu v hv h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm.1, (isIndepSet_iff_disjoint_edgeFinset G W).mp hm.2, hH⟩)
    have hRk_le : v3Rk n k a m_cap q G
        ≤ (∏ W ∈ D, (1 + v3RhoHat n k a m_cap W.card q)) * v3Rk n k a m_cap q (G ⊔ H) := by
      have h1 : v3Rk n k a m_cap q G ≤ v3RkFamily n k a m_cap q (twoLayerLabelsOf a (G ⊔ H) ∪ D) :=
        v3RkFamily_mono n k a m_cap q hsub
      have h2 := v3RkFamily_union_le_prod_rhoHat (n := n) (k := k) (a := a) (m_cap := m_cap) (q := q)
        (F := twoLayerLabelsOf a (G ⊔ H)) (D := D) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have h3 : ∏ W ∈ D \ twoLayerLabelsOf a (G ⊔ H), (1 + v3RhoHat n k a m_cap W.card q)
          ≤ ∏ W ∈ D, (1 + v3RhoHat n k a m_cap W.card q) :=
        prod_le_prod_subset_hist Finset.sdiff_subset fun W => by
          linarith only [v3RhoHat_nonneg n k a m_cap W.card q]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (v3Rk_pos n k a m_cap q (G ⊔ H)).le))
    have hlog := Real.log_le_log (v3Rk_pos n k a m_cap q G) hRk_le
    rw [Real.log_mul (Finset.prod_pos fun W _ => by linarith only [v3RhoHat_nonneg n k a m_cap W.card q]).ne'
      (v3Rk_pos n k a m_cap q (G ⊔ H)).ne', Real.log_prod fun W _ => (by linarith only [v3RhoHat_nonneg n k a m_cap W.card q] : 1 + v3RhoHat n k a m_cap W.card q ≠ 0)] at hlog
    rw [← Finset.sum_filter]
    linarith only [hlog]
  -- Take expectation over `(G, H)`:
  clear_value f
  have h1 : gnpExp n p f - gnpExp n p (fun G => gnpExp n r (fun H => f (G ⊔ H)))
      = gnpExp n p (fun G => gnpExp n r (fun H => f G - f (G ⊔ H))) := by
    have hin : ∀ G, gnpExp n r (fun H => f G - f (G ⊔ H)) = f G - gnpExp n r (fun H => f (G ⊔ H)) := by
      intro G
      have h2 := gnpExp_add (n := n) r (fun H => f G - f (G ⊔ H)) (fun H => f (G ⊔ H))
      simp only [sub_add_cancel] at h2
      rw [gnpExp_const] at h2
      linarith only [h2]
    simp_rw [hin]
    have h3 := gnpExp_add (n := n) p (fun G => f G - gnpExp n r (fun H => f (G ⊔ H)))
      (fun G => gnpExp n r (fun H => f (G ⊔ H)))
    simp only [sub_add_cancel] at h3
    have h4 : gnpExp n p f = gnpExp n p (fun G => f G) := rfl
    linarith only [h3, h4]
  have hp1' : p ≤ 1 := by linarith only [hp_le, hp'1]
  have hdiff_nn : 0 ≤ gnpExp n p f - gnpExp n p' f := by
    rw [hcouple, h1]
    exact gnpExp_nonneg hp0 hp1' fun G => gnpExp_nonneg hr0 hr1 fun H => (hpt G H).1
  rw [abs_sub_comm, abs_of_nonneg hdiff_nn, hcouple, h1]
  have hle_sum : gnpExp n p (fun G => gnpExp n r (fun H => f G - f (G ⊔ H)))
      ≤ (i : ℝ) * ∑ W ∈ twoLayerLabels n a,
          Real.log (1 + v3RhoHat n k a m_cap W.card q)
          * gnpProb n p (fun G => Disjoint (indepEdges W) G.edgeFinset)
          * gnpProb n r (fun H => ¬ Disjoint (indepEdges W) H.edgeFinset) := by
    have hid := gnpExp_gnpExp_sum_indicator p r (i : ℝ) (twoLayerLabels n a)
      (fun W => Real.log (1 + v3RhoHat n k a m_cap W.card q))
      (fun W G => Disjoint (indepEdges W) G.edgeFinset) (fun W H => ¬ Disjoint (indepEdges W) H.edgeFinset)
    rw [← hid]
    refine gnpExp_mono hp0 hp1' fun G => ?_
    refine gnpExp_mono hr0 hr1 fun H => ?_
    refine (hpt G H).2.trans (mul_le_mul_of_nonneg_left ((hlog_le G H).trans (le_of_eq ?_)) (Nat.cast_nonneg i))
    refine Finset.sum_congr rfl fun W _ => ?_
    congr
  refine hle_sum.trans ?_
  have hsum_bd := sum_labels_prob_le n a (p := p) (r := r) h1mp_pos.le hr0 hr1 ha2
    (fun u => Real.log (1 + v3RhoHat n k a m_cap u q))
    (fun u => Real.log_nonneg (by linarith only [v3RhoHat_nonneg n k a m_cap u q]))
  have hm := mul_le_mul_of_nonneg_left hsum_bd (Nat.cast_nonneg i)
  linarith only [hm, show (i : ℝ) * (r * (Real.log (1 + v3RhoHat n k a m_cap a q) * v3Mu n p a * (a.choose 2 : ℝ)
      + Real.log (1 + v3RhoHat n k a m_cap (a - 1) q) * v3Mu n p (a - 1) * ((a - 1).choose 2 : ℝ)))
    = (i : ℝ) * r * (Real.log (1 + v3RhoHat n k a m_cap a q) * v3Mu n p a * (a.choose 2 : ℝ)
      + Real.log (1 + v3RhoHat n k a m_cap (a - 1) q) * v3Mu n p (a - 1) * ((a - 1).choose 2 : ℝ)) by ring]

/-- **Monotone Coupling Perturbation Bound (`eq:v3-tl-q`):**
For `0 < p ≤ p' < 1`, `C > 0`, and `i ∈ {1, 2}`, shifting edge probability from `p` to `p'`
changes `E[(ℜ_k / ℜ^+)^i]` by at most
`i * ((p' - p) / (1 - p)) * ∑_{u ∈ {a, a - 1}} log(1 + ρ̂_u) * μ_u * C(u, 2)`. -/
theorem abs_gnpExp_ratio_pow_sub_le (n k a m_cap : ℕ) {p p' C : ℝ}
    (hp0 : 0 ≤ p) (hp_le : p ≤ p') (hp'1 : p' < 1) (hC : 0 < C)
    (ha2 : 2 ≤ a) (i : ℕ) (hi : i = 1 ∨ i = 2) :
    let q := v3q p
    let f : SimpleGraph (Fin n) → ℝ := fun G => (v3Rk n k a m_cap q G / v3RkPlus n k a m_cap q C G) ^ i
    |gnpExp n p' f - gnpExp n p f|
      ≤ (i : ℝ) * ((p' - p) / (1 - p)) *
          (Real.log (1 + v3RhoHat n k a m_cap a q) * v3Mu n p a * (a.choose 2 : ℝ)
            + Real.log (1 + v3RhoHat n k a m_cap (a - 1) q) * v3Mu n p (a - 1) * ((a - 1).choose 2 : ℝ)) := by
  exact abs_gnpExp_ratio_pow_sub_le_gen n k a m_cap (v3q p) hp0 hp_le hp'1 hC ha2 i hi

/-! ### Part 3: Gaussian Density Bounds for `tiltedPMF` & Rounded Histogram `twoLayerHist` -/

/-- Exact Stirling lower bound for all `m : ℕ`: `m * log m - m ≤ log(m!)` (with `0 * log 0 = 0`). -/
lemma nat_mul_log_sub_le_log_factorial (m : ℕ) :
    (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) ≤ Real.log (m.factorial : ℝ) := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have h1 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
      Real.pow_div_factorial_le_exp (m : ℝ) hm_pos.le m
    have h2 := Real.log_le_log (div_pos (pow_pos hm_pos m) (Nat.cast_pos.mpr (Nat.factorial_pos m))) h1
    rw [Real.log_div (pow_pos hm_pos m).ne' (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne',
      Real.log_pow, Real.log_exp] at h2
    linarith only [h2]

/-- Exact Stirling upper bound for all `m : ℕ`: `log(m!) ≤ m * log m - m + log(m + 1) + 1`. -/
lemma log_factorial_le_nat_mul_log_sub (m : ℕ) :
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + Real.log ((m : ℝ) + 1) + 1 := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have h := log_factorial_le_robbins hm1
    have h1 : 1 / (12 * (m : ℝ)) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hm_pos])
    have h2 : Real.log (2 * Real.pi) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h4 : (2.7 : ℝ) * 2.7 ≤ Real.exp 1 * Real.exp 1 :=
        mul_le_mul (by linarith only [Real.exp_one_gt_d9]) (by linarith only [Real.exp_one_gt_d9])
          (by norm_num) (Real.exp_pos _).le
      rw [h3]; linarith only [h4, Real.pi_lt_d2]
    have h5 : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_le_log (by linarith only [hm_pos]) (by linarith only)
    have h6 : Real.log 2 ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by linarith only [hm_pos])
    linarith only [h, h1, h2, h5, h6, Real.log_two_gt_d9]

/-- Sharp Stirling lower bound for `1 ≤ i`: `i * log i - i + log(2 * π * i) / 2 ≤ log(i!)`. -/
lemma log_factorial_ge_stirling {i : ℕ} (hi : 1 ≤ i) :
    (i : ℝ) * Real.log (i : ℝ) - (i : ℝ) + Real.log (2 * Real.pi * (i : ℝ)) / 2
      ≤ Real.log (i.factorial : ℝ) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hst := Stirling.le_factorial_stirling i
  have hpos_l : 0 < Real.sqrt (2 * Real.pi * (i : ℝ)) * ((i : ℝ) / Real.exp 1) ^ i := by positivity
  have hlog := Real.log_le_log hpos_l hst
  rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (pow_pos (by positivity) i).ne',
    Real.log_sqrt (by positivity), Real.log_pow, Real.log_div hi_pos.ne' (Real.exp_pos 1).ne',
    Real.log_exp] at hlog
  linarith only [hlog]

/-- **Sharp Gaussian Upper Bound & Center Lower Bound on `tiltedPMF A₀ ν* q`:**
Under `tiltedSaddle_logNu_and_Z_asymp` hypotheses, for `ν = v3SaddleNu A₀ q s` and `H = 1 / q`:
1. For ALL `i ≤ A₀`: `tiltedPMF A₀ ν q i ≤ (s + 1) * Real.exp (-q * (i - s)^2 / 4 + 12)`,
2. For ALL `i ≤ A₀` with `s / 2 ≤ i`: `tiltedPMF A₀ ν q i ≤ (1 / Real.sqrt H) * Real.exp (-q * (i - s)^2 / 4 + 12)`,
3. For ALL `i ≤ A₀` with `|i - s| ≤ 2`: `Real.exp (-12) / Real.sqrt (2 * Real.pi * H) ≤ tiltedPMF A₀ ν q i`. -/
theorem tiltedPMF_gaussian_upper_and_center_lower {A₀ : ℕ} {q s : ℝ}
    (hA : 1 ≤ A₀) (hq0 : 0 < q) (hq1 : q ≤ 1 / (10 : ℝ) ^ 24)
    (hs_lo : 200 * (1 / q) ≤ s) (hH32 : (1 / q) ^ (3 / 2 : ℝ) ≤ s)
    (hA_lo : s + 1 / q ≤ (A₀ : ℝ)) (hA_hi : (A₀ : ℝ) ≤ s + 3 * (1 / q)) :
    let H := 1 / q
    let ν := v3SaddleNu A₀ q s
    (∀ i ≤ A₀, tiltedPMF A₀ ν q i ≤ (s + 1) * Real.exp (-q * ((i : ℝ) - s) ^ 2 / 4 + 12)) ∧
    (∀ i ≤ A₀, s / 2 ≤ (i : ℝ) →
      tiltedPMF A₀ ν q i ≤ (1 / Real.sqrt H) * Real.exp (-q * ((i : ℝ) - s) ^ 2 / 4 + 12)) ∧
    (∀ i ≤ A₀, |(i : ℝ) - s| ≤ 2 →
      Real.exp (-12) / Real.sqrt (2 * Real.pi * H) ≤ tiltedPMF A₀ ν q i) := by
  intro H ν
  have hH_pos : 0 < H := by dsimp only [H]; positivity
  have hH_ge24 : (10 : ℝ) ^ 24 ≤ H := by dsimp only [H]; rw [le_div_iff₀ hq0]; nlinarith only [hq1, hq0]
  have hq14 : q ≤ 1 / (10 : ℝ) ^ 14 := by
    have : (1 / (10 : ℝ) ^ 24 : ℝ) ≤ 1 / (10 : ℝ) ^ 14 := by norm_num
    linarith only [hq1, this]
  have hasymp := tiltedSaddle_logNu_and_Z_asymp hA hq0 hq14 hs_lo hH32 hA_lo hA_hi
  have hs_pos : 0 < s := by linarith only [hs_lo, hH_pos]
  have hs_lt_A : s < (A₀ : ℝ) := by linarith only [hA_lo, hH_pos]
  have hν_pos : 0 < ν := (v3SaddleNu_spec hA q hs_pos hs_lt_A).1
  have hZ_pos : 0 < tiltedZ A₀ ν q := tiltedZ_pos A₀ hν_pos q
  have hsqH_ge12 : (10 : ℝ) ^ 12 ≤ Real.sqrt H := by
    rw [Real.le_sqrt (by positivity) hH_pos.le]; linarith only [hH_ge24]
  have hZ_err : (10 : ℝ) ^ 10 * (1 / Real.sqrt H + H / s) ≤ 1 / 4 := by
    have h1 : 1 / Real.sqrt H ≤ 1 / (10 : ℝ) ^ 12 := one_div_le_one_div_of_le (by positivity) hsqH_ge12
    have h2 : H / s ≤ 1 / (10 : ℝ) ^ 12 := by
      have hH32' : H * Real.sqrt H ≤ s := by
        have : H ^ (3 / 2 : ℝ) = H * Real.sqrt H := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hH_pos, Real.rpow_one, Real.sqrt_eq_rpow]
        linarith only [hH32, this]
      rw [div_le_div_iff₀ hs_pos (by positivity)]
      nlinarith only [hH32', hsqH_ge12, hH_pos]
    linarith only [h1, h2]
  have hlogNu_err : |Real.log ν - (Real.log s + q * s - q / 2)| ≤ q / 4 := by
    have h1 := hasymp.2.1
    have h2 : (10 : ℝ) ^ 10 * (q / Real.sqrt H + q * H / s) = q * ((10 : ℝ) ^ 10 * (1 / Real.sqrt H + H / s)) := by ring
    nlinarith only [h1, h2, hZ_err, hq0]
  have hlogZ_err := hasymp.2.2
  have hlog_pi_eq : ∀ i ≤ A₀, Real.log (tiltedPMF A₀ ν q i)
      = (i : ℝ) * Real.log ν - Real.log (i.factorial : ℝ) - q * ((i : ℝ) * ((i : ℝ) - 1) / 2)
        - Real.log (tiltedZ A₀ ν q) := by
    intro i hiA
    unfold tiltedPMF
    rw [ite_eq_left hiA]
    rw [Real.log_div (tiltedWeight_pos hν_pos q i).ne' hZ_pos.ne', log_tiltedWeight hν_pos q i, choose_two_cast]
  have hpmf_pos : ∀ i ≤ A₀, 0 < tiltedPMF A₀ ν q i := by
    intro i hiA
    unfold tiltedPMF
    rw [ite_eq_left hiA]
    exact div_pos (tiltedWeight_pos hν_pos q i) hZ_pos
  have hkl_nn : ∀ i : ℕ, 0 ≤ (i : ℝ) * Real.log (i : ℝ) - (i : ℝ) - (s * Real.log s - s) - ((i : ℝ) - s) * Real.log s := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0; simp; linarith only [hs_pos]
    · have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hs_pos hi_pos)
      rw [Real.log_div hs_pos.ne' hi_pos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hi_pos.le
      have h3 : (i : ℝ) * (s / (i : ℝ) - 1) = s - (i : ℝ) := by field_simp [hi_pos.ne']
      linarith only [h2, h3]
  have hν_quad : ∀ i : ℕ, ((i : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2))
      ≤ q * ((i : ℝ) - s) ^ 2 / 4 + 1 := by
    intro i
    have h1 : ((i : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2))
        ≤ |(i : ℝ) - s| * (q / 4) := by
      calc _ ≤ |(i : ℝ) - s| * |Real.log ν - (Real.log s + q * s - q / 2)| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ |(i : ℝ) - s| * (q / 4) := mul_le_mul_of_nonneg_left hlogNu_err (abs_nonneg _)
    have h2 : |(i : ℝ) - s| ≤ ((i : ℝ) - s) ^ 2 + 1 := by
      have := sq_nonneg (|(i : ℝ) - s| - 1 / 2)
      linarith only [this, sq_abs ((i : ℝ) - s), abs_nonneg ((i : ℝ) - s)]
    have hq4 : q / 4 ≤ 1 := by linarith only [hq1]
    nlinarith only [h1, h2, hq0, hq4]
  have hquad_id : ∀ i : ℕ, ((i : ℝ) - s) * (q * s - q / 2) - q * ((i : ℝ) * ((i : ℝ) - 1) / 2) + q * s * (s - 1) / 2
      = -q * ((i : ℝ) - s) ^ 2 / 2 := fun i => by ring
  refine ⟨?_, ?_, ?_⟩
  · intro i hiA
    have hpi_pos := hpmf_pos i hiA
    rw [← Real.exp_log hpi_pos]
    have hlog_s1 : Real.log (2 * Real.pi * s) / 2 - Real.log (2 * Real.pi * H) / 2 ≤ Real.log (s + 1) := by
      have h1 : 2 * Real.pi * s / (2 * Real.pi * H) ≤ (s + 1) ^ 2 := by
        have hH1 : (1 : ℝ) ≤ H := by linarith only [hH_ge24]
        have hrew : 2 * Real.pi * s / (2 * Real.pi * H) = s / H := by field_simp [Real.pi_pos.ne', hH_pos.ne']
        rw [hrew]
        have hsH : s / H ≤ s := div_le_self hs_pos.le hH1
        nlinarith only [hsH, hs_pos]
      have h2 := Real.log_le_log (div_pos (by positivity) (by positivity)) h1
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at h2
      push_cast at h2; linarith only [h2]
    have hlog_bd : Real.log (tiltedPMF A₀ ν q i) ≤ Real.log (s + 1) + (-q * ((i : ℝ) - s) ^ 2 / 4 + 12) := by
      rw [hlog_pi_eq i hiA]
      linarith only [nat_mul_log_sub_le_log_factorial i, hkl_nn i, (abs_le.mp hlogZ_err).1, hZ_err,
        hν_quad i, hquad_id i, hlog_s1]
    calc Real.exp (Real.log (tiltedPMF A₀ ν q i))
        ≤ Real.exp (Real.log (s + 1) + (-q * ((i : ℝ) - s) ^ 2 / 4 + 12)) := Real.exp_le_exp.mpr hlog_bd
      _ = (s + 1) * Real.exp (-q * ((i : ℝ) - s) ^ 2 / 4 + 12) := by rw [Real.exp_add, Real.exp_log (by linarith only [hs_pos])]
  · intro i hiA hi_half
    have hpi_pos := hpmf_pos i hiA
    have hi1 : 1 ≤ i := by
      have : (1 : ℝ) ≤ (i : ℝ) := by linarith only [hi_half, hs_lo, hH_ge24]
      exact_mod_cast this
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
    rw [← Real.exp_log hpi_pos]
    have hlog_si : Real.log (2 * Real.pi * s) / 2 - Real.log (2 * Real.pi * (i : ℝ)) / 2 ≤ 1 := by
      have h1 : 2 * Real.pi * s / (2 * Real.pi * (i : ℝ)) ≤ 2 := by
        rw [show 2 * Real.pi * s / (2 * Real.pi * (i : ℝ)) = s / (i : ℝ) by field_simp [Real.pi_pos.ne', hi_pos.ne']]
        rw [div_le_iff₀ hi_pos]; linarith only [hi_half]
      have h2 := Real.log_le_log (div_pos (by positivity) (by positivity)) h1
      rw [Real.log_div (by positivity) (by positivity)] at h2
      have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [h2, hlog2]
    have hlog_2piH : -Real.log (2 * Real.pi * H) / 2 ≤ -Real.log (Real.sqrt H) := by
      rw [Real.log_sqrt hH_pos.le, Real.log_mul (by positivity) hH_pos.ne']
      have h2pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith only [Real.pi_gt_three])
      linarith only [h2pi]
    have hlog_bd : Real.log (tiltedPMF A₀ ν q i) ≤ -Real.log (Real.sqrt H) + (-q * ((i : ℝ) - s) ^ 2 / 4 + 12) := by
      rw [hlog_pi_eq i hiA]
      linarith only [log_factorial_ge_stirling hi1, hkl_nn i, (abs_le.mp hlogZ_err).1, hZ_err,
        hν_quad i, hquad_id i, hlog_si, hlog_2piH]
    calc Real.exp (Real.log (tiltedPMF A₀ ν q i))
        ≤ Real.exp (-Real.log (Real.sqrt H) + (-q * ((i : ℝ) - s) ^ 2 / 4 + 12)) := Real.exp_le_exp.mpr hlog_bd
      _ = (1 / Real.sqrt H) * Real.exp (-q * ((i : ℝ) - s) ^ 2 / 4 + 12) := by
          rw [Real.exp_add, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr hH_pos), one_div]
  · intro i hiA hdist
    have hpi_pos := hpmf_pos i hiA
    have hi1 : 1 ≤ i := by
      have : (1 : ℝ) ≤ (i : ℝ) := by linarith only [(abs_le.mp hdist).1, hs_lo, hH_ge24]
      exact_mod_cast this
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
    rw [← Real.exp_log hpi_pos]
    have hrob := log_factorial_le_robbins hi1
    have hν_term : -1 ≤ ((i : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2)) := by
      have h1 : |((i : ℝ) - s) * (Real.log ν - (Real.log s + q * s - q / 2))| ≤ 1 := by
        rw [abs_mul]
        calc |(i : ℝ) - s| * |Real.log ν - (Real.log s + q * s - q / 2)|
            ≤ 2 * (q / 4) := mul_le_mul hdist hlogNu_err (abs_nonneg _) (by norm_num)
          _ ≤ 1 := by linarith only [hq1]
      exact (abs_le.mp h1).1
    have hkl_hi : (i : ℝ) * Real.log (i : ℝ) - (i : ℝ) - (s * Real.log s - s) - ((i : ℝ) - s) * Real.log s ≤ 1 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hi_pos hs_pos)
      rw [Real.log_div hi_pos.ne' hs_pos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hi_pos.le
      have h3 : (i : ℝ) * ((i : ℝ) / s - 1) - ((i : ℝ) - s) = ((i : ℝ) - s) ^ 2 / s := by field_simp [hs_pos.ne']
      have hsq : ((i : ℝ) - s) ^ 2 ≤ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hdist 2; rw [sq_abs] at this; linarith only [this]
      have h4 : ((i : ℝ) - s) ^ 2 / s ≤ 1 := by rw [div_le_one hs_pos]; linarith only [hsq, hs_lo, hH_ge24]
      linarith only [h2, h3, h4]
    have hquad_lo : -1 ≤ -q * ((i : ℝ) - s) ^ 2 / 2 := by
      have hsq : ((i : ℝ) - s) ^ 2 ≤ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hdist 2; rw [sq_abs] at this; linarith only [this]
      have hq4 : q * 4 ≤ 2 := by linarith only [hq1]
      nlinarith only [hsq, hq0, hq4]
    have hlog_is : Real.log (i : ℝ) / 2 + Real.log (2 * Real.pi) / 2 - Real.log (2 * Real.pi * s) / 2 ≤ 1 := by
      rw [Real.log_mul (by positivity) hs_pos.ne']
      have h1 : (i : ℝ) ≤ 2 * s := by linarith only [(abs_le.mp hdist).2, hs_lo, hH_ge24]
      have h2 := Real.log_le_log hi_pos h1
      rw [Real.log_mul (by norm_num) hs_pos.ne'] at h2
      have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [h2, hlog2]
    have h12i : 1 / (12 * (i : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hi_pos, (abs_le.mp hdist).1, hs_lo, hH_ge24]
    have hlog_lo : -12 - Real.log (Real.sqrt (2 * Real.pi * H)) ≤ Real.log (tiltedPMF A₀ ν q i) := by
      rw [Real.log_sqrt (by positivity), hlog_pi_eq i hiA]
      linarith only [hrob, hkl_hi, (abs_le.mp hlogZ_err).2, hZ_err, hν_term, hquad_id i, hquad_lo, hlog_is, h12i]
    calc Real.exp (-12) / Real.sqrt (2 * Real.pi * H)
        = Real.exp (-12 - Real.log (Real.sqrt (2 * Real.pi * H))) := by
          rw [Real.exp_sub, Real.exp_log (Real.sqrt_pos.mpr (by positivity))]
      _ ≤ Real.exp (Real.log (tiltedPMF A₀ ν q i)) := Real.exp_le_exp.mpr hlog_lo

/-- Lower cutoff `i_lo` of the rounded histogram band `[i_lo, a - 2]`. -/
noncomputable def v3TwoLayerILo (n k : ℕ) (p : ℝ) : ℕ :=
  Nat.floor ((n : ℝ) / (k : ℝ) - 10 * Real.sqrt (v3H p * v3L n))

/-- Upper-envelope histogram `m̄` (`𝒮`-independent, regular, dominating every `twoLayerHist 𝒮`). -/
noncomputable def upperEnvelopeHist (n k : ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  let a := v3ACut n p
  let q := v3q p
  let s := (n : ℝ) / (k : ℝ)
  let c₀ := Nat.floor s
  if i = c₀ ∨ i = c₀ + 1 then 2 * (k : ℝ) * v3PiExtrap (a - 2) q s i + (v3L n) ^ 5
  else if i ≤ a - 2 then 2 * (k : ℝ) * v3PiExtrap (a - 2) q s i
  else 0

/-- Total monochromatic pair count `F(m) = ∑_{i ≤ a - 2} m_i * C(i, 2)` of a histogram `m`. -/
def histPairCount (a : ℕ) (m : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range (a - 1), m i * i.choose 2

/-- Extra scalar facts for the rounded histograms: `L = log n`, `H = 1 / q`, `s = n / k`, cut `a`,
lower band end `ilo`, `c₀ = ⌊s⌋` and matching cap `mcap = ⌊n e^{-H}⌋`. -/
structure HiFacts (n k : ℕ) (L H q s : ℝ) (a ilo c₀ mcap : ℕ) : Prop where
  hL36 : (10 : ℝ) ^ 36 ≤ L
  hL_pos : 0 < L
  hH24 : (10 : ℝ) ^ 24 ≤ H
  hH_pos : 0 < H
  hH_hi : H ≤ L / 2
  hq_pos : 0 < q
  hq_eq : q = 1 / H
  hq24 : q ≤ 1 / (10 : ℝ) ^ 24
  hE : L ^ 100 * Real.exp (-H) ≤ 1
  hn_pos : (0 : ℝ) < (n : ℝ)
  hn38 : L ^ 38 ≤ (n : ℝ)
  hLn : Real.exp L = (n : ℝ)
  hk_pos : (0 : ℝ) < (k : ℝ)
  hk_le_n : (k : ℝ) ≤ (n : ℝ)
  hnk : (n : ℝ) = (k : ℝ) * s
  hHL : (10 : ℝ) ^ 24 * L ≤ H * L
  hHL' : (10 : ℝ) ^ 36 * H ≤ H * L
  hs_lo : (18 / 10 : ℝ) * (H * L) ≤ s
  hs_hi : s ≤ 2 * (H * L) + 1
  hs_le : s ≤ 2 * L ^ 2
  ha10 : 10 ≤ a
  ha_c : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2
  ha_lo : s + 2 * H - 5 ≤ (a : ℝ)
  ha_hi : (a : ℝ) ≤ s + 2 * H + 5
  ha_le : (a : ℝ) ≤ 4 * L ^ 2
  hR_ge : H ≤ Real.sqrt (H * L)
  hR_le : Real.sqrt (H * L) ≤ H * L / (10 : ℝ) ^ 20
  hR_sq : Real.sqrt (H * L) ^ 2 = H * L
  hilo_lo : s - 10 * Real.sqrt (H * L) - 1 < (ilo : ℝ)
  hilo_hi : (ilo : ℝ) ≤ s - 10 * Real.sqrt (H * L)
  hc_lo : s - 1 < (c₀ : ℝ)
  hc_hi : (c₀ : ℝ) ≤ s
  hilo_c : ilo ≤ c₀
  hc_a : c₀ + 1 ≤ a - 2
  hilo99 : (99 / 100 : ℝ) * s ≤ (ilo : ℝ)
  hm_hi : (mcap : ℝ) ≤ (n : ℝ) * Real.exp (-H)
  hm_lo : (n : ℝ) * Real.exp (-H) - 1 ≤ (mcap : ℝ)
  hm1 : (1 : ℝ) ≤ (mcap : ℝ)

set_option maxHeartbeats 800000 in
/-- The standing hypotheses give all scalar facts of `HiFacts`. -/
lemma hiFacts_of {n k : ℕ} {p : ℝ}
    (hL : (10 : ℝ) ^ 36 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 24 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2) :
    HiFacts n k (v3L n) (v3H p) (v3q p) ((n : ℝ) / (k : ℝ)) (v3ACut n p) (v3TwoLayerILo n k p)
      (Nat.floor ((n : ℝ) / (k : ℝ))) (v3TwoLayerMCap n p) := by
  have F := ovFacts_of (q' := v3q p) hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band
    (by rw [sub_self, abs_zero]; exact div_nonneg (pow_nonneg (by linarith only [hL]) _) (Nat.cast_nonneg _))
  have hH24 : (10 : ℝ) ^ 24 ≤ v3H p := le_trans (le_max_left _ _) hH_lo
  have hH_geL : 100 * Real.log (v3L n) ≤ v3H p := le_trans (le_max_right _ _) hH_lo
  have hloc := v3ACut_location_bounds (by linarith only [hL]) hp0 hp1 hH_geL (by linarith only [hH_hi, hL]) hL_n
  have ha_lo := hloc.1.1
  clear hloc
  have hs_bds := v3S0_and_v3D_bounds (by linarith only [hL]) hp0 hp1 hH_geL (by linarith only [hH_hi, hL])
  have hs1 := hs_bds.1
  have hs2 := hs_bds.2.1
  clear hs_bds
  have hilo_def : v3TwoLayerILo n k p = Nat.floor ((n : ℝ) / (k : ℝ) - 10 * Real.sqrt (v3H p * v3L n)) := rfl
  have hm_def : v3TwoLayerMCap n p = Nat.floor ((n : ℝ) * Real.exp (-v3H p)) := rfl
  have hnk : (n : ℝ) = (k : ℝ) * ((n : ℝ) / (k : ℝ)) := by
    have := F.hk_pos.ne'
    field_simp
  obtain ⟨-, hL6, hL_pos, -, -, hH_pos, -, hq_pos, hq_eq, -, -, hn_pos, -, hLn,
    hk_pos, hk_le_n, hn_ge_L38, hlogL_pos, hlogL_tiny, hs₀_pos, hs₀_lo, hs₀_leL2, -, -, -,
    ha_hi, ha_le4L2, ha_ge16, hs_lo, hs_hi, hs_ge_half, hs_pos, -, -, -, -, -, -, -, -⟩ := F
  generalize hsd : (n : ℝ) / (k : ℝ) = s at *
  generalize v3TwoLayerILo n k p = ilo at *
  generalize v3TwoLayerMCap n p = mcap at *
  generalize v3S0 n p = s₀ at *
  generalize v3H p = H at *
  generalize v3L n = L at *
  generalize v3ACut n p = a at *
  generalize v3q p = q at *
  have hHLp : 0 < H * L := mul_pos hH_pos hL_pos
  have hHL : (10 : ℝ) ^ 24 * L ≤ H * L := mul_le_mul_of_nonneg_right hH24 hL_pos.le
  have hHL' : (10 : ℝ) ^ 36 * H ≤ H * L := by
    rw [mul_comm H L]; exact mul_le_mul_of_nonneg_right hL hH_pos.le
  have hs18 : (18 / 10 : ℝ) * (H * L) ≤ s := by
    have := mul_le_mul_of_nonneg_left hlogL_tiny hH_pos.le
    linarith only [this, hs1, hs_lo, hHL, hL, hHLp]
  have hLL : (10 : ℝ) ^ 36 * L ≤ L ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hL hL_pos.le
  have hR_ge : H ≤ Real.sqrt (H * L) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith only [hH_hi, hL_pos]) hH_pos.le
  have hR_le : Real.sqrt (H * L) ≤ H * L / (10 : ℝ) ^ 20 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : (10 : ℝ) ^ 40 ≤ H * L := by linarith only [hHL, hL]
    have h2 := mul_le_mul_of_nonneg_right h1 hHLp.le
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith only [h2]
  have hR0 := Real.sqrt_nonneg (H * L)
  have hR_sq := Real.sq_sqrt hHLp.le
  generalize hR_def : Real.sqrt (H * L) = R at *
  have hfl0 : 0 ≤ s - 10 * R := by linarith only [hR_le, hs18, hHLp]
  have hilo_hi : (ilo : ℝ) ≤ s - 10 * R := by rw [hilo_def]; exact Nat.floor_le hfl0
  have hilo_lo : s - 10 * R - 1 < (ilo : ℝ) := by
    rw [hilo_def]; linarith only [Nat.lt_floor_add_one (s - 10 * R)]
  have hc_hi := Nat.floor_le hs_pos.le
  have hc_lo := Nat.lt_floor_add_one s
  have ha_c : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ a)]; norm_num
  have hc_a : Nat.floor s + 1 ≤ a - 2 := by
    have : ((Nat.floor s + 1 : ℕ) : ℝ) ≤ ((a - 2 : ℕ) : ℝ) := by
      rw [ha_c]; push_cast; linarith only [hc_hi, ha_lo, hs_hi, hH24]
    exact_mod_cast this
  have hE : L ^ 100 * Real.exp (-H) ≤ 1 := by
    have h2 : ((100 : ℕ) : ℝ) * Real.log L ≤ H := by push_cast; exact hH_geL
    calc L ^ 100 * Real.exp (-H) = Real.exp (((100 : ℕ) : ℝ) * Real.log L - H) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_natCast_mul, Real.exp_log hL_pos]
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [h2])
  have hm_hi : (mcap : ℝ) ≤ (n : ℝ) * Real.exp (-H) := by
    rw [hm_def]; exact Nat.floor_le (by positivity)
  have hm_lo : (n : ℝ) * Real.exp (-H) - 1 ≤ (mcap : ℝ) := by
    rw [hm_def]; linarith only [Nat.lt_floor_add_one ((n : ℝ) * Real.exp (-H))]
  have hge2 : (2 : ℝ) ≤ (n : ℝ) * Real.exp (-H) := by
    rw [← hLn, ← Real.exp_add]
    linarith only [Real.add_one_le_exp (L + -H), hH_hi, hL]
  subst hR_def
  exact {
    hL36 := hL, hL_pos := hL_pos, hH24 := hH24, hH_pos := hH_pos, hH_hi := hH_hi, hq_pos := hq_pos
    hq_eq := hq_eq, hq24 := by rw [hq_eq]; exact one_div_le_one_div_of_le (by positivity) hH24
    hE := hE, hn_pos := hn_pos, hn38 := hn_ge_L38, hLn := hLn, hk_pos := hk_pos, hk_le_n := hk_le_n
    hnk := hnk, hHL := hHL, hHL' := hHL', hs_lo := hs18
    hs_hi := by linarith only [hs2, hs_hi]
    hs_le := by linarith only [hs_hi, hs₀_leL2, hLL, hL]
    ha10 := by omega
    ha_c := ha_c, ha_lo := by linarith only [ha_lo, hs_hi], ha_hi := by linarith only [ha_hi, hs_lo]
    ha_le := ha_le4L2, hR_ge := hR_ge, hR_le := hR_le, hR_sq := hR_sq, hilo_lo := hilo_lo
    hilo_hi := hilo_hi, hc_lo := by linarith only [hc_lo], hc_hi := hc_hi
    hilo_c := by rw [hilo_def]; exact Nat.floor_mono (by linarith only [hR0])
    hc_a := hc_a
    hilo99 := by linarith only [hilo_lo, hR_le, hs18, hHL, hL]
    hm_hi := hm_hi, hm_lo := hm_lo, hm1 := by linarith only [hge2, hm_lo] }

/-- Facts for a residual pair `(v, l) = (n - y, k - r)` after removing `r ≤ mcap` labels covering
`y ≤ a r` vertices; `S = v / l` and `π`, `π₀` are the tilted weights at `S` and at `s = n / k`. -/
structure MatchFacts (n k : ℕ) (L H q s S : ℝ) (a mcap r v l : ℕ) (π π₀ : ℕ → ℝ) : Prop where
  hr : r ≤ mcap
  hl_cast : (l : ℝ) = (k : ℝ) - (r : ℝ)
  hl_ge : (k : ℝ) / 2 ≤ (l : ℝ)
  hl_le : (l : ℝ) ≤ (k : ℝ)
  hl_lo : L ^ 36 / 4 ≤ (l : ℝ)
  hv_ge : (n : ℝ) * (1 - L ^ (-(3 : ℝ))) ≤ (v : ℝ)
  hv_le : (v : ℝ) ≤ (n : ℝ)
  hS_eq : S = (v : ℝ) / (l : ℝ)
  hd0 : |S - s| ≤ L ^ 5 * Real.exp (-H)
  hd_lo : s - 1 / 100 ≤ S
  hd_hi : S ≤ s + 1 / 100
  hπ_pos : ∀ i, 0 < π i
  hsum : ∑ i ∈ Finset.range ((a - 2) + 1), π i = 1
  hmean : ∑ i ∈ Finset.range ((a - 2) + 1), (i : ℝ) * π i = S
  hdom : ∀ i ≤ a, (l : ℝ) * π i ≤ 2 * (k : ℝ) * π₀ i
  hgauss1 : ∀ i ≤ a - 2, π i ≤ (S + 1) * Real.exp (-q * ((i : ℝ) - S) ^ 2 / 4 + 12)
  hgauss2 : ∀ i ≤ a - 2, S / 2 ≤ (i : ℝ) →
    π i ≤ (1 / Real.sqrt H) * Real.exp (-q * ((i : ℝ) - S) ^ 2 / 4 + 12)
  hgauss3 : ∀ i ≤ a - 2, |(i : ℝ) - S| ≤ 2 → Real.exp (-12) / Real.sqrt (2 * Real.pi * H) ≤ π i

/-- `L^j e^{-H}` is tiny for small `j`. -/
lemma HiFacts.powE {n k : ℕ} {L H q s : ℝ} {a ilo c₀ mcap : ℕ} (F : HiFacts n k L H q s a ilo c₀ mcap)
    {j : ℕ} (hj : j ≤ 98) : L ^ j * Real.exp (-H) ≤ 1 / L ^ 2 := by
  have hL_pos := F.hL_pos
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ F.hE
  have h1 : L ^ (j + 2) ≤ L ^ 100 := pow_le_pow_right₀ (by linarith only [F.hL36]) (by omega)
  have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-H)).le
  rw [pow_add] at this
  linarith only [this]

lemma HiFacts.sqrtH {n k : ℕ} {L H q s : ℝ} {a ilo c₀ mcap : ℕ} (F : HiFacts n k L H q s a ilo c₀ mcap) :
    (10 : ℝ) ^ 12 ≤ Real.sqrt H ∧ Real.sqrt H * Real.sqrt H = H := by
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.mul_self_sqrt F.hH_pos.le⟩
  linarith only [F.hH24]

lemma HiFacts.invL {n k : ℕ} {L H q s : ℝ} {a ilo c₀ mcap : ℕ} (F : HiFacts n k L H q s a ilo c₀ mcap) :
    1 / L ^ 2 ≤ 1 / (10 : ℝ) ^ 36 := by
  refine one_div_le_one_div_of_le (by positivity) (F.hL36.trans ?_)
  exact le_self_pow₀ (by linarith only [F.hL36]) (by omega)

set_option maxHeartbeats 800000 in
/-- All residual pairs `(n - y, k - r)` with `r ≤ mcap`, `y ≤ a r` satisfy `MatchFacts`. -/
lemma matchFacts_of {n k r y : ℕ} {p : ℝ}
    (hL : (10 : ℝ) ^ 36 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 24 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    (hr : r ≤ v3TwoLayerMCap n p) (hy : y ≤ v3ACut n p * r) :
    MatchFacts n k (v3L n) (v3H p) (v3q p) ((n : ℝ) / (k : ℝ)) (((n - y : ℕ) : ℝ) / ((k - r : ℕ) : ℝ))
      (v3ACut n p) (v3TwoLayerMCap n p) r (n - y) (k - r)
      (v3PiExtrap (v3ACut n p - 2) (v3q p) (((n - y : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)))
      (v3PiExtrap (v3ACut n p - 2) (v3q p) ((n : ℝ) / (k : ℝ))) := by
  have F := hiFacts_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band
  have hH_lo8 : max (10 ^ 8 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p :=
    le_trans (max_le_max (by norm_num) le_rfl) hH_lo
  have hins := v3_twoLayer_insertion_identity (by linarith only [hL]) hp0 hp1 hH_lo8 hH_hi hL_n hk1 hk_band
    hr hy (Or.inl rfl)
  have hins1 := hins.1
  have hins2 := hins.2.1
  have hins4 := hins.2.2.2
  clear hins
  have h5 := F.powE (j := 5) (by omega)
  have h4 := F.powE (j := 4) (by omega)
  have hinv := F.invL
  have hL_pos := F.hL_pos
  have hn_pos := F.hn_pos
  have hk_pos := F.hk_pos
  have hH_pos := F.hH_pos
  have hd := abs_le.mp hins2
  have hd_lo : (n : ℝ) / (k : ℝ) - 1 / 100 ≤ ((n - y : ℕ) : ℝ) / ((k - r : ℕ) : ℝ) := by
    linarith only [hd.1, h5, hinv]
  have hd_hi : ((n - y : ℕ) : ℝ) / ((k - r : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 / 100 := by
    linarith only [hd.2, h5, hinv]
  have hr2 : (r : ℝ) ≤ (k : ℝ) / 2 := by
    have h1 : (r : ℝ) ≤ (n : ℝ) * Real.exp (-v3H p) := le_trans (by exact_mod_cast hr) F.hm_hi
    have h2 : (n : ℝ) ≤ (k : ℝ) * (2 * (v3L n) ^ 2) := by
      have := mul_le_mul_of_nonneg_left F.hs_le hk_pos.le
      linarith only [this, F.hnk]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-v3H p)).le
    have h6 : (v3L n) ^ 2 * Real.exp (-v3H p) ≤ 1 / 4 := by
      linarith only [F.powE (j := 2) (by omega), hinv]
    have h7 := mul_le_mul_of_nonneg_left h6 hk_pos.le
    linarith only [h1, h3, h7]
  have hrk : r ≤ k := by
    have : (r : ℝ) ≤ (k : ℝ) := by linarith only [hr2, hk_pos]
    exact_mod_cast this
  have hl_cast : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk
  have hl_ge : (k : ℝ) / 2 ≤ ((k - r : ℕ) : ℝ) := by linarith only [hl_cast, hr2]
  have hl_lo : (v3L n) ^ 36 / 4 ≤ ((k - r : ℕ) : ℝ) := by
    have h2 : (v3L n) ^ 36 * (v3L n) ^ 2 ≤ 2 * (k : ℝ) * (v3L n) ^ 2 := by
      have := mul_le_mul_of_nonneg_left F.hs_le hk_pos.le
      linarith only [this, F.hnk, F.hn38]
    have h3 := le_of_mul_le_mul_right h2 (by positivity)
    linarith only [h3, hl_ge]
  have ha10 := F.ha10
  have hsqle : Real.sqrt (v3H p) ≤ v3L n := by
    refine Real.sqrt_le_iff.mpr ⟨hL_pos.le, ?_⟩
    have := mul_le_mul_of_nonneg_right hL hL_pos.le
    linarith only [this, F.hH_hi, hL_pos, sq (v3L n)]
  have hS_pos : 0 < ((n - y : ℕ) : ℝ) / ((k - r : ℕ) : ℝ) := by
    linarith only [hd_lo, F.hs_lo, F.hHL, hL]
  have hS_lt : ((n - y : ℕ) : ℝ) / ((k - r : ℕ) : ℝ) < ((v3ACut n p - 2 : ℕ) : ℝ) := by
    rw [F.ha_c]; linarith only [hd_hi, F.ha_lo, F.hH24]
  have hHinv : 1 / v3q p = v3H p := rfl
  have hg := tiltedPMF_gaussian_upper_and_center_lower (A₀ := v3ACut n p - 2) (q := v3q p)
    (s := ((n - y : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) (by omega) F.hq_pos F.hq24
    (by rw [hHinv]; linarith only [hd_lo, F.hs_lo, F.hHL', hH_pos, F.hH24])
    (by rw [hHinv, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hH_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
        have := mul_le_mul_of_nonneg_left hsqle hH_pos.le
        linarith only [this, hd_lo, F.hs_lo, F.hHL, hL])
    (by rw [hHinv, F.ha_c]; linarith only [hd_hi, F.ha_lo, F.hH24])
    (by rw [hHinv, F.ha_c]; linarith only [hd_lo, F.ha_hi, F.hH24])
  have hν := v3SaddleNu_spec (by omega : 1 ≤ v3ACut n p - 2) (v3q p) hS_pos hS_lt
  have hπ_eq : ∀ i ≤ v3ACut n p - 2,
      v3PiExtrap (v3ACut n p - 2) (v3q p) (((n - y : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) i
        = tiltedPMF (v3ACut n p - 2) (v3SaddleNu (v3ACut n p - 2) (v3q p)
            (((n - y : ℕ) : ℝ) / ((k - r : ℕ) : ℝ))) (v3q p) i := by
    intro i hi
    unfold tiltedPMF v3PiExtrap
    rw [ite_eq_left hi]
  rw [hHinv] at hg
  exact {
    hr := hr, hl_cast := hl_cast, hl_ge := hl_ge
    hl_le := by exact_mod_cast Nat.sub_le k r
    hl_lo := hl_lo, hv_ge := hins1
    hv_le := by exact_mod_cast Nat.sub_le n y
    hS_eq := rfl, hd0 := hins2, hd_lo := hd_lo, hd_hi := hd_hi
    hπ_pos := fun i => div_pos (tiltedWeight_pos hν.1 _ i) (tiltedZ_pos _ hν.1 _)
    hsum := by
      rw [← tiltedPMF_sum_eq_one (v3ACut n p - 2) hν.1 (v3q p)]
      exact Finset.sum_congr rfl fun i hi => hπ_eq i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    hmean := by
      have h2 := hν.2
      unfold finMean at h2
      refine Eq.trans ?_ h2
      exact Finset.sum_congr rfl fun i hi => by rw [hπ_eq i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    hdom := hins4
    hgauss1 := fun i hi => by rw [hπ_eq i hi]; exact hg.1 i hi
    hgauss2 := fun i hi h => by rw [hπ_eq i hi]; exact hg.2.1 i hi h
    hgauss3 := fun i hi h => by rw [hπ_eq i hi]; exact hg.2.2 i hi h }

/-- Size data of a matching: `|𝒮| ≤ m`, `|⋃ 𝒮| ≤ a |𝒮|`, and every label has size `a` or `a - 1`. -/
lemma matching_sizes {n a m : ℕ} {𝒮 : Finset (Finset (Fin n))} (h𝒮 : 𝒮 ∈ allTwoLayerMatchings n a m) :
    𝒮.card ≤ m ∧ (matchingVerts 𝒮).card ≤ a * 𝒮.card ∧ ∀ W ∈ 𝒮, W.card = a ∨ W.card = a - 1 := by
  have hm := Finset.mem_filter.mp h𝒮
  have hW : ∀ W ∈ 𝒮, W.card = a ∨ W.card = a - 1 := by
    intro W hW
    rcases Finset.mem_union.mp (Finset.mem_powerset.mp hm.1 hW) with h | h
    · exact Or.inl (Finset.mem_powersetCard.mp h).2
    · exact Or.inr (Finset.mem_powersetCard.mp h).2
  refine ⟨hm.2.2, ?_, hW⟩
  unfold matchingVerts
  calc (𝒮.biUnion id).card ≤ ∑ U ∈ 𝒮, U.card := Finset.card_biUnion_le
    _ ≤ ∑ _U ∈ 𝒮, a := Finset.sum_le_sum fun U hU => by have := hW U hU; omega
    _ = a * 𝒮.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

section HistCore

variable {n k a ilo c₀ mcap r v l : ℕ} {L H q s S : ℝ} {π π₀ : ℕ → ℝ}

/-- Mass below the band: `l ∑_{i < ilo} (a - 1) π_i ≤ 1`. -/
lemma MatchFacts.tail_lo (F : HiFacts n k L H q s a ilo c₀ mcap) (M : MatchFacts n k L H q s S a mcap r v l π π₀) :
    (l : ℝ) * ∑ i ∈ Finset.range ilo, (((a - 2) + 1 : ℕ) : ℝ) * π i ≤ 1 := by
  have hL_pos := F.hL_pos
  have hL36 := F.hL36
  have hn_pos := F.hn_pos
  have hc_a := F.hc_a
  have hilo_c := F.hilo_c
  have ha1_le : (((a - 2) + 1 : ℕ) : ℝ) ≤ 4 * L ^ 2 :=
    le_trans (by exact_mod_cast (by have := F.ha10; omega : (a - 2) + 1 ≤ a)) F.ha_le
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ (by linarith only [hL36])
  have hterm : ∀ i ∈ Finset.range ilo,
      (((a - 2) + 1 : ℕ) : ℝ) * π i ≤ (4 * L ^ 2) * ((4 * L ^ 2) * Real.exp (-20 * L + 12)) := by
    intro i hi
    have hi_lt : i < ilo := Finset.mem_range.mp hi
    have hup := M.hgauss1 i (by omega)
    have hdist : 9 * Real.sqrt (H * L) ≤ S - (i : ℝ) := by
      have h1 : (i : ℝ) ≤ (ilo : ℝ) := by exact_mod_cast hi_lt.le
      linarith only [h1, F.hilo_hi, M.hd_lo, F.hR_ge, F.hH24]
    have hquad : -q * ((i : ℝ) - S) ^ 2 / 4 ≤ -20 * L := by
      have h1 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hdist 2
      rw [mul_pow, F.hR_sq] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 F.hq_pos.le
      have h3 : q * H = 1 := by rw [F.hq_eq]; exact one_div_mul_cancel F.hH_pos.ne'
      have h4 : q * (9 ^ 2 * (H * L)) = 81 * L := by
        calc q * (9 ^ 2 * (H * L)) = 81 * (q * H) * L := by ring
          _ = 81 * L := by rw [h3]; ring
      linarith only [h2, h4, hL_pos]
    refine mul_le_mul ha1_le (hup.trans ?_) (M.hπ_pos i).le (by positivity)
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by linarith only [hquad])) (Real.exp_pos _).le (by positivity)
    linarith only [M.hd_hi, F.hs_le, hL2]
  have hilo_le : (ilo : ℝ) ≤ 4 * L ^ 2 := by
    linarith only [F.hilo_hi, F.hs_le, Real.sqrt_nonneg (H * L), hL2]
  calc (l : ℝ) * ∑ i ∈ Finset.range ilo, (((a - 2) + 1 : ℕ) : ℝ) * π i
      ≤ (n : ℝ) * ∑ _i ∈ Finset.range ilo, (4 * L ^ 2) * ((4 * L ^ 2) * Real.exp (-20 * L + 12)) :=
        mul_le_mul (M.hl_le.trans F.hk_le_n) (Finset.sum_le_sum hterm)
          (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (M.hπ_pos i).le) hn_pos.le
    _ = (n : ℝ) * ((ilo : ℝ) * ((4 * L ^ 2) * ((4 * L ^ 2) * Real.exp (-20 * L + 12)))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (n : ℝ) * ((4 * L ^ 2) * ((4 * L ^ 2) * ((4 * L ^ 2) * Real.exp (-20 * L + 12)))) := by gcongr
    _ = 64 * L ^ 6 * (Real.exp L * Real.exp (-20 * L + 12)) := by rw [F.hLn]; ring
    _ ≤ L ^ 7 * Real.exp (-7 * L) := by
        rw [← Real.exp_add]
        refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by linarith only [hL36])) (Real.exp_pos _).le (by positivity)
        calc 64 * L ^ 6 ≤ L * L ^ 6 := mul_le_mul_of_nonneg_right (by linarith only [hL36]) (by positivity)
          _ = L ^ 7 := by ring
    _ ≤ (Real.exp L) ^ 7 * Real.exp (-7 * L) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL_pos.le (by linarith only [Real.add_one_le_exp L]) 7)
          (Real.exp_pos _).le
    _ = 1 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_eq_one_iff]; push_cast; ring

/-- Large center atoms: `L^20 ≤ l π_c` for `c ∈ {c₀, c₀ + 1}`. -/
lemma MatchFacts.center (F : HiFacts n k L H q s a ilo c₀ mcap) (M : MatchFacts n k L H q s S a mcap r v l π π₀)
    {c : ℕ} (hc : c = c₀ ∨ c = c₀ + 1) : L ^ 20 ≤ (l : ℝ) * π c := by
  have hL_pos := F.hL_pos
  have hL36 := F.hL36
  have hH_pos := F.hH_pos
  have hc_a := F.hc_a
  have hc_lo := F.hc_lo
  have hc_hi := F.hc_hi
  have hdist : |(c : ℝ) - S| ≤ 2 := by
    rw [abs_le]
    rcases hc with rfl | rfl
    · constructor <;> linarith only [hc_lo, hc_hi, M.hd_lo, M.hd_hi]
    · push_cast; constructor <;> linarith only [hc_lo, hc_hi, M.hd_lo, M.hd_hi]
  have hlo := M.hgauss3 c (by rcases hc with rfl | rfl <;> omega) hdist
  have hsq : Real.sqrt (2 * Real.pi * H) ≤ L := by
    refine Real.sqrt_le_iff.mpr ⟨hL_pos.le, ?_⟩
    have h1 : 2 * Real.pi * H ≤ 8 * H := mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) hH_pos.le
    have h2 := mul_le_mul_of_nonneg_right hL36 hL_pos.le
    linarith only [h1, h2, F.hH_hi, hL_pos, sq L]
  have hπ_lo : 1 / (200000 * L) ≤ π c := by
    refine le_trans ?_ hlo
    rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity)), one_mul]
    have h1 : 1 ≤ Real.exp (-12) * 200000 := by
      have := mul_le_mul_of_nonneg_left ov_exp12_le (Real.exp_pos (-12)).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
    linarith only [hsq, h2]
  have h1 := mul_le_mul M.hl_lo hπ_lo (by positivity) (Nat.cast_nonneg l)
  refine le_trans ?_ h1
  have h2 : L ^ 36 / 4 * (1 / (200000 * L)) = L ^ 35 / 800000 := by field_simp; norm_num
  rw [h2, le_div_iff₀ (by norm_num)]
  have h3 : (800000 : ℝ) ≤ L ^ 15 := le_trans (by linarith only [hL36]) (ov_self_le_pow (j := 15) (by linarith only [hL36]) (by omega))
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ L ^ 20 by positivity)
  linarith only [h4, show L ^ 20 * L ^ 15 = L ^ 35 by ring]

/-- The two exceptional sizes `c₀, c₀ + 1` are within distance `1` of `s`. -/
lemma HiFacts.near (F : HiFacts n k L H q s a ilo c₀ mcap) {c : ℕ} (hc : c = c₀ ∨ c = c₀ + 1) :
    |(c : ℝ) - s| ≤ 1 := by
  have hc_lo := F.hc_lo
  have hc_hi := F.hc_hi
  rw [abs_le]
  rcases hc with rfl | rfl
  · constructor <;> linarith only [hc_lo, hc_hi]
  · push_cast; constructor <;> linarith only [hc_lo, hc_hi]

/-- Abstract existence of the rounded histogram for a residual pair `(v, l)`. -/
lemma MatchFacts.exists_hist (F : HiFacts n k L H q s a ilo c₀ mcap)
    (M : MatchFacts n k L H q s S a mcap r v l π π₀) :
    ∃ m : ℕ → ℕ,
      (∀ i, m i ≠ 0 → ilo ≤ i ∧ i ≤ a - 2) ∧
      (∑ i ∈ Finset.Icc ilo (a - 2), m i = l) ∧
      (∑ i ∈ Finset.Icc ilo (a - 2), i * m i = v) ∧
      (∀ i ∈ Finset.Icc ilo (a - 2), i ≠ c₀ → i ≠ c₀ + 1 → m i = Nat.floor ((l : ℝ) * π i)) ∧
      |(m c₀ : ℝ) - (l : ℝ) * π c₀| ≤ L ^ 5 ∧
      |(m (c₀ + 1) : ℝ) - (l : ℝ) * π (c₀ + 1)| ≤ L ^ 5 := by
  have hL_pos := F.hL_pos
  have hL36 := F.hL36
  have hilo_c := F.hilo_c
  have hc_a := F.hc_a
  have hl_pos : 0 < (l : ℝ) := by linarith only [M.hl_ge, F.hk_pos]
  have h520 : L ^ 5 + 1 ≤ L ^ 20 := by
    have h1 : 2 * L ^ 5 ≤ L * L ^ 5 := mul_le_mul_of_nonneg_right (by linarith only [hL36]) (by positivity)
    have h2 : L ^ 6 ≤ L ^ 20 := pow_le_pow_right₀ (by linarith only [hL36]) (by omega)
    have h3 : 1 ≤ L ^ 5 := one_le_pow₀ (by linarith only [hL36])
    linarith only [h1, h2, h3, show L * L ^ 5 = L ^ 6 by ring]
  refine exists_v3_rounded_histogram (v := v) (l := l) (i_lo := ilo) (A₀ := a - 2) (c₀ := c₀)
    (π := π) hilo_c hc_a (fun i _ => (M.hπ_pos i).le) M.hsum (M.hmean.trans M.hS_eq)
    (by exact_mod_cast hl_pos) ?_ (h520.trans (M.center F (Or.inl rfl))) (h520.trans (M.center F (Or.inr rfl)))
  have hsd : (Finset.range ((a - 2) + 1)) \ (Finset.Icc ilo (a - 2)) = Finset.range ilo := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hsd]
  have h1 := M.tail_lo F
  have ha1_le : (((a - 2) + 1 : ℕ) : ℝ) ≤ 4 * L ^ 2 :=
    le_trans (by exact_mod_cast (by have := F.ha10; omega : (a - 2) + 1 ≤ a)) F.ha_le
  have h2 := ov_sq_le ha1_le
  have h3 : 17 * L ^ 4 ≤ L * L ^ 4 := mul_le_mul_of_nonneg_right (by linarith only [hL36]) (by positivity)
  have h4 : 1 ≤ L ^ 4 := one_le_pow₀ (by linarith only [hL36])
  linarith only [h1, h2, h3, h4, show L * L ^ 4 = L ^ 5 by ring]

end HistCore

set_option linter.unusedVariables false in
/-- Existence of exact rounded histograms `m_𝒮` for every matching `𝒮 ∈ allTwoLayerMatchings n a m_cap`,
together with regularity, upper-envelope domination, pair-count stability, and exponential moment. -/
theorem exists_twoLayerHist_all {n k : ℕ} {p : ℝ}
    (hL : (10 : ℝ) ^ 36 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 24 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2) :
    let L := v3L n
    let H := v3H p
    let q := v3q p
    let a := v3ACut n p
    let m_cap := v3TwoLayerMCap n p
    let s := (n : ℝ) / (k : ℝ)
    let i_lo := v3TwoLayerILo n k p
    let c₀ := Nat.floor s
    i_lo ≤ c₀ ∧ c₀ + 1 ≤ a - 2 ∧ (99 / 100 : ℝ) * s ≤ (i_lo : ℝ) ∧
    isRegularHist n k p (L ^ 3) (upperEnvelopeHist n k p) ∧
    ∀ 𝒮 ∈ allTwoLayerMatchings n a m_cap,
      let v_S := n - (matchingVerts 𝒮).card
      let l_S := k - 𝒮.card
      let s_S := (v_S : ℝ) / (l_S : ℝ)
      let π_S := v3PiExtrap (a - 2) q s_S
      ∃ m : ℕ → ℕ,
        (∀ i, m i ≠ 0 → i_lo ≤ i ∧ i ≤ a - 2) ∧
        (∑ i ∈ Finset.Icc i_lo (a - 2), m i = l_S) ∧
        (∑ i ∈ Finset.Icc i_lo (a - 2), i * m i = v_S) ∧
        (∀ i ∈ Finset.Icc i_lo (a - 2), i ≠ c₀ → i ≠ c₀ + 1 → m i = Nat.floor ((l_S : ℝ) * π_S i)) ∧
        |(m c₀ : ℝ) - (l_S : ℝ) * π_S c₀| ≤ L ^ 5 ∧
        |(m (c₀ + 1) : ℝ) - (l_S : ℝ) * π_S (c₀ + 1)| ≤ L ^ 5 ∧
        (∀ i, (m i : ℝ) ≤ upperEnvelopeHist n k p i) ∧
        isRegularHist n k p (L ^ 3) (fun i => (m i : ℝ)) := by
  intro L H q a m_cap s i_lo c₀
  have F := hiFacts_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band
  have M₀ := matchFacts_of (r := 0) (y := 0) hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band (Nat.zero_le _) (Nat.zero_le _)
  have hπ₀ : ∀ i, 0 < v3PiExtrap (a - 2) q s i := M₀.hπ_pos
  have hc_a : c₀ + 1 ≤ a - 2 := F.hc_a
  have hk_pos := F.hk_pos
  have hL_pos : 0 < L := F.hL_pos
  have henv : ∀ i, upperEnvelopeHist n k p i
      = if i = c₀ ∨ i = c₀ + 1 then 2 * (k : ℝ) * v3PiExtrap (a - 2) q s i + L ^ 5
        else if i ≤ a - 2 then 2 * (k : ℝ) * v3PiExtrap (a - 2) q s i else 0 := fun _ => rfl
  have h2k : ∀ i, 0 ≤ 2 * (k : ℝ) * v3PiExtrap (a - 2) q s i := fun i =>
    mul_nonneg (by positivity) (hπ₀ i).le
  have hreg_upper : isRegularHist n k p (L ^ 3) (upperEnvelopeHist n k p) := by
    refine ⟨fun i => ?_, fun i hi => ?_, ⟨{c₀, c₀ + 1}, Finset.card_le_two.trans (by norm_num),
      fun i hi => ?_, fun i _ => ?_, fun i hi hiE => ?_⟩⟩
    · rw [henv]
      split_ifs
      · exact add_nonneg (h2k i) (by positivity)
      · exact h2k i
      · exact le_rfl
    · change a - 2 < i at hi
      rw [henv, ite_eq_right (by omega), ite_eq_right (by omega)]
    · have hi' : i = c₀ ∨ i = c₀ + 1 := by simpa using hi
      exact (F.near hi').trans (by norm_num)
    · change _ ≤ 2 * (k : ℝ) * v3PiExtrap (a - 2) q s i + L ^ 3 * L ^ 2
      rw [henv, show L ^ 3 * L ^ 2 = L ^ 5 by ring]
      have h5 : 0 ≤ L ^ 5 := by positivity
      split_ifs
      · exact le_rfl
      · linarith only [h5]
      · linarith only [h5, h2k i]
    · have hi' : ¬ (i = c₀ ∨ i = c₀ + 1) := by simpa using hiE
      change i ≤ a - 2 at hi
      rw [henv, ite_eq_right hi', ite_eq_left hi]
  refine ⟨F.hilo_c, hc_a, F.hilo99, hreg_upper, ?_⟩
  intro 𝒮 h𝒮 v_S l_S s_S π_S
  obtain ⟨hr, hy, -⟩ := matching_sizes h𝒮
  have M := matchFacts_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band hr hy
  obtain ⟨m, hsupp, hsum_l, hsum_v, hfloor, hc0_err, hc1_err⟩ := M.exists_hist F
  have hdom : ∀ i ≤ a, (l_S : ℝ) * π_S i ≤ 2 * (k : ℝ) * v3PiExtrap (a - 2) q s i := M.hdom
  have hπS : ∀ i, 0 < π_S i := M.hπ_pos
  have hle_upper : ∀ i, (m i : ℝ) ≤ upperEnvelopeHist n k p i := by
    intro i
    by_cases hmem : i ∈ Finset.Icc i_lo (a - 2)
    · have hi_le : i ≤ a - 2 := (Finset.mem_Icc.mp hmem).2
      have hd := hdom i (by omega)
      rw [henv]
      by_cases hc : i = c₀ ∨ i = c₀ + 1
      · rw [ite_eq_left hc]
        have herr : (m i : ℝ) ≤ (l_S : ℝ) * π_S i + L ^ 5 := by
          rcases hc with rfl | rfl
          · linarith only [(abs_le.mp hc0_err).2]
          · linarith only [(abs_le.mp hc1_err).2]
        linarith only [herr, hd]
      · rw [ite_eq_right hc, ite_eq_left hi_le]
        rw [not_or] at hc
        rw [hfloor i hmem hc.1 hc.2]
        exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg l_S) (hπS i).le)).trans hd
    · have hm0 : m i = 0 := by
        by_contra hne
        exact hmem (Finset.mem_Icc.mpr (hsupp i hne))
      rw [hm0, Nat.cast_zero]
      exact hreg_upper.1 i
  have hreg_m : isRegularHist n k p (L ^ 3) (fun i => (m i : ℝ)) := by
    rcases hreg_upper.2.2 with ⟨E, hE_card, hE_near, hE_bd, hE_out⟩
    refine ⟨fun i => Nat.cast_nonneg (m i), fun i hi => ?_,
      ⟨E, hE_card, hE_near, fun i hi => (hle_upper i).trans (hE_bd i hi),
        fun i hi hiE => (hle_upper i).trans (hE_out i hi hiE)⟩⟩
    change a - 2 < i at hi
    have hm0 : m i = 0 := by by_contra hne; have := (hsupp i hne).2; omega
    simp [hm0]
  exact ⟨m, hsupp, hsum_l, hsum_v, hfloor, hc0_err, hc1_err, hle_upper, hreg_m⟩

/-! ### Part 4: Pair-Count Stability, Exponential Moment, Multinomial Count & Weight Ratio `c_𝒮` -/

/-- Relative stability of the tilted weights: `|π_i(S) - π_i(s)| ≤ π_i(s) L^9 e^{-H}`. -/
lemma pi_diff_of {n k r y : ℕ} {p : ℝ}
    (hL : (10 : ℝ) ^ 36 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 24 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    (hr : r ≤ v3TwoLayerMCap n p) (hy : y ≤ v3ACut n p * r) {i : ℕ} (hi : i ≤ v3ACut n p) :
    |v3PiExtrap (v3ACut n p - 2) (v3q p) (((n - y : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) i
        - v3PiExtrap (v3ACut n p - 2) (v3q p) ((n : ℝ) / (k : ℝ)) i|
      ≤ v3PiExtrap (v3ACut n p - 2) (v3q p) ((n : ℝ) / (k : ℝ)) i * ((v3L n) ^ 9 * Real.exp (-v3H p)) := by
  have F := hiFacts_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band
  have M := matchFacts_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band hr hy
  have M₀ := matchFacts_of (r := 0) (y := 0) hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band (Nat.zero_le _) (Nat.zero_le _)
  have hπ := M.hπ_pos i
  have hπ₀ : 0 < v3PiExtrap (v3ACut n p - 2) (v3q p) ((n : ℝ) / (k : ℝ)) i := M₀.hπ_pos i
  obtain ⟨hR, hRR⟩ := F.sqrtH
  have hL_pos := F.hL_pos
  have hH_pos := F.hH_pos
  have hq_pos := F.hq_pos
  have ha10 := F.ha10
  have ha_c := F.ha_c
  have hσ : 1 / Real.sqrt (v3q p) = Real.sqrt (v3H p) := by
    rw [F.hq_eq, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div]
  have hσ2 : (1 / Real.sqrt (v3q p)) ^ 2 = v3H p := by rw [hσ, sq, hRR]
  have h400 : 400 * Real.sqrt (v3H p) ≤ v3H p := by
    have := mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg (v3H p))
    linarith only [this, hRR, Real.sqrt_nonneg (v3H p)]
  have hs200 : 201 * v3H p ≤ (n : ℝ) / (k : ℝ) := by linarith only [F.hs_lo, F.hHL', hH_pos]
  have hS_lo := M.hd_lo
  have hS_hi := M.hd_hi
  have hnu := abs_log_v3SaddleNu_sub_le (M := v3ACut n p - 2) (q := v3q p)
    (s₁ := ((n - y : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) (s₂ := (n : ℝ) / (k : ℝ)) hq_pos
    (F.hq24.trans (by norm_num))
    (by rw [hσ2]; linarith only [hs200, hS_lo, F.hH24])
    (by rw [hσ, ha_c]; linarith only [h400, hS_hi, F.ha_lo, F.hH24])
    (by rw [hσ2]; linarith only [hs200, hH_pos])
    (by rw [hσ, ha_c]; linarith only [h400, F.ha_lo, F.hH24])
  have hlog := abs_log_v3PiExtrap_sub_le (A₀ := v3ACut n p - 2) (a := v3ACut n p) (i := i) (q := v3q p)
    (s₁ := ((n - y : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) (s₂ := (n : ℝ) / (k : ℝ))
    (by omega) (Nat.sub_le _ 2) hi
    (by linarith only [hs200, hS_lo, F.hH24])
    (by rw [ha_c]; linarith only [hS_hi, F.ha_lo, F.hH24])
    (by linarith only [hs200, hH_pos])
    (by rw [ha_c]; linarith only [F.ha_lo, F.hH24])
  have hd0 := M.hd0
  have hsmall := (F.powE (j := 9) (by omega)).trans F.invL
  have hE0 := Real.exp_pos (-v3H p)
  have hδ : |Real.log (v3PiExtrap (v3ACut n p - 2) (v3q p) (((n - y : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) i)
      - Real.log (v3PiExtrap (v3ACut n p - 2) (v3q p) ((n : ℝ) / (k : ℝ)) i)|
      ≤ (1 / 2 : ℝ) * ((v3L n) ^ 9 * Real.exp (-v3H p)) := by
    have h1 : (10 : ℝ) ^ 8 * v3q p ≤ 1 := by
      have := mul_le_mul_of_nonneg_left F.hq24 (show (0 : ℝ) ≤ 10 ^ 8 by norm_num)
      linarith only [this]
    have h2 := hnu.trans (mul_le_of_le_one_left (abs_nonneg _) h1)
    have h3 := hlog.trans (mul_le_mul F.ha_le (h2.trans hd0) (abs_nonneg _) (by positivity))
    refine h3.trans ?_
    have h4 : 8 * (v3L n) ^ 7 ≤ (v3L n) ^ 2 * (v3L n) ^ 7 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact le_trans (by linarith only [hL]) (ov_self_le_pow (j := 2) (by linarith only [hL]) (by omega))
    have h5 := mul_le_mul_of_nonneg_right h4 hE0.le
    linarith only [h5]
  generalize v3PiExtrap (v3ACut n p - 2) (v3q p) (((n - y : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) i = x at *
  generalize v3PiExtrap (v3ACut n p - 2) (v3q p) ((n : ℝ) / (k : ℝ)) i = x₀ at *
  generalize (v3L n) ^ 9 * Real.exp (-v3H p) = ε at *
  have hratio : x = x₀ * Real.exp (Real.log x - Real.log x₀) := by
    rw [Real.exp_sub, Real.exp_log hπ, Real.exp_log hπ₀]; field_simp
  generalize Real.log x - Real.log x₀ = δ at *
  have hδ1 : |δ| ≤ 1 / 2 := hδ.trans (by linarith only [hsmall])
  have hexp_lip : |Real.exp δ - 1| ≤ 2 * |δ| := by
    rw [abs_le]
    constructor
    · linarith only [Real.add_one_le_exp δ, neg_abs_le δ, abs_nonneg δ]
    · rcases le_total 0 δ with hδ0 | hδ0
      · rw [abs_of_nonneg hδ0] at hδ1 ⊢
        have h1 := exp_le_one_add_add_sq hδ0 (by linarith only [hδ1])
        have h2 := mul_le_mul_of_nonneg_left hδ1 hδ0
        linarith only [h1, h2, sq δ, hδ0]
      · have h1 : Real.exp δ ≤ 1 := Real.exp_le_one_iff.mpr hδ0
        linarith only [h1, abs_nonneg δ]
  rw [hratio, show x₀ * Real.exp δ - x₀ = x₀ * (Real.exp δ - 1) by ring, abs_mul, abs_of_pos hπ₀]
  exact mul_le_mul_of_nonneg_left (by linarith only [hexp_lip, hδ]) hπ₀.le

section HistPairs

variable {n k a ilo c₀ mcap r v l : ℕ} {L H q s S : ℝ} {π π₀ : ℕ → ℝ} {m : ℕ → ℕ}

lemma histPairCount_eq (hsupp : ∀ i, m i ≠ 0 → ilo ≤ i ∧ i ≤ a - 2) (ha : 2 ≤ a) :
    (histPairCount a m : ℝ) = ∑ i ∈ Finset.Icc ilo (a - 2), (m i : ℝ) * (i.choose 2 : ℝ) := by
  unfold histPairCount
  rw [Nat.cast_sum]
  simp_rw [Nat.cast_mul]
  symm
  refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hi).2; omega))
    fun i _ hnot => ?_
  have hm0 : m i = 0 := by by_contra hne; exact hnot (Finset.mem_Icc.mpr (hsupp i hne))
  simp [hm0]

/-- `n s₀ / 4 ≤ F ≤ n s₀` in terms of `s`. -/
lemma MatchFacts.pair_range (F : HiFacts n k L H q s a ilo c₀ mcap)
    (M : MatchFacts n k L H q s S a mcap r v l π π₀)
    (hsum_v : ∑ i ∈ Finset.Icc ilo (a - 2), i * m i = v) :
    (n : ℝ) * (s + 1 / 2) / 4 ≤ ∑ i ∈ Finset.Icc ilo (a - 2), (m i : ℝ) * (i.choose 2 : ℝ) ∧
    ∑ i ∈ Finset.Icc ilo (a - 2), (m i : ℝ) * (i.choose 2 : ℝ) ≤ (n : ℝ) * (s - 1 / 2) := by
  have hL_pos := F.hL_pos
  have hn_pos := F.hn_pos
  have hs_big : (10 : ℝ) ^ 36 ≤ s := by linarith only [F.hs_lo, F.hHL, F.hL36]
  have hsH : (10 : ℝ) ^ 6 * H ≤ s := by linarith only [F.hs_lo, F.hHL', F.hH_pos]
  have hv_sum : (v : ℝ) = ∑ i ∈ Finset.Icc ilo (a - 2), (i : ℝ) * (m i : ℝ) := by
    rw [← hsum_v]; push_cast; rfl
  have hv_lo : (9 / 10 : ℝ) * (n : ℝ) ≤ (v : ℝ) := by
    have h1 : L ^ (-(3 : ℝ)) ≤ 1 / 10 := by
      have h3 : L ^ (-(3 : ℝ)) = 1 / L ^ 3 := by
        rw [Real.rpow_neg hL_pos.le, one_div]; norm_cast
      rw [h3]
      exact one_div_le_one_div_of_le (by norm_num)
        (le_trans (by linarith only [F.hL36]) (ov_self_le_pow (j := 3) (by linarith only [F.hL36]) (by omega)))
    have := mul_le_mul_of_nonneg_left h1 hn_pos.le
    linarith only [this, M.hv_ge]
  constructor
  · have hpt : ∀ i ∈ Finset.Icc ilo (a - 2),
        ((ilo : ℝ) - 1) / 2 * ((i : ℝ) * (m i : ℝ)) ≤ (m i : ℝ) * (i.choose 2 : ℝ) := by
      intro i hi
      rw [choose_two_cast]
      have hi_ge : (ilo : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
      have := mul_le_mul_of_nonneg_left hi_ge (show 0 ≤ (i : ℝ) * (m i : ℝ) by positivity)
      linarith only [this]
    have hsum_lo := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, ← hv_sum] at hsum_lo
    have h1 : (9 / 10 : ℝ) * s ≤ (ilo : ℝ) - 1 := by linarith only [F.hilo99, hs_big]
    have h2 := mul_le_mul h1 hv_lo (by positivity) (by linarith only [h1, hs_big])
    have h3 := mul_le_mul_of_nonneg_left hs_big hn_pos.le
    linarith only [hsum_lo, h2, h3, hn_pos]
  · have hpt : ∀ i ∈ Finset.Icc ilo (a - 2),
        (m i : ℝ) * (i.choose 2 : ℝ) ≤ ((a : ℝ) / 2) * ((i : ℝ) * (m i : ℝ)) := by
      intro i hi
      rw [choose_two_cast]
      have hi_le : (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hi).2; omega : i ≤ a)
      have := mul_le_mul_of_nonneg_left (show (i : ℝ) - 1 ≤ (a : ℝ) by linarith only [hi_le])
        (show 0 ≤ (i : ℝ) * (m i : ℝ) by positivity)
      linarith only [this]
    have hsum_hi := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, ← hv_sum] at hsum_hi
    have h1 : (a : ℝ) / 2 ≤ s - 1 / 2 := by linarith only [F.ha_hi, hsH, hs_big]
    have h2 := mul_le_mul h1 M.hv_le (Nat.cast_nonneg v) (by linarith only [hs_big])
    linarith only [hsum_hi, h2]

/-- Distance of the pair count to the `𝒮`-independent reference `∑ k π₀_i C(i, 2)`. -/
lemma MatchFacts.pair_ref (F : HiFacts n k L H q s a ilo c₀ mcap)
    (M : MatchFacts n k L H q s S a mcap r v l π π₀) (hπ₀ : ∀ i, 0 < π₀ i)
    (hsum₀ : ∑ i ∈ Finset.range ((a - 2) + 1), π₀ i = 1)
    (hpi_diff : ∀ i ≤ a, |π i - π₀ i| ≤ π₀ i * (L ^ 9 * Real.exp (-H)))
    (hfl : ∀ i ∈ Finset.Icc ilo (a - 2), i ≠ c₀ → i ≠ c₀ + 1 → m i = Nat.floor ((l : ℝ) * π i))
    (h0 : |(m c₀ : ℝ) - (l : ℝ) * π c₀| ≤ L ^ 5)
    (h1 : |(m (c₀ + 1) : ℝ) - (l : ℝ) * π (c₀ + 1)| ≤ L ^ 5) :
    |∑ i ∈ Finset.Icc ilo (a - 2), (m i : ℝ) * (i.choose 2 : ℝ)
        - ∑ i ∈ Finset.Icc ilo (a - 2), (k : ℝ) * π₀ i * (i.choose 2 : ℝ)|
      ≤ L ^ 16 * (mcap : ℝ) + L ^ 10 := by
  have hL_pos := F.hL_pos
  have hL36 := F.hL36
  have hk_pos := F.hk_pos
  have ha10 := F.ha10
  have hE0 := Real.exp_pos (-H)
  have hsum_pi : ∑ i ∈ Finset.Icc ilo (a - 2), π₀ i ≤ 1 := by
    rw [← hsum₀]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hi).2; omega)) fun i _ _ => (hπ₀ i).le
  have hsum_pi0 : 0 ≤ ∑ i ∈ Finset.Icc ilo (a - 2), π₀ i := Finset.sum_nonneg fun i _ => (hπ₀ i).le
  have hC0 : 0 ≤ (mcap : ℝ) + (k : ℝ) * (L ^ 9 * Real.exp (-H)) := by positivity
  have hpt_diff : ∀ i ∈ Finset.Icc ilo (a - 2),
      |(m i : ℝ) * (i.choose 2 : ℝ) - (k : ℝ) * π₀ i * (i.choose 2 : ℝ)|
        ≤ (8 * L ^ 4) * (((if i = c₀ then L ^ 5 else 0) + (if i = c₀ + 1 then L ^ 5 else 0) + 1)
            + ((mcap : ℝ) + (k : ℝ) * (L ^ 9 * Real.exp (-H))) * π₀ i) := by
    intro i hi
    have hi_a : i ≤ a := by have := (Finset.mem_Icc.mp hi).2; omega
    rw [← sub_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (i.choose 2 : ℝ) from Nat.cast_nonneg _)]
    have hch_le : (i.choose 2 : ℝ) ≤ 8 * L ^ 4 := by
      have h2 := ov_choose_two_le i
      have h3 := ov_sq_le (le_trans (show (i : ℝ) ≤ (a : ℝ) by exact_mod_cast hi_a) F.ha_le)
      linarith only [h2, h3]
    have hm_lS : |(m i : ℝ) - (l : ℝ) * π i|
        ≤ (if i = c₀ then L ^ 5 else 0) + (if i = c₀ + 1 then L ^ 5 else 0) + 1 := by
      have h5 : 0 ≤ L ^ 5 := by positivity
      by_cases hc : i = c₀
      · subst hc
        rw [ite_eq_left rfl, ite_eq_right (by omega)]
        linarith only [h0]
      · by_cases hc' : i = c₀ + 1
        · subst hc'
          rw [ite_eq_right hc, ite_eq_left rfl]
          linarith only [h1]
        · rw [ite_eq_right hc, ite_eq_right hc', hfl i hi hc hc', abs_le]
          constructor
          · linarith only [Nat.lt_floor_add_one ((l : ℝ) * π i)]
          · linarith only [Nat.floor_le (mul_nonneg (Nat.cast_nonneg l) (M.hπ_pos i).le)]
    have hlS_k : |(l : ℝ) * π i - (k : ℝ) * π₀ i|
        ≤ ((mcap : ℝ) + (k : ℝ) * (L ^ 9 * Real.exp (-H))) * π₀ i := by
      have h2 : |(l : ℝ) * (π i - π₀ i)| ≤ (k : ℝ) * (π₀ i * (L ^ 9 * Real.exp (-H))) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg l)]
        exact mul_le_mul M.hl_le (hpi_diff i hi_a) (abs_nonneg _) hk_pos.le
      have h3 : (r : ℝ) * π₀ i ≤ (mcap : ℝ) * π₀ i :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast M.hr) (hπ₀ i).le
      have h4 : 0 ≤ (r : ℝ) * π₀ i := mul_nonneg (Nat.cast_nonneg r) (hπ₀ i).le
      have h5 : (l : ℝ) * π i - (k : ℝ) * π₀ i = (l : ℝ) * (π i - π₀ i) - (r : ℝ) * π₀ i := by
        rw [M.hl_cast]; ring
      rw [h5, abs_le]
      have h6 := abs_le.mp h2
      constructor <;> linarith only [h6.1, h6.2, h3, h4]
    have htot := (abs_sub_le (m i : ℝ) ((l : ℝ) * π i) ((k : ℝ) * π₀ i)).trans (add_le_add hm_lS hlS_k)
    rw [mul_comm]
    exact mul_le_mul hch_le htot (abs_nonneg _) (by positivity)
  have hcard_Icc : ((Finset.Icc ilo (a - 2)).card : ℝ) ≤ 4 * L ^ 2 := by
    have h1 : (Finset.Icc ilo (a - 2)).card ≤ a := by rw [Nat.card_Icc]; omega
    exact le_trans (by exact_mod_cast h1) F.ha_le
  have hone : ∀ c : ℕ, ∑ i ∈ Finset.Icc ilo (a - 2), (if i = c then L ^ 5 else 0) ≤ L ^ 5 := by
    intro c
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · positivity
  have hkE : (k : ℝ) * (L ^ 9 * Real.exp (-H)) ≤ L ^ 9 * (2 * (mcap : ℝ)) := by
    have h2 := mul_le_mul_of_nonneg_right F.hk_le_n hE0.le
    have h3 := mul_le_mul_of_nonneg_left
      (show (k : ℝ) * Real.exp (-H) ≤ 2 * (mcap : ℝ) by linarith only [h2, F.hm_lo, F.hm1])
      (show 0 ≤ L ^ 9 by positivity)
    linarith only [h3]
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i ∈ Finset.Icc ilo (a - 2), |(m i : ℝ) * (i.choose 2 : ℝ) - (k : ℝ) * π₀ i * (i.choose 2 : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Icc ilo (a - 2), (8 * L ^ 4)
          * (((if i = c₀ then L ^ 5 else 0) + (if i = c₀ + 1 then L ^ 5 else 0) + 1)
            + ((mcap : ℝ) + (k : ℝ) * (L ^ 9 * Real.exp (-H))) * π₀ i) := Finset.sum_le_sum hpt_diff
    _ = (8 * L ^ 4) * ((∑ i ∈ Finset.Icc ilo (a - 2), (if i = c₀ then L ^ 5 else 0)
            + ∑ i ∈ Finset.Icc ilo (a - 2), (if i = c₀ + 1 then L ^ 5 else 0)
            + ((Finset.Icc ilo (a - 2)).card : ℝ))
          + ((mcap : ℝ) + (k : ℝ) * (L ^ 9 * Real.exp (-H))) * ∑ i ∈ Finset.Icc ilo (a - 2), π₀ i) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (8 * L ^ 4) * ((L ^ 5 + L ^ 5 + 4 * L ^ 2) + ((mcap : ℝ) + L ^ 9 * (2 * (mcap : ℝ))) * 1) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (hone _) (hone _)) hcard_Icc) ?_)
          (by positivity)
        exact mul_le_mul (by linarith only [hkE]) hsum_pi hsum_pi0 (by positivity)
    _ ≤ L ^ 16 * (mcap : ℝ) + L ^ 10 := by
        have h2 : L ^ 2 ≤ L ^ 5 := pow_le_pow_right₀ (by linarith only [hL36]) (by omega)
        have h3 : 1 ≤ L ^ 9 := one_le_pow₀ (by linarith only [hL36])
        have h4 : L ^ 14 ≤ L ^ 16 := pow_le_pow_right₀ (by linarith only [hL36]) (by omega)
        have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 32 * L ^ 4 by positivity)
        have h6 := mul_le_mul_of_nonneg_right (show 48 ≤ L by linarith only [hL36]) (show 0 ≤ L ^ 9 by positivity)
        have h7 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 8 * L ^ 4 * (mcap : ℝ) by positivity)
        have h8 := mul_le_mul_of_nonneg_right (show 24 ≤ L by linarith only [hL36])
          (show 0 ≤ L ^ 13 * (mcap : ℝ) by positivity)
        have h9 := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) mcap)
        linarith only [h5, h6, h7, h8, h9]

end HistPairs

/-- **Pair-Count Stability (`|F_𝒮 - F_*|`) and `F_*` Bounds (`eq:v3-tl-lambda`):**
For any histograms `m₁, m₂` satisfying the rounded-histogram specification of `exists_twoLayerHist_all`
for `𝒮₁, 𝒮₂ ∈ allTwoLayerMatchings n a m_cap`:
1. `n * s₀ / 4 ≤ histPairCount a m₁ ≤ n * s₀`,
2. `|(histPairCount a m₁ : ℝ) - (histPairCount a m₂ : ℝ)| ≤ 2 * L^{16} * (m_cap : ℝ) + 2 * L^{10}`. -/
theorem twoLayerHist_pairCount_bounds {n k : ℕ} {p : ℝ}
    (hL : (10 : ℝ) ^ 36 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 24 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    {𝒮₁ 𝒮₂ : Finset (Finset (Fin n))}
    (h𝒮₁ : 𝒮₁ ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p))
    (h𝒮₂ : 𝒮₂ ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p))
    {m₁ m₂ : ℕ → ℕ}
    (hm₁ : let a := v3ACut n p; let q := v3q p; let i_lo := v3TwoLayerILo n k p; let c₀ := Nat.floor ((n : ℝ) / (k : ℝ))
      let v_S := n - (matchingVerts 𝒮₁).card; let l_S := k - 𝒮₁.card; let π_S := v3PiExtrap (a - 2) q ((v_S : ℝ) / (l_S : ℝ))
      (∀ i, m₁ i ≠ 0 → i_lo ≤ i ∧ i ≤ a - 2) ∧ (∑ i ∈ Finset.Icc i_lo (a - 2), m₁ i = l_S) ∧
      (∑ i ∈ Finset.Icc i_lo (a - 2), i * m₁ i = v_S) ∧
      (∀ i ∈ Finset.Icc i_lo (a - 2), i ≠ c₀ → i ≠ c₀ + 1 → m₁ i = Nat.floor ((l_S : ℝ) * π_S i)) ∧
      |(m₁ c₀ : ℝ) - (l_S : ℝ) * π_S c₀| ≤ (v3L n) ^ 5 ∧
      |(m₁ (c₀ + 1) : ℝ) - (l_S : ℝ) * π_S (c₀ + 1)| ≤ (v3L n) ^ 5)
    (hm₂ : let a := v3ACut n p; let q := v3q p; let i_lo := v3TwoLayerILo n k p; let c₀ := Nat.floor ((n : ℝ) / (k : ℝ))
      let v_S := n - (matchingVerts 𝒮₂).card; let l_S := k - 𝒮₂.card; let π_S := v3PiExtrap (a - 2) q ((v_S : ℝ) / (l_S : ℝ))
      (∀ i, m₂ i ≠ 0 → i_lo ≤ i ∧ i ≤ a - 2) ∧ (∑ i ∈ Finset.Icc i_lo (a - 2), m₂ i = l_S) ∧
      (∑ i ∈ Finset.Icc i_lo (a - 2), i * m₂ i = v_S) ∧
      (∀ i ∈ Finset.Icc i_lo (a - 2), i ≠ c₀ → i ≠ c₀ + 1 → m₂ i = Nat.floor ((l_S : ℝ) * π_S i)) ∧
      |(m₂ c₀ : ℝ) - (l_S : ℝ) * π_S c₀| ≤ (v3L n) ^ 5 ∧
      |(m₂ (c₀ + 1) : ℝ) - (l_S : ℝ) * π_S (c₀ + 1)| ≤ (v3L n) ^ 5) :
    let L := v3L n
    let a := v3ACut n p
    let m_cap := v3TwoLayerMCap n p
    ((n : ℝ) * v3S0 n p / 4 ≤ (histPairCount a m₁ : ℝ) ∧ (histPairCount a m₁ : ℝ) ≤ (n : ℝ) * v3S0 n p) ∧
    |(histPairCount a m₁ : ℝ) - (histPairCount a m₂ : ℝ)| ≤ 2 * L ^ 16 * (m_cap : ℝ) + 2 * L ^ 10 := by
  intro L a m_cap
  have F := hiFacts_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band
  have G := ovFacts_of (q' := v3q p) hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band
    (by rw [sub_self, abs_zero]; exact div_nonneg (pow_nonneg (by linarith only [hL]) _) (Nat.cast_nonneg _))
  have M₀ := matchFacts_of (r := 0) (y := 0) hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨hr₁, hy₁, -⟩ := matching_sizes h𝒮₁
  obtain ⟨hr₂, hy₂, -⟩ := matching_sizes h𝒮₂
  have M₁ := matchFacts_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band hr₁ hy₁
  have M₂ := matchFacts_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band hr₂ hy₂
  obtain ⟨hs₁, -, hv₁, hf₁, h0₁, h1₁⟩ := hm₁
  obtain ⟨hs₂, -, hv₂, hf₂, h0₂, h1₂⟩ := hm₂
  have hrange := M₁.pair_range F hv₁
  have href₁ := M₁.pair_ref F M₀.hπ_pos M₀.hsum
    (fun i hi => pi_diff_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band hr₁ hy₁ hi) hf₁ h0₁ h1₁
  have href₂ := M₂.pair_ref F M₀.hπ_pos M₀.hsum
    (fun i hi => pi_diff_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band hr₂ hy₂ hi) hf₂ h0₂ h1₂
  have ha2 : 2 ≤ v3ACut n p := by have := F.ha10; omega
  rw [histPairCount_eq hs₁ ha2, histPairCount_eq hs₂ ha2]
  have hn_pos := F.hn_pos
  refine ⟨⟨le_trans ?_ hrange.1, hrange.2.trans ?_⟩, ?_⟩
  · have := mul_le_mul_of_nonneg_left (show v3S0 n p ≤ (n : ℝ) / (k : ℝ) + 1 / 2 by linarith only [G.hs_lo]) hn_pos.le
    linarith only [this]
  · exact mul_le_mul_of_nonneg_left (by linarith only [G.hs_hi]) hn_pos.le
  · have h1 := abs_le.mp href₁
    have h2 := abs_le.mp href₂
    rw [abs_le]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

/-- Geometric tail: an injective reindexing `f` with `f i ≤ |i - s| + 1`, `90 √H ≤ f i`. -/
lemma hist_geom_tail {R s : ℝ} (hR : (10 : ℝ) ^ 12 ≤ R) (S : Finset ℕ) (f : ℕ → ℕ)
    (hf_inj : Set.InjOn f (S : Set ℕ))
    (hf_bd : ∀ i ∈ S, (f i : ℝ) ≤ |(i : ℝ) - s| + 1 ∧ 90 * R ≤ (f i : ℝ)) :
    ∑ i ∈ S, Real.exp (-10 * |(i : ℝ) - s| / R) ≤ R / 100 := by
  have hR_pos : 0 < R := by linarith only [hR]
  have hx_pos : 0 < 10 / R := by positivity
  have hx_le : 10 / R ≤ 1 := by rw [div_le_one hR_pos]; linarith only [hR]
  have hneg : -10 / R = -(10 / R) := neg_div R 10
  have hr0 : 0 ≤ Real.exp (-10 / R) := (Real.exp_pos _).le
  have hr_lt1 : Real.exp (-10 / R) < 1 := Real.exp_lt_one_iff.mpr (by rw [hneg]; linarith only [hx_pos])
  have h1mr_ge : 5 / R ≤ 1 - Real.exp (-10 / R) := by
    have hex : 1 + 10 / R ≤ Real.exp (10 / R) := by linarith only [Real.add_one_le_exp (10 / R)]
    have hinv : Real.exp (-10 / R) ≤ 1 / (1 + 10 / R) := by
      rw [hneg, Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hex
    have h2 : 1 / (1 + 10 / R) ≤ 1 - (10 / R) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_nonneg hx_pos.le (show 0 ≤ 1 - 10 / R by linarith only [hx_le])
      linarith only [this]
    linarith only [hinv, h2, show 5 / R = (10 / R) / 2 by ring]
  set d0 : ℕ := Nat.floor (90 * R)
  have hd0_ge : 80 * R ≤ (d0 : ℝ) := by
    have := Nat.lt_floor_add_one (90 * R); linarith only [this, hR]
  have hpow_eq : ∀ j : ℕ, Real.exp (-10 / R) ^ j = Real.exp (-(10 * (j : ℝ) / R)) := by
    intro j; rw [← Real.exp_natCast_mul]; congr 1; ring
  have hterm : ∀ i ∈ S, Real.exp (-10 * |(i : ℝ) - s| / R) ≤ Real.exp 1 * Real.exp (-10 / R) ^ (f i) := by
    intro i hi
    rw [hpow_eq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hdiv := mul_le_mul_of_nonneg_left (hf_bd i hi).1 hx_pos.le
    linarith only [hdiv, hx_le, show 10 * (f i : ℝ) / R = 10 / R * (f i : ℝ) by ring,
      show -10 * |(i : ℝ) - s| / R = -(10 / R * |(i : ℝ) - s|) by ring]
  set M_max := (S.image f).sup id + 1
  have hsub_img : S.image f ⊆ Finset.Ico d0 M_max := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    refine Finset.mem_Ico.mpr ⟨?_, Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)⟩
    have h1 : (d0 : ℝ) ≤ (f i : ℝ) := (Nat.floor_le (by positivity)).trans (hf_bd i hi).2
    exact_mod_cast h1
  have hsum_img : ∑ x ∈ S.image f, Real.exp (-10 / R) ^ x
      ≤ Real.exp (-10 / R) ^ d0 / (1 - Real.exp (-10 / R)) := by
    calc _ ≤ ∑ x ∈ Finset.Ico d0 M_max, Real.exp (-10 / R) ^ x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => pow_nonneg hr0 _
      _ = ∑ j ∈ Finset.range (M_max - d0), Real.exp (-10 / R) ^ d0 * Real.exp (-10 / R) ^ j := by
          rw [Finset.sum_Ico_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ => pow_add _ d0 j
      _ = Real.exp (-10 / R) ^ d0 * ∑ j ∈ Finset.range (M_max - d0), Real.exp (-10 / R) ^ j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-10 / R) ^ d0 * (1 / (1 - Real.exp (-10 / R))) :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub hr0 hr_lt1 _) (pow_nonneg hr0 _)
      _ = Real.exp (-10 / R) ^ d0 / (1 - Real.exp (-10 / R)) := by ring
  have hexp_d0 : Real.exp 1 * Real.exp (-10 / R) ^ d0 ≤ 1 / 20 := by
    rw [hpow_eq, ← Real.exp_add]
    have h2 : 1 + -(10 * (d0 : ℝ) / R) ≤ -100 := by
      have : 800 ≤ 10 * (d0 : ℝ) / R := by rw [le_div_iff₀ hR_pos]; linarith only [hd0_ge]
      linarith only [this]
    calc Real.exp (1 + -(10 * (d0 : ℝ) / R)) ≤ Real.exp (-100) := Real.exp_le_exp.mpr h2
      _ ≤ 1 / 20 := by
          rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 100) (by norm_num)]
          linarith only [Real.add_one_le_exp (100 : ℝ)]
  calc ∑ i ∈ S, Real.exp (-10 * |(i : ℝ) - s| / R)
      ≤ ∑ i ∈ S, Real.exp 1 * Real.exp (-10 / R) ^ (f i) := Finset.sum_le_sum hterm
    _ = Real.exp 1 * ∑ i ∈ S, Real.exp (-10 / R) ^ (f i) := (Finset.mul_sum _ _ _).symm
    _ = Real.exp 1 * ∑ x ∈ S.image f, Real.exp (-10 / R) ^ x := by rw [Finset.sum_image hf_inj]
    _ ≤ Real.exp 1 * (Real.exp (-10 / R) ^ d0 / (1 - Real.exp (-10 / R))) :=
        mul_le_mul_of_nonneg_left hsum_img (Real.exp_pos 1).le
    _ = (Real.exp 1 * Real.exp (-10 / R) ^ d0) / (1 - Real.exp (-10 / R)) := by ring
    _ ≤ (1 / 20 : ℝ) / (5 / R) := div_le_div₀ (by norm_num) hexp_d0 (by positivity) h1mr_ge
    _ = R / 100 := by field_simp; norm_num

section HistMoment

variable {n k a ilo c₀ mcap r v l : ℕ} {L H q q' s S : ℝ} {π π₀ : ℕ → ℝ} {m : ℕ → ℕ}

/-- Pointwise bound in the tail `|i - s| > 100 √H`. -/
lemma MatchFacts.expMoment_pt (F : HiFacts n k L H q s a ilo c₀ mcap)
    (M : MatchFacts n k L H q s S a mcap r v l π π₀) (hq'_le : q' ≤ (1001 / 1000 : ℝ) * q)
    {i : ℕ} (hi : i ∈ Finset.Icc ilo (a - 2)) (hd_gt : 100 * Real.sqrt H < |(i : ℝ) - s|)
    (hfl : ∀ i ∈ Finset.Icc ilo (a - 2), i ≠ c₀ → i ≠ c₀ + 1 → m i = Nat.floor ((l : ℝ) * π i)) :
    (m i : ℝ) * Real.exp (20 * q' * |(i : ℝ) - s|)
      ≤ (k : ℝ) * (1 / Real.sqrt H) * Real.exp (-10 * |(i : ℝ) - s| / Real.sqrt H) := by
  obtain ⟨hR, hRR⟩ := F.sqrtH
  have hH_pos := F.hH_pos
  have hk_pos := F.hk_pos
  have hq_pos := F.hq_pos
  have hqH : q * H = 1 := by rw [F.hq_eq]; exact one_div_mul_cancel hH_pos.ne'
  have hne : i ≠ c₀ ∧ i ≠ c₀ + 1 := by
    rw [← not_or]
    intro hc
    linarith only [F.near hc, hd_gt, hR]
  have hi_half : S / 2 ≤ (i : ℝ) := by
    have h1 : (ilo : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    linarith only [h1, F.hilo99, M.hd_hi, F.hs_lo, F.hHL, F.hL36]
  have hm_le : (m i : ℝ) ≤ (k : ℝ) * ((1 / Real.sqrt H) * Real.exp (-q * ((i : ℝ) - S) ^ 2 / 4 + 12)) := by
    rw [hfl i hi hne.1 hne.2]
    exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg l) (M.hπ_pos i).le)).trans
      (mul_le_mul M.hl_le (M.hgauss2 i (Finset.mem_Icc.mp hi).2 hi_half) (M.hπ_pos i).le hk_pos.le)
  have hdS : (99 / 100 : ℝ) * |(i : ℝ) - s| ≤ |(i : ℝ) - S| := by
    have h1 := abs_sub_abs_le_abs_sub ((i : ℝ) - s) ((i : ℝ) - S)
    have h2 : |(i : ℝ) - s - ((i : ℝ) - S)| ≤ 1 / 100 := by
      rw [show (i : ℝ) - s - ((i : ℝ) - S) = S - s by ring, abs_le]
      constructor <;> linarith only [M.hd_lo, M.hd_hi]
    linarith only [h1, h2, hd_gt, hR]
  have hsqS : ((99 / 100 : ℝ) * |(i : ℝ) - s|) ^ 2 ≤ ((i : ℝ) - S) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hdS 2; rwa [sq_abs] at this
  generalize |(i : ℝ) - s| = d at *
  generalize ((i : ℝ) - S) ^ 2 = Y at *
  generalize Real.sqrt H = R at *
  have hR_pos : 0 < R := by linarith only [hR]
  have hd_pos : 0 < d := by linarith only [hd_gt, hR_pos]
  -- everything in units of `x = d / R ≥ 100`, with `q = 1 / R²`
  have hx100 : 100 ≤ d / R := by rw [le_div_iff₀ hR_pos]; exact hd_gt.le
  have hqd2 : q * d ^ 2 = (d / R) ^ 2 := by
    rw [F.hq_eq, ← hRR]; field_simp
  have hqd : q * d ≤ (d / R) / 100 := by
    have h1 : q * d = (d / R) * (1 / R) := by rw [F.hq_eq, ← hRR]; field_simp
    have h2 : 1 / R ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hR])
    rw [h1]
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ d / R by positivity)
    linarith only [this]
  have hqY := mul_le_mul_of_nonneg_left hsqS hq_pos.le
  have hq'd := mul_le_mul_of_nonneg_right hq'_le hd_pos.le
  have hexp_sum : -q * Y / 4 + 12 + 20 * q' * d ≤ -10 * d / R := by
    have h3 := mul_le_mul_of_nonneg_right hx100 (show 0 ≤ d / R by positivity)
    have h4 : -10 * d / R = -10 * (d / R) := by ring
    rw [h4]
    linarith only [h3, hqY, hqd2, hqd, hq'd, hx100]
  calc (m i : ℝ) * Real.exp (20 * q' * d)
      ≤ ((k : ℝ) * ((1 / R) * Real.exp (-q * Y / 4 + 12))) * Real.exp (20 * q' * d) :=
        mul_le_mul_of_nonneg_right hm_le (Real.exp_pos _).le
    _ = (k : ℝ) * (1 / R) * Real.exp (-q * Y / 4 + 12 + 20 * q' * d) := by
        rw [Real.exp_add (-q * Y / 4 + 12)]; ring
    _ ≤ (k : ℝ) * (1 / R) * Real.exp (-10 * d / R) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_sum) (by positivity)

/-- Histogram part of the exponential moment. -/
lemma MatchFacts.expMoment_hist (F : HiFacts n k L H q s a ilo c₀ mcap)
    (M : MatchFacts n k L H q s S a mcap r v l π π₀) (hq'_pos : 0 < q') (hq'_le : q' ≤ (1001 / 1000 : ℝ) * q)
    (hsum_l : ∑ i ∈ Finset.Icc ilo (a - 2), m i = l)
    (hfl : ∀ i ∈ Finset.Icc ilo (a - 2), i ≠ c₀ → i ≠ c₀ + 1 → m i = Nat.floor ((l : ℝ) * π i)) :
    ∑ i ∈ Finset.Icc ilo (a - 2), (m i : ℝ) * Real.exp (20 * q' * |(i : ℝ) - s|) ≤ (6 / 5 : ℝ) * (k : ℝ) := by
  obtain ⟨hR, hRR⟩ := F.sqrtH
  have hH_pos := F.hH_pos
  have hk_pos := F.hk_pos
  have hc_lo := F.hc_lo
  have hc_hi := F.hc_hi
  have hpt : ∀ i ∈ Finset.Icc ilo (a - 2), 100 * Real.sqrt H < |(i : ℝ) - s| →
      (m i : ℝ) * Real.exp (20 * q' * |(i : ℝ) - s|)
        ≤ (k : ℝ) * (1 / Real.sqrt H) * Real.exp (-10 * |(i : ℝ) - s| / Real.sqrt H) :=
    fun i hi hd => M.expMoment_pt F hq'_le hi hd hfl
  have hR_pos : 0 < Real.sqrt H := by linarith only [hR]
  have hqR : q * Real.sqrt H ≤ 1 / (10 : ℝ) ^ 12 := by
    have h1 : q * Real.sqrt H = 1 / Real.sqrt H := by
      rw [F.hq_eq, eq_div_iff hR_pos.ne', mul_assoc, hRR]; exact one_div_mul_cancel hH_pos.ne'
    rw [h1]; exact one_div_le_one_div_of_le (by positivity) hR
  generalize Real.sqrt H = R at *
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc ilo (a - 2)) (fun i : ℕ => |(i : ℝ) - s| ≤ 100 * R)]
  have hMid : ∑ i ∈ (Finset.Icc ilo (a - 2)).filter (fun i : ℕ => |(i : ℝ) - s| ≤ 100 * R),
      (m i : ℝ) * Real.exp (20 * q' * |(i : ℝ) - s|) ≤ (11 / 10 : ℝ) * (k : ℝ) := by
    have hpt1 : ∀ i ∈ (Finset.Icc ilo (a - 2)).filter (fun i : ℕ => |(i : ℝ) - s| ≤ 100 * R),
        (m i : ℝ) * Real.exp (20 * q' * |(i : ℝ) - s|) ≤ (11 / 10 : ℝ) * (m i : ℝ) := by
      intro i hi
      have hd := (Finset.mem_filter.mp hi).2
      have harg : 20 * q' * |(i : ℝ) - s| ≤ 1 / 100 := by
        have h1 := mul_le_mul hq'_le hd (abs_nonneg _) (mul_nonneg (by norm_num) F.hq_pos.le)
        linarith only [h1, hqR]
      have harg0 : 0 ≤ 20 * q' * |(i : ℝ) - s| := by positivity
      have h2 := exp_le_one_add_add_sq harg0 (by linarith only [harg])
      have h3 := mul_le_mul harg harg harg0 (by norm_num)
      have h4 : Real.exp (20 * q' * |(i : ℝ) - s|) ≤ 11 / 10 := by linarith only [h2, h3, harg]
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
    calc _ ≤ ∑ i ∈ (Finset.Icc ilo (a - 2)).filter (fun i : ℕ => |(i : ℝ) - s| ≤ 100 * R),
              (11 / 10 : ℝ) * (m i : ℝ) := Finset.sum_le_sum hpt1
      _ = (11 / 10 : ℝ) * ∑ i ∈ (Finset.Icc ilo (a - 2)).filter (fun i : ℕ => |(i : ℝ) - s| ≤ 100 * R),
              (m i : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (11 / 10 : ℝ) * ∑ i ∈ Finset.Icc ilo (a - 2), (m i : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => Nat.cast_nonneg _) (by norm_num)
      _ = (11 / 10 : ℝ) * (l : ℝ) := by rw [← Nat.cast_sum, hsum_l]
      _ ≤ (11 / 10 : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left M.hl_le (by norm_num)
  have hTail : ∑ i ∈ (Finset.Icc ilo (a - 2)).filter (fun i : ℕ => ¬ |(i : ℝ) - s| ≤ 100 * R),
      (m i : ℝ) * Real.exp (20 * q' * |(i : ℝ) - s|) ≤ (1 / 50 : ℝ) * (k : ℝ) := by
    have hdT : ∀ i ∈ (Finset.Icc ilo (a - 2)).filter (fun i : ℕ => ¬ |(i : ℝ) - s| ≤ 100 * R),
        100 * R < |(i : ℝ) - s| := fun i hi => not_le.mp (Finset.mem_filter.mp hi).2
    have hstep : ∑ i ∈ (Finset.Icc ilo (a - 2)).filter (fun i : ℕ => ¬ |(i : ℝ) - s| ≤ 100 * R),
        (m i : ℝ) * Real.exp (20 * q' * |(i : ℝ) - s|)
        ≤ ∑ i ∈ (Finset.Icc ilo (a - 2)).filter (fun i : ℕ => ¬ |(i : ℝ) - s| ≤ 100 * R),
          (k : ℝ) * (1 / R) * Real.exp (-10 * |(i : ℝ) - s| / R) :=
      Finset.sum_le_sum fun i hi => hpt i (Finset.mem_filter.mp hi).1 (hdT i hi)
    generalize (Finset.Icc ilo (a - 2)).filter (fun i : ℕ => ¬ |(i : ℝ) - s| ≤ 100 * R) = Tl at *
    have hL_sum : ∑ i ∈ Tl.filter (fun i => i ≤ c₀), Real.exp (-10 * |(i : ℝ) - s| / R) ≤ R / 100 := by
      refine hist_geom_tail hR _ (fun i => c₀ - i) ?_ ?_
      · intro i₁ h₁ i₂ h₂ heq
        have h1 : i₁ ≤ c₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
        have h2 : i₂ ≤ c₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
        dsimp only at heq; omega
      · intro i hi
        have hfm := Finset.mem_filter.mp hi
        have hd_gt := hdT i hfm.1
        have hi_le : (i : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hfm.2
        rw [abs_of_nonpos (by linarith only [hc_hi, hi_le])] at hd_gt ⊢
        rw [Nat.cast_sub hfm.2]
        constructor <;> linarith only [hc_lo, hc_hi, hd_gt, hR]
    have hR_sum : ∑ i ∈ Tl.filter (fun i => ¬ i ≤ c₀), Real.exp (-10 * |(i : ℝ) - s| / R) ≤ R / 100 := by
      refine hist_geom_tail hR _ (fun i => i - c₀) ?_ ?_
      · intro i₁ h₁ i₂ h₂ heq
        have h1 : ¬ i₁ ≤ c₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
        have h2 : ¬ i₂ ≤ c₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
        dsimp only at heq; omega
      · intro i hi
        have hfm := Finset.mem_filter.mp hi
        have hd_gt := hdT i hfm.1
        have hi_gt : (c₀ : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast not_le.mp hfm.2
        rw [abs_of_nonneg (by linarith only [hc_lo, hi_gt])] at hd_gt ⊢
        rw [Nat.cast_sub (not_le.mp hfm.2).le]
        constructor <;> linarith only [hc_lo, hc_hi, hd_gt, hR]
    refine hstep.trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Tl (fun i => i ≤ c₀)]
    calc _ ≤ (k : ℝ) * (1 / R) * (R / 100 + R / 100) :=
          mul_le_mul_of_nonneg_left (add_le_add hL_sum hR_sum) (by positivity)
      _ = (1 / 50 : ℝ) * (k : ℝ) := by field_simp; norm_num
  linarith only [hMid, hTail, hk_pos]

/-- Matching part of the exponential moment. -/
lemma HiFacts.expMoment_match (F : HiFacts n k L H q s a ilo c₀ mcap)
    (hq'_le : q' ≤ (1001 / 1000 : ℝ) * q) {𝒮 : Finset (Finset (Fin n))}
    (hr : 𝒮.card ≤ mcap) (hW : ∀ W ∈ 𝒮, W.card = a ∨ W.card = a - 1) :
    ∑ W ∈ 𝒮, Real.exp (20 * q' * |(W.card : ℝ) - s|) ≤ (1 / 10 : ℝ) * (k : ℝ) := by
  have hH_pos := F.hH_pos
  have hL_pos := F.hL_pos
  have hk_pos := F.hk_pos
  have ha10 := F.ha10
  have hqH : q * H = 1 := by rw [F.hq_eq]; exact one_div_mul_cancel hH_pos.ne'
  have hpt_W : ∀ W ∈ 𝒮, Real.exp (20 * q' * |(W.card : ℝ) - s|) ≤ Real.exp 60 := by
    intro W hWm
    apply Real.exp_le_exp.mpr
    have hW_lo : (a : ℝ) - 1 ≤ (W.card : ℝ) := by
      have : a ≤ W.card + 1 := by have := hW W hWm; omega
      have h2 : (a : ℝ) ≤ (W.card : ℝ) + 1 := by exact_mod_cast this
      linarith only [h2]
    have hW_hi : (W.card : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast (by have := hW W hWm; omega : W.card ≤ a)
    have hW_diff : |(W.card : ℝ) - s| ≤ 5 * H / 2 := by
      rw [abs_le]; constructor <;> linarith only [F.ha_lo, F.ha_hi, hW_lo, hW_hi, F.hH24]
    have h1 := mul_le_mul hq'_le hW_diff (abs_nonneg _) (mul_nonneg (by norm_num) F.hq_pos.le)
    linarith only [h1, hqH]
  have hnk : (n : ℝ) ≤ (k : ℝ) * (2 * L ^ 2) := by
    have := mul_le_mul_of_nonneg_left F.hs_le hk_pos.le
    linarith only [this, F.hnk]
  have h3 := mul_le_mul_of_nonneg_right hnk (Real.exp_pos (-H)).le
  have he60 : Real.exp 60 ≤ L := by
    have h12 : Real.exp 60 = (Real.exp 12) ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h12]
    calc (Real.exp 12) ^ 5 ≤ (200000 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos _).le ov_exp12_le 5
      _ ≤ (10 : ℝ) ^ 36 := by norm_num
      _ ≤ L := F.hL36
  have h6 : L ^ 3 * Real.exp (-H) ≤ 1 / 20 := by
    refine (F.powE (j := 3) (by omega)).trans (F.invL.trans (by norm_num))
  have h7 := mul_le_mul_of_nonneg_left h6 hk_pos.le
  calc ∑ W ∈ 𝒮, Real.exp (20 * q' * |(W.card : ℝ) - s|)
      ≤ ∑ _W ∈ 𝒮, Real.exp 60 := Finset.sum_le_sum hpt_W
    _ = (𝒮.card : ℝ) * Real.exp 60 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) * (2 * L ^ 2) * Real.exp (-H)) * L :=
        mul_le_mul ((show (𝒮.card : ℝ) ≤ (mcap : ℝ) by exact_mod_cast hr).trans (F.hm_hi.trans h3)) he60
          (Real.exp_pos _).le (by positivity)
    _ = 2 * ((k : ℝ) * (L ^ 3 * Real.exp (-H))) := by ring
    _ ≤ (1 / 10 : ℝ) * (k : ℝ) := by linarith only [h7]

end HistMoment

/-- **Exponential Moment Bound for Near-Equal Pairs (`v3TwoLayerNear_oriented_sum_le` hypothesis):**
For any matching `𝒮 ∈ allTwoLayerMatchings n a m_cap`, its rounded histogram `m`, and any `q' > 0`
with `|q' - q| ≤ L^10 / n`, the full-partition class sizes satisfy
`(1 / k) * (∑_{i ∈ Icc i_lo (a - 2)} m i * exp(20 * q' * |i - s|) + ∑_{W ∈ 𝒮} exp(20 * q' * ||W| - s|)) ≤ 2`. -/
theorem twoLayerHist_expMoment_le {n k : ℕ} {p q' : ℝ}
    (hL : (10 : ℝ) ^ 36 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 24 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    (hq'_diff : |q' - v3q p| ≤ (v3L n) ^ 10 / (n : ℝ))
    {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p))
    {m : ℕ → ℕ}
    (hm : let a := v3ACut n p; let q := v3q p; let i_lo := v3TwoLayerILo n k p; let c₀ := Nat.floor ((n : ℝ) / (k : ℝ))
      let v_S := n - (matchingVerts 𝒮).card; let l_S := k - 𝒮.card; let π_S := v3PiExtrap (a - 2) q ((v_S : ℝ) / (l_S : ℝ))
      (∀ i, m i ≠ 0 → i_lo ≤ i ∧ i ≤ a - 2) ∧ (∑ i ∈ Finset.Icc i_lo (a - 2), m i = l_S) ∧
      (∀ i ∈ Finset.Icc i_lo (a - 2), i ≠ c₀ → i ≠ c₀ + 1 → m i = Nat.floor ((l_S : ℝ) * π_S i))) :
    let a := v3ACut n p
    let s := (n : ℝ) / (k : ℝ)
    let i_lo := v3TwoLayerILo n k p
    ((∑ i ∈ Finset.Icc i_lo (a - 2), (m i : ℝ) * Real.exp (20 * q' * |(i : ℝ) - s|))
      + ∑ W ∈ 𝒮, Real.exp (20 * q' * |(W.card : ℝ) - s|)) / (k : ℝ) ≤ 2 := by
  intro a s i_lo
  have F := hiFacts_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band
  have G := ovFacts_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band hq'_diff
  obtain ⟨hr, hy, hW⟩ := matching_sizes h𝒮
  have M := matchFacts_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band hr hy
  have h1 := M.expMoment_hist F G.hq'_pos G.hq'_le hm.2.1 hm.2.2
  have h2 := F.expMoment_match G.hq'_le hr hW
  rw [div_le_iff₀ F.hk_pos]
  linarith only [h1, h2, F.hk_pos]

/-! ### Part 5: Exact Multinomial Count of Histogram Colorings & Weight Ratio `c_𝒮` -/

/-- Exact number of ordered `l`-tuples `f : Fin l → Finset α` of pairwise disjoint subsets of `V`
whose union is `V` and whose cardinalities equal `sz c`: equals `V.card! / ∏ c, (sz c)!`. -/
lemma card_orderedPartitions_eq {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (l : ℕ) (V : Finset α) (sz : Fin l → ℕ),
      ∑ c : Fin l, sz c = V.card →
      (((Finset.univ : Finset (Fin l → Finset α)).filter fun f =>
          (∀ c, f c ⊆ V) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (f c₁) (f c₂)) ∧
          (Finset.univ.biUnion f = V) ∧ (∀ c, (f c).card = sz c)).card : ℝ)
        = (V.card.factorial : ℝ) / ∏ c : Fin l, ((sz c).factorial : ℝ) := by
  intro l
  induction l with
  | zero =>
    intro V sz hsum
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    have hV : V = ∅ := Finset.card_eq_zero.mp hsum.symm
    subst hV
    have hfilt : ((Finset.univ : Finset (Fin 0 → Finset α)).filter fun f =>
        (∀ c, f c ⊆ ∅) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (f c₁) (f c₂)) ∧
        (Finset.univ.biUnion f = ∅) ∧ (∀ c, (f c).card = sz c)) = Finset.univ := by
      ext f; simp
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    simp
  | succ l ih =>
    intro V sz hsum
    set sz' : Fin l → ℕ := fun c => sz c.succ
    have hsum_split : sz 0 + ∑ c : Fin l, sz' c = V.card := by
      rw [← Fin.sum_univ_succ]; exact hsum
    have hsz0_le : sz 0 ≤ V.card := by omega
    -- Fiber over `U = f 0 ∈ V.powersetCard (sz 0)`!
    let Good := (Finset.univ : Finset (Fin (l + 1) → Finset α)).filter fun f =>
        (∀ c, f c ⊆ V) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (f c₁) (f c₂)) ∧
        (Finset.univ.biUnion f = V) ∧ (∀ c, (f c).card = sz c)
    let GoodTail : Finset α → Finset (Fin l → Finset α) := fun U =>
        (Finset.univ : Finset (Fin l → Finset α)).filter fun g =>
          (∀ c, g c ⊆ V \ U) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (g c₁) (g c₂)) ∧
          (Finset.univ.biUnion g = V \ U) ∧ (∀ c, (g c).card = sz' c)
    have hcard_eq : Good.card = ∑ U ∈ V.powersetCard (sz 0), (GoodTail U).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun f _ => ⟨f 0, fun c => f c.succ⟩) ?_ ?_ ?_
      · intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨hsub, hdisj, hunion, hsz⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub 0, hsz 0⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
        · intro c x hx
          refine Finset.mem_sdiff.mpr ⟨hsub c.succ hx, ?_⟩
          exact Finset.disjoint_right.mp (hdisj 0 c.succ (Fin.succ_ne_zero c).symm) hx
        · intro c₁ c₂ hne
          exact hdisj c₁.succ c₂.succ (fun h => hne (Fin.succ_inj.mp h))
        · ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
          constructor
          · rintro ⟨c, hx⟩
            exact ⟨hsub c.succ hx, Finset.disjoint_right.mp (hdisj 0 c.succ (Fin.succ_ne_zero c).symm) hx⟩
          · rintro ⟨hxV, hnx0⟩
            have hx' : x ∈ Finset.univ.biUnion f := hunion.symm ▸ hxV
            rcases Finset.mem_biUnion.mp hx' with ⟨c, _, hxc⟩
            refine Fin.cases ?_ (fun c' => fun hxc' => ⟨c', hxc'⟩) c hxc
            intro hx0; exact (hnx0 hx0).elim
        · intro c; exact hsz c.succ
      · intro f₁ _ f₂ _ heq
        have h0 : f₁ 0 = f₂ 0 := congrArg Sigma.fst heq
        have ht : (fun c : Fin l => f₁ c.succ) = (fun c : Fin l => f₂ c.succ) := by
          have := Sigma.mk.inj_iff.mp heq
          exact eq_of_heq this.2
        ext c x
        refine Fin.cases ?_ (fun c' => ?_) c
        · rw [h0]
        · rw [congrFun ht c']
      · rintro ⟨U, g⟩ hUg
        rcases Finset.mem_sigma.mp hUg with ⟨hU, hg⟩
        rcases Finset.mem_powersetCard.mp hU with ⟨hUV, hUcard⟩
        rcases (Finset.mem_filter.mp hg).2 with ⟨hgsub, hgdisj, hgunion, hgsz⟩
        refine ⟨Fin.cons U g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro c; refine Fin.cases hUV (fun c' => (hgsub c').trans Finset.sdiff_subset) c
        · intro c₁ c₂ hne
          obtain rfl | ⟨c₁', rfl⟩ := Fin.eq_zero_or_eq_succ c₁ <;>
            obtain rfl | ⟨c₂', rfl⟩ := Fin.eq_zero_or_eq_succ c₂
          · exact (hne rfl).elim
          · exact Finset.disjoint_left.mpr fun x hxU hxg => (Finset.mem_sdiff.mp (hgsub c₂' hxg)).2 hxU
          · exact Finset.disjoint_right.mpr fun x hxU hxg => (Finset.mem_sdiff.mp (hgsub c₁' hxg)).2 hxU
          · exact hgdisj c₁' c₂' (fun h => hne (by rw [h]))
        · ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨c, hxc⟩
            refine Fin.cases (fun h => hUV h) (fun c' h => (Finset.mem_sdiff.mp (hgsub c' h)).1) c hxc
          · intro hxV
            by_cases hxU : x ∈ U
            · exact ⟨0, hxU⟩
            · have hx' : x ∈ Finset.univ.biUnion g := hgunion.symm ▸ Finset.mem_sdiff.mpr ⟨hxV, hxU⟩
              rcases Finset.mem_biUnion.mp hx' with ⟨c', _, hxc'⟩
              exact ⟨c'.succ, hxc'⟩
        · intro c; refine Fin.cases hUcard hgsz c
        · ext <;> simp
    rw [show (((Finset.univ : Finset (Fin (l + 1) → Finset α)).filter _).card : ℝ) = (Good.card : ℝ) from rfl,
      hcard_eq, Nat.cast_sum]
    have htail : ∀ U ∈ V.powersetCard (sz 0),
        ((GoodTail U).card : ℝ) = ((V.card - sz 0).factorial : ℝ) / ∏ c : Fin l, ((sz' c).factorial : ℝ) := by
      intro U hU
      rcases Finset.mem_powersetCard.mp hU with ⟨hUV, hUcard⟩
      have hcard_sdiff : (V \ U).card = V.card - sz 0 := by rw [Finset.card_sdiff_of_subset hUV, hUcard]
      have hsum' : ∑ c : Fin l, sz' c = (V \ U).card := by omega
      have hih := ih (V \ U) sz' hsum'
      rw [hcard_sdiff] at hih
      exact hih
    rw [Finset.sum_congr rfl htail, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
      Fin.prod_univ_succ]
    have hch : (V.card.choose (sz 0) : ℝ) * ((sz 0).factorial : ℝ) * ((V.card - sz 0).factorial : ℝ)
        = (V.card.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsz0_le
    have hf0 : ((sz 0).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfp : (∏ c : Fin l, ((sz' c).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun c _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    change _ * (_ / ∏ c : Fin l, ((sz' c).factorial : ℝ)) = _ / (_ * ∏ c : Fin l, ((sz' c).factorial : ℝ))
    rw [← hch]
    field_simp

/-- Exact number of vectors `sz : Fin l → ℕ` supported in `supp` whose multiplicity of each `t ∈ supp`
equals `m t`: equals `l! / ∏ t ∈ supp, (m t)!`. -/
lemma card_sizeVectors_eq :
    ∀ (supp : Finset ℕ) (l : ℕ) (m : ℕ → ℕ),
      ∑ t ∈ supp, m t = l →
      (((Fintype.piFinset fun _ : Fin l => supp).filter fun sz =>
          (∀ c, sz c ∈ supp) ∧ (∀ t ∈ supp, (Finset.univ.filter fun c => sz c = t).card = m t)).card : ℝ)
        = (l.factorial : ℝ) / ∏ t ∈ supp, ((m t).factorial : ℝ) := by
  intro supp
  induction supp using Finset.induction_on with
  | empty =>
    intro l m hsum
    simp only [Finset.sum_empty] at hsum
    subst hsum
    have hfilt : ((Fintype.piFinset fun _ : Fin 0 => (∅ : Finset ℕ)).filter fun sz =>
        (∀ c, sz c ∈ (∅ : Finset ℕ)) ∧ (∀ t ∈ (∅ : Finset ℕ), (Finset.univ.filter fun c => sz c = t).card = m t))
        = Finset.univ := by ext sz; simp
    rw [hfilt, Finset.card_univ]
    simp
  | @insert t₀ supp' ht₀ ih =>
    intro l m hsum
    rw [Finset.sum_insert ht₀] at hsum
    have hmt₀_le : m t₀ ≤ l := by omega
    -- Equivalently: count maps `sz : Fin l → ℕ` by picking `S = {c | sz c = t₀} ∈ univ.powersetCard (m t₀)`
    -- and an `Sᶜ`-indexed vector (bijecting `Sᶜ` with `Fin (l - m t₀)`)!
    -- Even cleaner: prove for ANY `Finset (Fin l)` `I` by generalizing `Fin l`? No, just use `Fintype.equivFin` on `{c : Fin l // c ∉ S}`!
    let Good := (Fintype.piFinset fun _ : Fin l => insert t₀ supp').filter fun sz =>
        (∀ c, sz c ∈ insert t₀ supp') ∧
        (∀ t ∈ insert t₀ supp', (Finset.univ.filter fun c => sz c = t).card = m t)
    let GoodRest : Finset (Fin l) → Finset (Fin (l - m t₀) → ℕ) := fun _ =>
        (Fintype.piFinset fun _ : Fin (l - m t₀) => supp').filter fun sz' =>
          (∀ c, sz' c ∈ supp') ∧
          (∀ t ∈ supp', (Finset.univ.filter fun c => sz' c = t).card = m t)
    have hcard_eq : Good.card = ((Finset.univ : Finset (Fin l)).powersetCard (m t₀)).card * (GoodRest ∅).card := by
      -- Fiber `Good` over `S = Finset.univ.filter (fun c => sz c = t₀)`:
      have hfib : Good.card = ∑ S ∈ (Finset.univ : Finset (Fin l)).powersetCard (m t₀),
          (Good.filter fun sz => Finset.univ.filter (fun c => sz c = t₀) = S).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext sz
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          constructor
          · intro hsz
            exact ⟨Finset.univ.filter (fun c => sz c = t₀), (Finset.mem_filter.mp hsz).2.2 t₀ (Finset.mem_insert_self t₀ supp'), hsz, rfl⟩
          · rintro ⟨_, _, hsz, _⟩; exact hsz
        · intro S₁ _ S₂ _ hne
          refine Finset.disjoint_left.mpr ?_
          intro sz h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hfib]
      have hconst : ∀ S ∈ (Finset.univ : Finset (Fin l)).powersetCard (m t₀),
          (Good.filter fun sz => Finset.univ.filter (fun c => sz c = t₀) = S).card = (GoodRest ∅).card := by
        intro S hS
        have hScard : S.card = m t₀ := (Finset.mem_powersetCard.mp hS).2
        have hcomp_card : Fintype.card {c : Fin l // c ∉ S} = l - m t₀ := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
        let e : {c : Fin l // c ∉ S} ≃ Fin (l - m t₀) := Fintype.equivFinOfCardEq hcomp_card
        refine Finset.card_bij (fun sz _ => fun i => sz (e.symm i).1) ?_ ?_ ?_
        · intro sz hsz
          rcases Finset.mem_filter.mp hsz with ⟨hG, hS_eq⟩
          rcases (Finset.mem_filter.mp hG).2 with ⟨hmem, hcnt⟩
          have hsub' : ∀ i, sz (e.symm i).1 ∈ supp' := by
            intro i
            have hmem' := hmem (e.symm i).1
            rcases Finset.mem_insert.mp hmem' with heq | h'
            · exfalso
              have hin : (e.symm i).1 ∈ Finset.univ.filter (fun c => sz c = t₀) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
              rw [hS_eq] at hin
              exact (e.symm i).2 hin
            · exact h'
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hsub', hsub', ?_⟩
          · intro t ht
            have hne_t : t ≠ t₀ := fun h => ht₀ (h ▸ ht)
            have hbij : (Finset.univ.filter fun i : Fin (l - m t₀) => sz (e.symm i).1 = t).card
                = (Finset.univ.filter fun c : Fin l => sz c = t).card := by
              refine Finset.card_bij (fun i _ => (e.symm i).1) ?_ ?_ ?_
              · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
              · intro i₁ _ i₂ _ heq; exact e.symm.injective (Subtype.ext heq)
              · intro c hc
                have hct : sz c = t := (Finset.mem_filter.mp hc).2
                have hc_nS : c ∉ S := by
                  rw [← hS_eq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hct]; exact hne_t
                exact ⟨e ⟨c, hc_nS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hct]⟩, by simp⟩
            rw [hbij]; exact hcnt t (Finset.mem_insert_of_mem ht)
        · intro sz₁ h₁ sz₂ h₂ heq
          have hS1 := (Finset.mem_filter.mp h₁).2
          have hS2 := (Finset.mem_filter.mp h₂).2
          ext c
          by_cases hc : c ∈ S
          · have h1 : sz₁ c = t₀ := by rw [← hS1] at hc; exact (Finset.mem_filter.mp hc).2
            have h2 : sz₂ c = t₀ := by rw [← hS2] at hc; exact (Finset.mem_filter.mp hc).2
            rw [h1, h2]
          · have h := congrFun heq (e ⟨c, hc⟩)
            simpa using h
        · intro sz' hsz'
          rcases (Finset.mem_filter.mp hsz').2 with ⟨hmem', hcnt'⟩
          let sz : Fin l → ℕ := fun c => if hc : c ∈ S then t₀ else sz' (e ⟨c, hc⟩)
          have hS_eq : Finset.univ.filter (fun c => sz c = t₀) = S := by
            ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, sz]
            by_cases hc : c ∈ S
            · simp [hc]
            · simp only [hc, ↓reduceDIte, iff_false]
              intro h; exact ht₀ (h ▸ hmem' (e ⟨c, hc⟩))
          have hsz_mem : ∀ c, sz c ∈ insert t₀ supp' := by
            intro c; dsimp only [sz]
            split_ifs with hc
            · exact Finset.mem_insert_self t₀ supp'
            · exact Finset.mem_insert_of_mem (hmem' _)
          refine ⟨sz, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr hsz_mem, hsz_mem, ?_⟩, hS_eq⟩, ?_⟩
          · intro t ht
            rcases Finset.mem_insert.mp ht with rfl | ht'
            · rw [hS_eq, hScard]
            · have hne_t : t ≠ t₀ := fun h => ht₀ (h ▸ ht')
              have hbij : (Finset.univ.filter fun c : Fin l => sz c = t).card
                  = (Finset.univ.filter fun i : Fin (l - m t₀) => sz' i = t).card := by
                refine Finset.card_bij (fun c hc => e ⟨c, by
                    intro hcS
                    have hct : sz c = t := (Finset.mem_filter.mp hc).2
                    dsimp only [sz] at hct; simp only [hcS, ↓reduceDIte] at hct
                    exact hne_t hct.symm⟩) ?_ ?_ ?_
                · intro c hc
                  have hct : sz c = t := (Finset.mem_filter.mp hc).2
                  have hcnS : c ∉ S := fun hcS => by
                    dsimp only [sz] at hct; simp only [hcS, ↓reduceDIte] at hct; exact hne_t hct.symm
                  dsimp only [sz] at hct; simp only [hcnS, ↓reduceDIte] at hct
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hct⟩
                · intro c₁ _ c₂ _ heq
                  exact congrArg Subtype.val (e.injective heq)
                · intro i hi
                  have hit : sz' i = t := (Finset.mem_filter.mp hi).2
                  refine ⟨(e.symm i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                  · dsimp only [sz]; simp [(e.symm i).2, hit]
                  · simp
              rw [hbij]; exact hcnt' t ht'
          · ext i; dsimp only [sz]; simp [(e.symm i).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    rw [show (((Fintype.piFinset fun _ : Fin l => insert t₀ supp').filter _).card : ℝ) = (Good.card : ℝ) from rfl,
      hcard_eq, Nat.cast_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hih := ih (l - m t₀) m (by omega)
    rw [show ((GoodRest ∅).card : ℝ) = ((l - m t₀).factorial : ℝ) / ∏ t ∈ supp', ((m t).factorial : ℝ) from hih,
      Finset.prod_insert ht₀]
    have hch : (l.choose (m t₀) : ℝ) * ((m t₀).factorial : ℝ) * ((l - m t₀).factorial : ℝ) = (l.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmt₀_le
    have hf0 : ((m t₀).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfp : (∏ t ∈ supp', ((m t).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hf0, hfp]
    linarith only [hch]

/-- Ordered `l`-colorings of a vertex subset `V ⊆ Fin n` with exact size histogram `m` supported on `supp`. -/
def histColorings {n : ℕ} (V : Finset (Fin n)) (l : ℕ) (supp : Finset ℕ) (m : ℕ → ℕ) :
    Finset (Fin l → Finset (Fin n)) :=
  (Finset.univ : Finset (Fin l → Finset (Fin n))).filter fun f =>
    (∀ c, f c ⊆ V) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (f c₁) (f c₂)) ∧
    (Finset.univ.biUnion f = V) ∧
    (∀ c, (f c).card ∈ supp) ∧
    (∀ t ∈ supp, (Finset.univ.filter fun c => (f c).card = t).card = m t)

/-- **Exact Multinomial Cardinality of `histColorings`:**
`|(histColorings V l supp m)| = (l! * V.card!) / ((∏ t ∈ supp, (m t)!) * (∏ t ∈ supp, (t!)^{m t}))`. -/
theorem histColorings_card {n l : ℕ} (V : Finset (Fin n)) (supp : Finset ℕ) (m : ℕ → ℕ)
    (hsum_l : ∑ t ∈ supp, m t = l) (hsum_v : ∑ t ∈ supp, t * m t = V.card) :
    ((histColorings V l supp m).card : ℝ)
      = (l.factorial : ℝ) * (V.card.factorial : ℝ)
          / ((∏ t ∈ supp, ((m t).factorial : ℝ)) * (∏ t ∈ supp, ((t.factorial : ℝ) ^ (m t)))) := by
  let SizeVecs := (Fintype.piFinset fun _ : Fin l => supp).filter fun sz =>
      (∀ c, sz c ∈ supp) ∧ (∀ t ∈ supp, (Finset.univ.filter fun c => sz c = t).card = m t)
  have hfib : (histColorings V l supp m).card = ∑ sz ∈ SizeVecs,
      ((Finset.univ : Finset (Fin l → Finset (Fin n))).filter fun f =>
        (∀ c, f c ⊆ V) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (f c₁) (f c₂)) ∧
        (Finset.univ.biUnion f = V) ∧ (∀ c, (f c).card = sz c)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun f _ => ⟨fun c => (f c).card, f⟩) ?_ ?_ ?_
    · intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨hsub, hdisj, hunion, hmem, hcnt⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hmem, hmem, hcnt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub, hdisj, hunion, fun _ => rfl⟩⟩
    · intro f₁ _ f₂ _ heq
      exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    · rintro ⟨sz, f⟩ hsf
      rcases Finset.mem_sigma.mp hsf with ⟨hsz, hf⟩
      rcases (Finset.mem_filter.mp hsz).2 with ⟨hmem, hcnt⟩
      rcases (Finset.mem_filter.mp hf).2 with ⟨hsub, hdisj, hunion, hcard⟩
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub, hdisj, hunion,
        fun c => hcard c ▸ hmem c, fun t ht => by
          have : (Finset.univ.filter fun c => (f c).card = t) = (Finset.univ.filter fun c => sz c = t) := by
            ext c; simp [hcard c]
          rw [this]; exact hcnt t ht⟩, ?_⟩
      refine Sigma.ext (funext hcard) (heq_of_eq rfl)
  rw [hfib, Nat.cast_sum]
  have hterm : ∀ sz ∈ SizeVecs,
      (((Finset.univ : Finset (Fin l → Finset (Fin n))).filter fun f =>
          (∀ c, f c ⊆ V) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (f c₁) (f c₂)) ∧
          (Finset.univ.biUnion f = V) ∧ (∀ c, (f c).card = sz c)).card : ℝ)
        = (V.card.factorial : ℝ) / ∏ t ∈ supp, ((t.factorial : ℝ) ^ (m t)) := by
    intro sz hsz
    rcases (Finset.mem_filter.mp hsz).2 with ⟨hmem, hcnt⟩
    have hsum_sz : ∑ c : Fin l, sz c = V.card := by
      have hfib_sum : ∑ c : Fin l, sz c = ∑ t ∈ supp, ∑ c ∈ Finset.univ.filter (fun c => sz c = t), sz c := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext c; simp [hmem c]
        · intro t₁ _ t₂ _ hne
          refine Finset.disjoint_left.mpr fun c h1 h2 => ?_
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hfib_sum]
      calc ∑ t ∈ supp, ∑ c ∈ Finset.univ.filter (fun c => sz c = t), sz c
          = ∑ t ∈ supp, ∑ _c ∈ Finset.univ.filter (fun c => sz c = t), t :=
            Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2
        _ = ∑ t ∈ supp, t * m t := Finset.sum_congr rfl fun t ht => by
            rw [Finset.sum_const, hcnt t ht, smul_eq_mul, mul_comm]
        _ = V.card := hsum_v
    rw [card_orderedPartitions_eq l V sz hsum_sz]
    congr 1
    have hfib_prod : ∏ c : Fin l, ((sz c).factorial : ℝ)
        = ∏ t ∈ supp, ∏ c ∈ Finset.univ.filter (fun c => sz c = t), ((sz c).factorial : ℝ) := by
      rw [← Finset.prod_biUnion]
      · congr 1; ext c; simp [hmem c]
      · intro t₁ _ t₂ _ hne
        refine Finset.disjoint_left.mpr fun c h1 h2 => ?_
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hfib_prod]
    refine Finset.prod_congr rfl fun t ht => ?_
    calc ∏ c ∈ Finset.univ.filter (fun c => sz c = t), ((sz c).factorial : ℝ)
        = ∏ _c ∈ Finset.univ.filter (fun c => sz c = t), (t.factorial : ℝ) :=
          Finset.prod_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
      _ = (t.factorial : ℝ) ^ (m t) := by rw [Finset.prod_const, hcnt t ht]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hSV := card_sizeVectors_eq supp l m hsum_l
  rw [show (SizeVecs.card : ℝ) = (l.factorial : ℝ) / ∏ t ∈ supp, ((m t).factorial : ℝ) from hSV]
  ring

/-- **Exact Fiber Cardinality (`l!`) Over Unordered Partitions:**
When `0 ∉ supp`, every `f ∈ histColorings V l supp m` is injective on `Fin l` (nonempty disjoint classes),
so the fiber `{f ∈ histColorings V l supp m | Finset.univ.image f = Π}` has cardinality `l!` whenever nonempty! -/
theorem histColorings_unordered_fiber_card {n l : ℕ} (V : Finset (Fin n)) (supp : Finset ℕ) (m : ℕ → ℕ)
    (h0 : 0 ∉ supp) (f₀ : Fin l → Finset (Fin n)) (hf₀ : f₀ ∈ histColorings V l supp m) :
    ((histColorings V l supp m).filter fun f => Finset.univ.image f = Finset.univ.image f₀).card
      = l.factorial := by
  have hinj₀ : Function.Injective f₀ := by
    intro c₁ c₂ heq
    by_contra hne
    have hdisj := (Finset.mem_filter.mp hf₀).2.2.1 c₁ c₂ hne
    have hne_emp : (f₀ c₁).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0' =>
      h0 (h0' ▸ (Finset.mem_filter.mp hf₀).2.2.2.2.1 c₁))
    rcases hne_emp with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hdisj hx (heq ▸ hx)
  have hf₀m := (Finset.mem_filter.mp hf₀).2
  have hcount : (Finset.univ : Finset (Equiv.Perm (Fin l))).card = l.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcount]
  symm
  refine Finset.card_bij (fun (π : Equiv.Perm (Fin l)) _ => f₀ ∘ π) ?_ ?_ ?_
  · intro π _
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro c; exact hf₀m.1 (π c)
    · intro c₁ c₂ hne; exact hf₀m.2.1 (π c₁) (π c₂) (fun h => hne (π.injective h))
    · rw [← hf₀m.2.2.1]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨c, h⟩ => ⟨π c, h⟩, fun ⟨c', h⟩ => ⟨π.symm c', by simpa using h⟩⟩
    · intro c; exact hf₀m.2.2.2.1 (π c)
    · intro t ht
      have hbij : (Finset.univ.filter fun c => ((f₀ ∘ π) c).card = t).card
          = (Finset.univ.filter fun c' => (f₀ c').card = t).card := by
        refine Finset.card_bij (fun c _ => π c)
          (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
          (fun _ _ _ _ h => π.injective h)
          (fun c' hc' => ⟨π.symm c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hc').2⟩, by simp⟩)
      rw [hbij]; exact hf₀m.2.2.2.2 t ht
    · ext U
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨c, h⟩ => ⟨π c, h⟩, fun ⟨c', h⟩ => ⟨π.symm c', by simpa using h⟩⟩
  · intro π₁ _ π₂ _ heq
    exact Equiv.ext fun c => hinj₀ (congrFun heq c)
  · intro f hf
    have hfm := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    have himg := (Finset.mem_filter.mp hf).2
    have hinj : Function.Injective f := by
      intro c₁ c₂ heq
      by_contra hne
      have hdisj := hfm.2.1 c₁ c₂ hne
      have hne_emp : (f c₁).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0' =>
        h0 (h0' ▸ hfm.2.2.2.1 c₁))
      rcases hne_emp with ⟨x, hx⟩
      exact Finset.disjoint_left.mp hdisj hx (heq ▸ hx)
    have hmem : ∀ c : Fin l, ∃ c' : Fin l, f₀ c' = f c := by
      intro c
      have h1 : f c ∈ Finset.univ.image f₀ := himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ c)
      rcases Finset.mem_image.mp h1 with ⟨c', _, hc'⟩
      exact ⟨c', hc'⟩
    choose g hg using hmem
    have hg_inj : Function.Injective g := fun c₁ c₂ h => hinj (by rw [← hg c₁, ← hg c₂, h])
    exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), Finset.mem_univ _, funext hg⟩

/-- Normalized unordered-partition probability `φ_𝒮 = |histColorings V_𝒮 l_𝒮 supp m| / l_𝒮! * exp(-q * F_𝒮)`. -/
noncomputable def twoLayerPhi {n : ℕ} (p : ℝ) (V : Finset (Fin n)) (l : ℕ) (supp : Finset ℕ) (m : ℕ → ℕ) : ℝ :=
  ((histColorings V l supp m).card : ℝ) / (l.factorial : ℝ)
    * Real.exp (-v3q p * (∑ t ∈ supp, m t * t.choose 2 : ℕ))

section HistWeight

variable {n k a ilo c₀ mcap r v l : ℕ} {L H q s S : ℝ} {π π₀ : ℕ → ℝ} {m : ℕ → ℕ}

/-- Number of sizes in the band: `a - 1 - ilo ≤ 25 √(H L)`. -/
lemma HiFacts.band_card (F : HiFacts n k L H q s a ilo c₀ mcap) :
    ((Finset.Icc ilo (a - 2)).card : ℝ) ≤ 25 * Real.sqrt (H * L) := by
  have h1 := F.hilo_c
  have h2 := F.hc_a
  have h3 := F.ha10
  have hcard : (Finset.Icc ilo (a - 2)).card + ilo ≤ a := by rw [Nat.card_Icc]; omega
  have hcardR : ((Finset.Icc ilo (a - 2)).card : ℝ) + (ilo : ℝ) ≤ (a : ℝ) := by exact_mod_cast hcard
  linarith only [hcardR, F.hilo_lo, F.ha_hi, F.hR_ge, F.hH24]

/-- Entropy bound for the rounded histogram against the tilted weights. -/
lemma MatchFacts.entropy (F : HiFacts n k L H q s a ilo c₀ mcap)
    (M : MatchFacts n k L H q s S a mcap r v l π π₀)
    (hsum_l : ∑ i ∈ Finset.Icc ilo (a - 2), m i = l)
    (hfl : ∀ i ∈ Finset.Icc ilo (a - 2), i ≠ c₀ → i ≠ c₀ + 1 → m i = Nat.floor ((l : ℝ) * π i))
    (h0 : |(m c₀ : ℝ) - (l : ℝ) * π c₀| ≤ L ^ 5)
    (h1 : |(m (c₀ + 1) : ℝ) - (l : ℝ) * π (c₀ + 1)| ≤ L ^ 5) :
    (∑ t ∈ Finset.Icc ilo (a - 2), (Real.log ((m t).factorial : ℝ) - (m t : ℝ) * Real.log (π t)))
        - Real.log (l.factorial : ℝ) ≤ 60 * L * Real.sqrt (H * L) := by
  have hL_pos := F.hL_pos
  have hL36 := F.hL36
  have hn_pos := F.hn_pos
  have hl_pos : 0 < (l : ℝ) := by linarith only [M.hl_ge, F.hk_pos]
  have hcard := F.band_card
  have hR_big : (10 : ℝ) ^ 24 ≤ Real.sqrt (H * L) := F.hH24.trans F.hR_ge
  generalize Real.sqrt (H * L) = R at *
  have hsum_m_eq : ∑ t ∈ Finset.Icc ilo (a - 2), (m t : ℝ) = (l : ℝ) := by exact_mod_cast hsum_l
  have hlogn : Real.log ((n : ℝ) + 1) ≤ L + 1 := by
    have h2 : (n : ℝ) + 1 ≤ Real.exp (L + 1) := by
      rw [Real.exp_add, F.hLn]
      have h3 : 1 ≤ (n : ℝ) := by rw [← F.hLn]; exact Real.one_le_exp hL_pos.le
      have h4 := mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) hn_pos.le
      linarith only [h3, h4]
    exact (Real.log_le_iff_le_exp (by positivity)).mpr h2
  -- the `x log(x / y)` part of each term is at most `(x - y) + 1`
  have hxy : ∀ t ∈ Finset.Icc ilo (a - 2), m t ≠ 0 →
      (m t : ℝ) * (Real.log (m t : ℝ) - Real.log ((l : ℝ) * π t)) ≤ ((m t : ℝ) - (l : ℝ) * π t) + 1 := by
    intro t ht hm0
    have hy_pos : 0 < (l : ℝ) * π t := mul_pos hl_pos (M.hπ_pos t)
    have hx_pos : (0 : ℝ) < (m t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    by_cases hc : t = c₀ ∨ t = c₀ + 1
    · have herr : |(m t : ℝ) - (l : ℝ) * π t| ≤ L ^ 5 := by rcases hc with rfl | rfl <;> assumption
      have hbig := M.center F hc
      generalize (l : ℝ) * π t = y at *
      generalize (m t : ℝ) = x at *
      have h2 := Real.log_le_sub_one_of_pos (div_pos hx_pos hy_pos)
      rw [Real.log_div hx_pos.ne' hy_pos.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hx_pos.le
      have h4 : x * (x / y - 1) = (x - y) + (x - y) ^ 2 / y := by field_simp; ring
      have h5 : (x - y) ^ 2 / y ≤ 1 := by
        rw [div_le_one hy_pos]
        have h6 := pow_le_pow_left₀ (abs_nonneg _) herr 2
        rw [sq_abs] at h6
        have h7 : L ^ 10 ≤ L ^ 20 := pow_le_pow_right₀ (by linarith only [hL36]) (by omega)
        linarith only [h6, h7, hbig, show (L ^ 5) ^ 2 = L ^ 10 by ring]
      linarith only [h3, h4, h5]
    · rw [not_or] at hc
      have hm := hfl t ht hc.1 hc.2
      have h2 := Nat.floor_le hy_pos.le
      have h3 := Nat.lt_floor_add_one ((l : ℝ) * π t)
      rw [← hm] at h2 h3
      have h4 := mul_nonpos_of_nonneg_of_nonpos hx_pos.le (sub_nonpos.mpr (Real.log_le_log hx_pos h2))
      linarith only [h3, h4]
  have hterm : ∀ t ∈ Finset.Icc ilo (a - 2),
      Real.log ((m t).factorial : ℝ) - (m t : ℝ) * Real.log (π t)
        ≤ (m t : ℝ) * (Real.log (l : ℝ) - 1) + ((m t : ℝ) - (l : ℝ) * π t) + 2 * L := by
    intro t ht
    have hmt_le : (m t : ℝ) ≤ (n : ℝ) := by
      have h2 : (m t : ℝ) ≤ (l : ℝ) := by
        exact_mod_cast hsum_l ▸ Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) ht
      exact h2.trans (M.hl_le.trans F.hk_le_n)
    have hlog_mt : Real.log ((m t : ℝ) + 1) ≤ L + 1 :=
      (Real.log_le_log (by positivity) (by linarith only [hmt_le])).trans hlogn
    have hst := log_factorial_le_nat_mul_log_sub (m t)
    by_cases hm0 : m t = 0
    · have hc : 0 ≤ ((m t : ℝ) - (l : ℝ) * π t) + 1 := by
        by_cases hc : t = c₀ ∨ t = c₀ + 1
        · exfalso
          have herr : |(m t : ℝ) - (l : ℝ) * π t| ≤ L ^ 5 := by rcases hc with rfl | rfl <;> assumption
          have hbig := M.center F hc
          have h2 := (abs_le.mp herr).1
          rw [hm0, Nat.cast_zero] at h2
          have h7 : L * L ^ 5 ≤ L ^ 20 := by
            have : L ^ 6 ≤ L ^ 20 := pow_le_pow_right₀ (by linarith only [hL36]) (by omega)
            linarith only [this, show L * L ^ 5 = L ^ 6 by ring]
          have h8 := mul_le_mul_of_nonneg_right (show 2 ≤ L by linarith only [hL36]) (show 0 ≤ L ^ 5 by positivity)
          have h9 : 0 < L ^ 5 := by positivity
          linarith only [h2, hbig, h7, h8, h9]
        · rw [not_or] at hc
          have h3 := Nat.lt_floor_add_one ((l : ℝ) * π t)
          rw [← hfl t ht hc.1 hc.2] at h3
          linarith only [h3]
      rw [hm0] at hc ⊢
      simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one, Nat.cast_zero, zero_mul, sub_zero, zero_add]
      rw [Nat.cast_zero] at hc
      linarith only [hc, hL36]
    · have h2 := hxy t ht hm0
      rw [Real.log_mul hl_pos.ne' (M.hπ_pos t).ne'] at h2
      linarith only [hst, h2, hlog_mt, hL36]
  have htail : (l : ℝ) * (1 - ∑ t ∈ Finset.Icc ilo (a - 2), π t) ≤ 1 := by
    have h2 := F.hilo_c
    have h3 := F.hc_a
    have hsplit : ∑ t ∈ Finset.range ilo, π t + ∑ t ∈ Finset.Icc ilo (a - 2), π t = 1 := by
      rw [← M.hsum, ← Finset.sum_union]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
      · refine Finset.disjoint_left.mpr fun i h4 h5 => ?_
        have h6 := Finset.mem_range.mp h4
        have h7 := (Finset.mem_Icc.mp h5).1
        omega
    refine le_trans ?_ (M.tail_lo F)
    refine mul_le_mul_of_nonneg_left ?_ hl_pos.le
    have h4 : ∑ t ∈ Finset.range ilo, π t ≤ ∑ t ∈ Finset.range ilo, (((a - 2) + 1 : ℕ) : ℝ) * π t :=
      Finset.sum_le_sum fun t _ => le_mul_of_one_le_left (M.hπ_pos t).le (by exact_mod_cast Nat.le_add_left 1 (a - 2))
    linarith only [h4, hsplit]
  have hsum := Finset.sum_le_sum hterm
  have hrhs : ∑ t ∈ Finset.Icc ilo (a - 2),
      ((m t : ℝ) * (Real.log (l : ℝ) - 1) + ((m t : ℝ) - (l : ℝ) * π t) + 2 * L)
      = ((l : ℝ) * Real.log (l : ℝ) - (l : ℝ)) + (l : ℝ) * (1 - ∑ t ∈ Finset.Icc ilo (a - 2), π t)
        + ((Finset.Icc ilo (a - 2)).card : ℝ) * (2 * L) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum_m_eq, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hrhs] at hsum
  have hfac := nat_mul_log_sub_le_log_factorial l
  have hc2 := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2 * L by positivity)
  have hLR : 1 ≤ L * R := one_le_mul_of_one_le_of_one_le (by linarith only [hL36]) (by linarith only [hR_big])
  linarith only [hsum, htail, hfac, hc2, hLR]

end HistWeight

/-- Exact weight ratio `w / φ = (∏ (m_t)! / π_t^{m_t}) / l!`. -/
lemma exp_v3SInt_div_twoLayerPhi {n A₀ v l : ℕ} {p : ℝ} (V : Finset (Fin n)) (supp : Finset ℕ) (m : ℕ → ℕ)
    (hV : V.card = v) (hsum_l : ∑ t ∈ supp, m t = l) (hsum_v : ∑ t ∈ supp, t * m t = v)
    (hν : 0 < v3SaddleNu A₀ (v3q p) ((v : ℝ) / (l : ℝ))) :
    0 < twoLayerPhi p V l supp m ∧
    Real.exp (v3SInt A₀ (v3q p) v l) / twoLayerPhi p V l supp m
      = (∏ t ∈ supp, ((m t).factorial : ℝ) / (v3PiExtrap A₀ (v3q p) ((v : ℝ) / (l : ℝ)) t) ^ (m t))
          / (l.factorial : ℝ) := by
  have hZ_pos : 0 < tiltedZ A₀ (v3SaddleNu A₀ (v3q p) ((v : ℝ) / (l : ℝ))) (v3q p) := tiltedZ_pos A₀ hν (v3q p)
  have hphi_card := histColorings_card V supp m hsum_l (by rw [hV]; exact hsum_v)
  have hfl : (0 : ℝ) < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfn : (0 : ℝ) < (v.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hp1 : 0 < ∏ t ∈ supp, ((m t).factorial : ℝ) :=
    Finset.prod_pos fun t _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hp2 : 0 < ∏ t ∈ supp, ((t.factorial : ℝ) ^ (m t)) :=
    Finset.prod_pos fun t _ => pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _
  have hphi_eq : twoLayerPhi p V l supp m
      = (v.factorial : ℝ) / ((∏ t ∈ supp, ((m t).factorial : ℝ)) * (∏ t ∈ supp, ((t.factorial : ℝ) ^ (m t))))
          * Real.exp (-v3q p * (∑ t ∈ supp, m t * t.choose 2 : ℕ)) := by
    unfold twoLayerPhi
    rw [hphi_card, hV]
    field_simp
  have hphi_pos : 0 < twoLayerPhi p V l supp m := by
    rw [hphi_eq]; positivity
  refine ⟨hphi_pos, ?_⟩
  have hw_eq : Real.exp (v3SInt A₀ (v3q p) v l)
      = (v.factorial : ℝ) / (l.factorial : ℝ)
        * ((tiltedZ A₀ (v3SaddleNu A₀ (v3q p) ((v : ℝ) / (l : ℝ))) (v3q p)) ^ l
          / (v3SaddleNu A₀ (v3q p) ((v : ℝ) / (l : ℝ))) ^ v) := by
    unfold v3SInt v3Legendre
    dsimp only
    rw [Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log hfn, Real.exp_log hfl,
      Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log hZ_pos, Real.exp_log hν]
  have hprod_π : ∏ t ∈ supp, (v3PiExtrap A₀ (v3q p) ((v : ℝ) / (l : ℝ)) t) ^ (m t)
      = ((v3SaddleNu A₀ (v3q p) ((v : ℝ) / (l : ℝ))) ^ v
          * Real.exp (-v3q p * (∑ t ∈ supp, m t * t.choose 2 : ℕ)))
          / ((tiltedZ A₀ (v3SaddleNu A₀ (v3q p) ((v : ℝ) / (l : ℝ))) (v3q p)) ^ l
            * ∏ t ∈ supp, ((t.factorial : ℝ) ^ (m t))) := by
    unfold v3PiExtrap tiltedWeight
    generalize v3SaddleNu A₀ (v3q p) ((v : ℝ) / (l : ℝ)) = ν at *
    generalize tiltedZ A₀ ν (v3q p) = Z at *
    have hterm : ∀ t ∈ supp, (ν ^ t / (t.factorial : ℝ) * Real.exp (-v3q p * ((t.choose 2 : ℕ) : ℝ)) / Z) ^ (m t)
        = (ν ^ (t * m t) * Real.exp (-v3q p * ((m t * t.choose 2 : ℕ) : ℝ)))
            / (Z ^ (m t) * (t.factorial : ℝ) ^ (m t)) := by
      intro t _
      have hexp : Real.exp (-v3q p * ((m t * t.choose 2 : ℕ) : ℝ))
          = (Real.exp (-v3q p * ((t.choose 2 : ℕ) : ℝ))) ^ (m t) := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      have hf : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hexp, div_pow, mul_pow, div_pow, ← pow_mul]
      field_simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← Real.exp_sum, hsum_l, hsum_v, ← Finset.mul_sum,
      Nat.cast_sum]
  rw [hw_eq, hphi_eq, Finset.prod_div_distrib, hprod_π]
  have hE := (Real.exp_pos (-v3q p * (∑ t ∈ supp, m t * t.choose 2 : ℕ))).ne'
  have hν' := (pow_pos hν v).ne'
  have hZ' := (pow_pos hZ_pos l).ne'
  have hfn' := hfn.ne'
  have hfl' := hfl.ne'
  have hp1' := hp1.ne'
  have hp2' := hp2.ne'
  generalize Real.exp (-v3q p * (∑ t ∈ supp, m t * t.choose 2 : ℕ)) = E at *
  generalize (v3SaddleNu A₀ (v3q p) ((v : ℝ) / (l : ℝ))) ^ v = N at *
  generalize (tiltedZ A₀ (v3SaddleNu A₀ (v3q p) ((v : ℝ) / (l : ℝ))) (v3q p)) ^ l = Z at *
  generalize ∏ t ∈ supp, ((m t).factorial : ℝ) = P₁ at *
  generalize ∏ t ∈ supp, ((t.factorial : ℝ) ^ (m t)) = P₂ at *
  field_simp

/-- **Exact Weight Ratio Bound (`c_𝒮 = w_𝒮 / φ_𝒮 ≤ exp(60 * L * √(H * L))`):**
Uniformly over all `𝒮 ∈ allTwoLayerMatchings n a m_cap` and histograms `m` satisfying the rounded-histogram
specification of `exists_twoLayerHist_all`, the ratio `w_𝒮 / φ_𝒮` satisfies
`0 < φ_𝒮` and `Real.exp (v3SInt (a - 2) (v3q p) v_𝒮 l_𝒮) / twoLayerPhi p V_𝒮 l_𝒮 supp m ≤ Real.exp (60 * L * √(H * L))`! -/
theorem twoLayerC_le {n k : ℕ} {p : ℝ}
    (hL : (10 : ℝ) ^ 36 ≤ v3L n)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hH_lo : max (10 ^ 24 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p)
    (hH_hi : v3H p ≤ v3L n / 2)
    (hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ))
    (hk1 : 1 ≤ k)
    (hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2)
    {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p))
    {m : ℕ → ℕ}
    (hm : let a := v3ACut n p; let q := v3q p; let i_lo := v3TwoLayerILo n k p; let c₀ := Nat.floor ((n : ℝ) / (k : ℝ))
      let v_S := n - (matchingVerts 𝒮).card; let l_S := k - 𝒮.card; let π_S := v3PiExtrap (a - 2) q ((v_S : ℝ) / (l_S : ℝ))
      (∀ i, m i ≠ 0 → i_lo ≤ i ∧ i ≤ a - 2) ∧ (∑ i ∈ Finset.Icc i_lo (a - 2), m i = l_S) ∧
      (∑ i ∈ Finset.Icc i_lo (a - 2), i * m i = v_S) ∧
      (∀ i ∈ Finset.Icc i_lo (a - 2), i ≠ c₀ → i ≠ c₀ + 1 → m i = Nat.floor ((l_S : ℝ) * π_S i)) ∧
      |(m c₀ : ℝ) - (l_S : ℝ) * π_S c₀| ≤ (v3L n) ^ 5 ∧
      |(m (c₀ + 1) : ℝ) - (l_S : ℝ) * π_S (c₀ + 1)| ≤ (v3L n) ^ 5) :
    let L := v3L n
    let H := v3H p
    let a := v3ACut n p
    let q := v3q p
    let i_lo := v3TwoLayerILo n k p
    let V_S := Finset.univ \ matchingVerts 𝒮
    let v_S := n - (matchingVerts 𝒮).card
    let l_S := k - 𝒮.card
    0 < twoLayerPhi p V_S l_S (Finset.Icc i_lo (a - 2)) m ∧
    Real.exp (v3SInt (a - 2) q v_S l_S) / twoLayerPhi p V_S l_S (Finset.Icc i_lo (a - 2)) m
      ≤ Real.exp (60 * L * Real.sqrt (H * L)) := by
  intro L H a q i_lo V_S v_S l_S
  have F := hiFacts_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band
  obtain ⟨hr, hy, -⟩ := matching_sizes h𝒮
  have M := matchFacts_of hL hp0 hp1 hH_lo hH_hi hL_n hk1 hk_band hr hy
  obtain ⟨-, hsum_l, hsum_v, hfl, h0, h1⟩ := hm
  have hVS_card : V_S.card = v_S := by
    dsimp only [V_S, v_S]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hν : 0 < v3SaddleNu (a - 2) q ((v_S : ℝ) / (l_S : ℝ)) := by
    refine (v3SaddleNu_spec (by have := F.ha10; dsimp only [a]; omega) q ?_ ?_).1
    · have h2 := M.hd_lo
      dsimp only [v_S, l_S]
      linarith only [h2, F.hs_lo, F.hHL, F.hL36]
    · have h2 := M.hd_hi
      dsimp only [v_S, l_S, a]
      rw [F.ha_c]
      linarith only [h2, F.ha_lo, F.hH24]
  obtain ⟨hphi_pos, hratio_eq⟩ := exp_v3SInt_div_twoLayerPhi (p := p) V_S (Finset.Icc i_lo (a - 2)) m
    hVS_card hsum_l hsum_v hν
  refine ⟨hphi_pos, ?_⟩
  have hratio_pos : 0 < Real.exp (v3SInt (a - 2) q v_S l_S)
      / twoLayerPhi p V_S l_S (Finset.Icc i_lo (a - 2)) m := div_pos (Real.exp_pos _) hphi_pos
  rw [← Real.log_le_iff_le_exp hratio_pos, hratio_eq]
  have hπ_pos := M.hπ_pos
  have hent := M.entropy F hsum_l hfl h0 h1
  have hterm_pos : ∀ t, 0 < ((m t).factorial : ℝ) / (v3PiExtrap (a - 2) q ((v_S : ℝ) / (l_S : ℝ)) t) ^ (m t) :=
    fun t => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (hπ_pos t) _)
  rw [Real.log_div (Finset.prod_pos fun t _ => hterm_pos t).ne'
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), Real.log_prod fun t _ => (hterm_pos t).ne']
  refine le_trans (le_of_eq ?_) hent
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Real.log_div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (pow_pos (hπ_pos t) _).ne', Real.log_pow]

end ChiGnpE2E
