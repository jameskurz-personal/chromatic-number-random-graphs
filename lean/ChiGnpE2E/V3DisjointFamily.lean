module

public import ChiGnpE2E.V3Saddle
public import ChiGnpE2E.Theorem15Part1LLNAndCLT
import Mathlib.Tactic

/-!
# Disjoint top classes and the binomial remainder

The expectation is over subsets of the *observed* family. Its parameter is the
tilted odds divided by one plus the tilted odds. No estimate for individual
point probabilities of the size of the observed family is used.

The comparison with independent trials is separate. A one-sided Janson
estimate on disjoint labelled families implies an additive bound for
arbitrary events. This gives the supply CLT in both graph models.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

variable {α : Type*} [DecidableEq α]

/-- First two moments of the size of a Bernoulli subfamily. -/
theorem v3_subfamily_moments (F : Finset α) (t : ℝ) :
    powersetExp F t (fun S => (S.card : ℝ)) = F.card * t ∧
    powersetExp F t (fun S => (S.card : ℝ) ^ 2) =
      F.card * t + F.card * ((F.card : ℝ) - 1) * t ^ 2 := by
  induction F using Finset.induction_on with
  | empty => simp [powersetExp, bernoulliWeight]
  | @insert a F ha ih =>
    have hcard : ∀ S ∈ F.powerset, ((insert a S).card : ℝ) = (S.card : ℝ) + 1 := by
      intro S hS
      rw [card_insert_of_notMem (show a ∉ S from fun h => ha (mem_powerset.mp hS h))]
      push_cast
      rfl
    have h₁ : powersetExp F t (fun S => ((insert a S).card : ℝ)) = F.card * t + 1 := by
      rw [← ih.1, ← sum_bernoulliWeight F t, powersetExp, powersetExp, ← sum_add_distrib]
      exact sum_congr rfl fun S hS => by rw [hcard S hS]; ring
    have h₂ : powersetExp F t (fun S => ((insert a S).card : ℝ) ^ 2) =
        powersetExp F t (fun S => (S.card : ℝ) ^ 2) +
          2 * powersetExp F t (fun S => (S.card : ℝ)) + 1 := by
      rw [← sum_bernoulliWeight F t, powersetExp, powersetExp, powersetExp, mul_sum,
        ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun S hS => by rw [hcard S hS]; ring
    rw [powersetExp_insert ha, powersetExp_insert ha, h₁, h₂, ih.1, ih.2, card_insert_of_notMem ha]
    push_cast
    constructor <;> ring

omit [DecidableEq α] in
/-- Exact binomial change of measure, including the exponential of the error. -/
theorem v3_binomial_change (F : Finset α) (f : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    (∑ S ∈ F.powerset, Real.exp (f S.card)) =
      Real.exp (f 0) * (1 + x) ^ F.card *
        powersetExp F (x / (1 + x)) (fun S =>
          Real.exp (f S.card - f 0 - S.card * Real.log x)) := by
  unfold powersetExp
  rw [mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hle := card_le_card (mem_powerset.mp hS)
  have h : 1 - x / (1 + x) = 1 / (1 + x) := by field_simp; ring
  have hp : (1 + x) ^ S.card * (1 + x) ^ (F.card - S.card) = (1 + x) ^ F.card := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  dsimp only
  rw [bernoulliWeight, h, div_pow, div_pow, one_pow, Real.exp_sub, Real.exp_sub,
    Real.exp_natCast_mul, Real.exp_log hx, ← hp]
  field_simp

/-- The logarithmic error is controlled by the expected absolute error.
The lower bound uses the tangent to exp at minus the mean absolute error. -/
theorem v3_log_average_exp (F : Finset α) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (e : Finset α → ℝ) (he : ∀ S ∈ F.powerset, |e S| ≤ 1) :
    |Real.log (powersetExp F t (fun S => Real.exp (e S)))| ≤
      2 * powersetExp F t (fun S => |e S|) := by
  let u := powersetExp F t (fun S => |e S|)
  have hu : 0 ≤ u := sum_nonneg fun S _ => mul_nonneg (bernoulliWeight_nonneg F ht ht' S)
    (abs_nonneg _)
  have hlo : Real.exp (-u) ≤ powersetExp F t (fun S => Real.exp (e S)) := by
    calc
      Real.exp (-u) = Real.exp (-u) * ((1 + u) * (∑ S ∈ F.powerset, bernoulliWeight F t S)
          - powersetExp F t (fun S => |e S|)) := by
            rw [sum_bernoulliWeight]; change _ = _ * ((1 + u) * 1 - u); ring
      _ ≤ _ := by
        rw [powersetExp, mul_sum, ← sum_sub_distrib, mul_sum, powersetExp]
        refine sum_le_sum fun S _ => ?_
        have h : 1 + u - |e S| ≤ Real.exp (e S + u) := by
          linarith [Real.add_one_le_exp (e S + u), neg_le_abs (e S)]
        have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (bernoulliWeight_nonneg F ht ht' S)
          (Real.exp_pos (-u)).le)
        rw [mul_assoc _ _ (Real.exp _), ← Real.exp_add, show -u + (e S + u) = e S by ring] at h'
        linarith only [h']
  have hhi : powersetExp F t (fun S => Real.exp (e S)) ≤ 1 + 2 * u := by
    dsimp only [u]
    rw [← sum_bernoulliWeight F t, powersetExp, powersetExp, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun S hS => ?_
    have h : Real.exp (e S) ≤ 1 + 2 * |e S| := by
      apply (Real.exp_le_exp.mpr (le_abs_self _)).trans
      apply (exp_le_one_add_add_sq (abs_nonneg _) (he S hS)).trans
      nlinarith [he S hS, abs_nonneg (e S)]
    linarith only [mul_le_mul_of_nonneg_left h (bernoulliWeight_nonneg F ht ht' S)]
  have hp := (Real.exp_pos _).trans_le hlo
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h := Real.log_le_log (Real.exp_pos _) hlo
    rw [Real.log_exp] at h
    change -(2 * u) ≤ _
    linarith
  · change _ ≤ 2 * u
    linarith [Real.log_le_sub_one_of_pos hp]

/-- Relative form of the remainder in (79). The bound retains the factor
`t = x / (1+x)` even for very small demand. -/
theorem v3_binomial_remainder (F : Finset α) (f : ℕ → ℝ) {x C : ℝ}
    (hx : 0 < x) (hC : 0 ≤ C)
    (hsmall : C * ((F.card : ℝ) + (F.card : ℝ) ^ 2) ≤ 1)
    (herr : ∀ r ≤ F.card, |f r - f 0 - r * Real.log x| ≤ C * ((r : ℝ) + (r : ℝ) ^ 2)) :
    let t := x / (1 + x)
    |Real.log (∑ S ∈ F.powerset, Real.exp (f S.card)) - f 0 - F.card * Real.log (1 + x)| ≤
      2 * C * (2 * F.card * t + (F.card * t) ^ 2) := by
  intro t
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity : 0 < 1 + x)).mpr (by linarith)
  let e (S : Finset α) := f S.card - f 0 - S.card * Real.log x
  have he : ∀ S ∈ F.powerset, |e S| ≤ 1 := by
    intro S hS
    have hle := card_le_card (mem_powerset.mp hS)
    exact (herr _ hle).trans (le_trans (by gcongr) hsmall)
  have hb := v3_log_average_exp F ht ht' e he
  have hpos : 0 < powersetExp F t (fun S => Real.exp (e S)) := by
    apply sum_pos
    · intro S _
      have hp : 0 < t := by unfold t; positivity
      have hp' : 0 < 1 - t := sub_pos.mpr ((div_lt_one (by positivity : 0 < 1 + x)).mpr (by linarith))
      unfold bernoulliWeight
      positivity
    · exact powerset_nonempty F
  rw [v3_binomial_change F f hx, Real.log_mul (by positivity) hpos.ne',
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
  change |f 0 + F.card * Real.log (1 + x) + Real.log (powersetExp F t (fun S => Real.exp (e S))) -
    f 0 - F.card * Real.log (1 + x)| ≤ _
  rw [show ∀ a b c : ℝ, a + b + c - a - b = c from fun _ _ _ => by ring]
  refine hb.trans ?_
  have hbound : powersetExp F t (fun S => |e S|) ≤ C * (powersetExp F t (fun S => (S.card : ℝ))
      + powersetExp F t (fun S => (S.card : ℝ) ^ 2)) := by
    unfold powersetExp
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun S hS => ?_
    rw [← mul_add, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (herr _ (card_le_card (mem_powerset.mp hS)))
      (bernoulliWeight_nonneg F ht ht' S)
  rw [(v3_subfamily_moments F t).1, (v3_subfamily_moments F t).2] at hbound
  linarith only [hbound, show 0 ≤ C * F.card * t ^ 2 by positivity]

/-- All independent sets at the exposed size. -/
noncomputable def v3Family {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℕ) :=
  (univ.powersetCard a).filter (isIndepSet G)

theorem v3Family_card {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℕ) :
    (v3Family G a).card = indepSetCount G a := rfl

/-- Exact event, including single-vertex intersections which do not occur in Δ. -/
def V3Disjoint {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℕ) : Prop :=
  Set.PairwiseDisjoint (v3Family G a : Set (Finset (Fin n))) id

private theorem v3_union_bound {Ω ι : Type*} (P : (Ω → Prop) → ℝ)
    (hmono : ∀ {U V}, (∀ x, U x → V x) → P U ≤ P V)
    (hzero : P (fun _ => False) = 0)
    (hadd : ∀ U V, P (fun x => U x ∨ V x) ≤ P U + P V)
    (B : Finset ι) (E : ι → Ω → Prop) :
    P (fun x => ∃ i ∈ B, E i x) ≤ ∑ i ∈ B, P (E i) := by
  induction B using Finset.induction_on with
  | empty => simp [hzero]
  | @insert i B hi ih =>
    rw [sum_insert hi]
    refine (hmono ?_).trans ((hadd (E i) (fun x => ∃ j ∈ B, E j x)).trans
      (add_le_add le_rfl ih))
    rintro x ⟨j, hj, h⟩
    rcases mem_insert.mp hj with rfl | hmem
    · exact Or.inl h
    · exact Or.inr ⟨j, hmem, h⟩

/-- Union bound over ordered pairs, grouped by the exact intersection size.
The kernel takes the number of forbidden edges, counting common edges once. -/
theorem v3_disjoint_bound {n : ℕ} (a : ℕ) (P : (SimpleGraph (Fin n) → Prop) → ℝ)
    (hmono : ∀ {U V}, (∀ x, U x → V x) → P U ≤ P V)
    (hzero : P (fun _ => False) = 0)
    (hadd : ∀ U V, P (fun x => U x ∨ V x) ≤ P U + P V)
    (K : ℕ → ℝ) (hK : ∀ B ⊆ edgePairs n, P (fun G => Disjoint B G.edgeFinset) = K B.card) :
    P (fun G => ¬ V3Disjoint G a) ≤ ∑ r ∈ Icc 1 (a - 1),
      (n.choose a : ℝ) * a.choose r * (n - a).choose (a - r) * K (2 * a.choose 2 - r.choose 2) := by
  let U := (univ : Finset (Fin n)).powersetCard a
  let V (r : ℕ) (S : Finset (Fin n)) := U.filter (fun T => (S ∩ T).card = r)
  let E (S T : Finset (Fin n)) (G : SimpleGraph (Fin n)) :=
    Disjoint (indepEdges S ∪ indepEdges T) G.edgeFinset
  have hsub : ∀ G : SimpleGraph (Fin n), ¬ V3Disjoint G a →
      ∃ r ∈ Icc 1 (a - 1), ∃ S ∈ U, ∃ T ∈ V r S, E S T G := by
    intro G hG
    unfold V3Disjoint Set.PairwiseDisjoint Set.Pairwise at hG
    push Not at hG
    obtain ⟨S, hS, T, hT, hne, hnd⟩ := hG
    obtain ⟨hSU, hSi⟩ := mem_filter.mp (mem_coe.mp hS)
    obtain ⟨hTU, hTi⟩ := mem_filter.mp (mem_coe.mp hT)
    have hc := (mem_powersetCard.mp hSU).2
    have hd := (mem_powersetCard.mp hTU).2
    have hlo : 0 < (S ∩ T).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hnd)
    have hhi : (S ∩ T).card < a := by
      by_contra! h
      exact hne ((eq_of_subset_of_card_le inter_subset_left (by omega : S.card ≤ (S ∩ T).card)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega : T.card ≤ (S ∩ T).card)))
    exact ⟨_, mem_Icc.mpr ⟨hlo, by omega⟩, S, hSU, T, mem_filter.mpr ⟨hTU, rfl⟩,
      disjoint_union_left.mpr ⟨(isIndepSet_iff_disjoint_edgeFinset G S).mp hSi,
        (isIndepSet_iff_disjoint_edgeFinset G T).mp hTi⟩⟩
  refine (hmono hsub).trans ((v3_union_bound P hmono hzero hadd _ _).trans ?_)
  refine sum_le_sum fun r _ => ?_
  refine (v3_union_bound P hmono hzero hadd _ _).trans ?_
  calc
    _ ≤ ∑ _S ∈ U, (a.choose r : ℝ) * (n - a).choose (a - r) *
        K (2 * a.choose 2 - r.choose 2) := by
      refine sum_le_sum fun S hS => ?_
      refine (v3_union_bound P hmono hzero hadd _ _).trans ?_
      have hc := (mem_powersetCard.mp hS).2
      have hterm : ∀ T ∈ V r S, P (E S T) = K (2 * a.choose 2 - r.choose 2) := by
        intro T hT
        obtain ⟨ht, hr⟩ := mem_filter.mp hT
        unfold E
        rw [hK _ (union_subset (indepEdges_subset_edgePairs _) (indepEdges_subset_edgePairs _)),
          card_union_indepEdges, hc, (mem_powersetCard.mp ht).2, hr, two_mul]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul,
        show (V r S).card = _ from card_powersetCard_inter_card_eq (ℓ := r) hc, Nat.cast_mul]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      simp only [U, card_powersetCard, card_univ, Fintype.card_fin]
      ring

theorem v3_disjoint_gnp {n : ℕ} (a : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    gnpProb n p (fun G => ¬ V3Disjoint G a) ≤ ∑ r ∈ Icc 1 (a - 1),
      (n.choose a : ℝ) * a.choose r * (n - a).choose (a - r) *
        (1 - p) ^ (2 * a.choose 2 - r.choose 2) := by
  refine v3_disjoint_bound a (gnpProb n p) (fun h => gnpProb_mono hp hp' h)
    (by simp [gnpProb]) (gnpProb_union_le hp hp') (fun j => (1 - p) ^ j) ?_
  intro B hB
  simpa using gnpProb_sub_edges p ∅ B (empty_subset _) hB (disjoint_empty_left _)

theorem v3_disjoint_gnm {n : ℕ} (a m : ℕ) :
    gnmProb n m (fun G => ¬ V3Disjoint G a) ≤ ∑ r ∈ Icc 1 (a - 1),
      (n.choose a : ℝ) * a.choose r * (n - a).choose (a - r) *
        (((n.choose 2 - (2 * a.choose 2 - r.choose 2)).choose m : ℝ) /
          ((n.choose 2).choose m : ℝ)) := by
  refine v3_disjoint_bound a (gnmProb n m) (fun h => gnmProb_mono n m h)
    (by simp [gnmProb]) (gnmProb_union_le n m)
    (fun j => ((n.choose 2 - j).choose m : ℝ) / ((n.choose 2).choose m : ℝ)) ?_
  intro B hB
  simpa using gnmProb_sub_edges (m := m) ∅ B (empty_subset _) hB (disjoint_empty_left _)
    (Nat.zero_le m)

/-- In the exposed case the weaker bound used by the conditional second
moment follows from small supply with room to spare. -/
theorem v3_exposed_supply :
    ∀ᶠ n : ℕ in atTop, ∀ μ : ℝ, μ ≤ Real.sqrt (n : ℝ) / v3L n ^ 4 →
      μ ≤ n / v3L n ^ 50 := by
  have h : Tendsto (fun n : ℕ => v3L n ^ 92 / n) atTop (𝓝 0) := by
    simpa [v3L] using tendsto_log_pow_div_rpow_zero 92 (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h.eventually (Iio_mem_nhds zero_lt_one), eventually_ge_atTop 2,
    tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hn hn2 hl
  intro μ hm
  change 0 < v3L n at hl
  rw [div_lt_one (by positivity)] at hn
  have hb : v3L n ^ 46 ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul]
    exact hn.le
  refine hm.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), show 50 = 46 + 4 by rfl, pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity)))
    (by positivity)

/-- K1 needs an explicit top multiplicity bound. Here the two rounding
indices are strictly below the cap, so the top count really is floored. -/
theorem v3_K1_multiplicity {m : ℕ → ℕ} {π : ℕ → ℝ} {b c i l : ℕ} {T : ℝ}
    (hi : i ≤ c) (hc : c + 1 < b)
    (hr : ∀ j ∈ Icc i b, j ≠ c → j ≠ c + 1 → m j = ⌊(l : ℝ) * π j⌋₊)
    (hp : 0 ≤ π b) (ht : l * π b ≤ 2 * (T + 1)) :
    (m b : ℝ) ≤ 2 * (T + 1) := by
  rw [hr b (mem_Icc.mpr ⟨by omega, le_rfl⟩) (by omega) (by omega)]
  exact (Nat.floor_le (by positivity)).trans ht

/-- The residual integer saddle after using r top classes. -/
noncomputable def v3Residual (n : ℕ) (p : ℝ) (k r : ℕ) : ℝ :=
  let a := v3ACut n p
  v3SInt (a - 1) (v3q p) (n - a * r) (k - r)

/-- Matching partition function, with the fixed-edge correction. -/
noncomputable def v3MatchingPot {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ) (k : ℕ) : ℝ :=
  let F := v3Family G (v3ACut n p)
  Real.log (∑ S ∈ F.powerset.filter (fun S : Finset (Finset (Fin n)) => Set.PairwiseDisjoint (S : Set (Finset (Fin n))) id),
    Real.exp (v3Residual n p k S.card)) - v3J0 n p

theorem v3_disjoint_pot {n : ℕ} {G : SimpleGraph (Fin n)} {p : ℝ} (k : ℕ)
    (hG : V3Disjoint G (v3ACut n p)) :
    v3MatchingPot G p k =
      Real.log (∑ S ∈ (v3Family G (v3ACut n p)).powerset,
        Real.exp (v3Residual n p k S.card)) - v3J0 n p := by
  unfold v3MatchingPot
  dsimp only
  rw [filter_true_of_mem]
  intro S hS
  exact Set.Pairwise.mono (fun _ hx => mem_powerset.mp hS hx) hG

/-- Summing the discrete removal errors gives the needed quadratic bound. -/
theorem v3_removal_sum {f : ℕ → ℝ} {x C : ℝ} {I : ℕ}
    (hs : ∀ r < I, |f (r+1) - f r - x| ≤ 2 * C * (r + 1 : ℝ)) :
    ∀ r ≤ I, |f r - f 0 - r * x| ≤ C * ((r : ℝ) + (r : ℝ)^2) := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    intro hr
    push_cast
    rw [show f (r + 1) - f 0 - ((r : ℝ) + 1) * x =
      (f r - f 0 - r * x) + (f (r+1) - f r - x) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (ih (by omega)) (hs r hr)).trans_eq (by ring))

/-- Disjoint-family expansion relative to the deterministic tilted potential.
The right side vanishes with the Bernoulli parameter. -/
theorem v3_disjoint_linearization {n : ℕ} {G : SimpleGraph (Fin n)} {p : ℝ} (k : ℕ)
    (hG : V3Disjoint G (v3ACut n p)) (hx : 0 < v3TildeRhoInt n p k) {C : ℝ} (hC : 0 ≤ C)
    (hsmall : C * ((indepSetCount G (v3ACut n p) : ℝ) +
      (indepSetCount G (v3ACut n p) : ℝ)^2) ≤ 1)
    (hs : ∀ r < indepSetCount G (v3ACut n p),
      |v3Residual n p k (r+1) - v3Residual n p k r - Real.log (v3TildeRhoInt n p k)| ≤
        2 * C * (r + 1 : ℝ)) :
    let I : ℝ := indepSetCount G (v3ACut n p)
    let t := v3TildeRhoInt n p k / (1 + v3TildeRhoInt n p k)
    |v3MatchingPot G p k - v3TiltedPot n p k -
      (I - v3Mu n p (v3ACut n p)) * Real.log (1 + v3TildeRhoInt n p k)| ≤
      2 * C * (2 * I * t + (I * t) ^ 2) := by
  intro I t
  have h := v3_binomial_remainder (v3Family G (v3ACut n p)) (v3Residual n p k)
    hx hC hsmall (v3_removal_sum hs)
  have h0 : v3Residual n p k 0 = v3SInt (v3ACut n p - 1) (v3q p) n k := by
    simp [v3Residual]
  rw [v3_disjoint_pot k hG, v3TiltedPot, ← h0]
  convert h using 2
  · rw [v3Family_card]
    dsimp only [I]
    ring
  · rfl

/-- Select either model. The edge count is frozen at floor(pN) in the
fixed-size model. Neither the center nor the width depends on this flag. -/
noncomputable def v3GraphLaw (fixed : Bool) (n : ℕ) (p : ℝ) :
    (SimpleGraph (Fin n) → Prop) → ℝ :=
  if fixed then gnmProb n ⌊p * n.choose 2⌋₊ else gnpProb n p

theorem v3_graph_law_transfer {p : ℕ → ℝ} (E : ∀ n, SimpleGraph (Fin n) → Prop)
    (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (hmean : Tendsto (fun n => p n * (n.choose 2 : ℝ)) atTop atTop)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hwin : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ M : ℕ,
      |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) →
      x - ε ≤ gnmProb n M (E n) ∧ gnmProb n M (E n) ≤ x + ε) :
    ∀ fixed, Tendsto (fun n => v3GraphLaw fixed n (p n) (E n)) atTop (𝓝 x) := by
  intro fixed
  have hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      x - ε ≤ v3GraphLaw fixed n (p n) (E n) ∧ v3GraphLaw fixed n (p n) (E n) ≤ x + ε := by
    cases fixed
    · exact v3_gnpProb_sandwich_of_gnmProb_window p E hp hmean le_rfl hx hx' hwin
    · intro ε hε
      filter_upwards [hwin ε hε, hmean.eventually_ge_atTop 1,
        tendsto_log_nat_atTop.eventually_ge_atTop 1] with n hw hm hl
      apply hw
      have hs : 1 ≤ Real.sqrt (p n * (n.choose 2 : ℝ)) := Real.one_le_sqrt.mpr hm
      have h1 : 1 ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) := one_le_mul_of_one_le_of_one_le hl hs
      refine le_trans ?_ h1
      rw [abs_le]
      constructor <;> linarith [Nat.floor_le (zero_le_one.trans hm),
        Nat.lt_floor_add_one (p n * (n.choose 2 : ℝ))]
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hb (ε/2) (by positivity)] with n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hn.1, hn.2]

/-- The signed fluctuation of the number of available top classes.
More supply lowers the number of colors. -/
noncomputable def v3SupplyNoise {n : ℕ} (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  let a := v3ACut n p
  (v3Mu n p a - indepSetCount G a) / Real.sqrt (v3Mu n p a)

noncomputable def v3Chi {n : ℕ} (G : SimpleGraph (Fin n)) : ℤ :=
  G.chromaticNumber.toNat

/-- The deterministic center is common to the two graph laws. -/
noncomputable def v3Prediction {n : ℕ} (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  v3ZCenter n p + v3Sigma n p * v3SupplyNoise p G

theorem v3_prediction_eq {n : ℕ} {p : ℝ} (G : SimpleGraph (Fin n))
    (hμ : 0 < v3Mu n p (v3ACut n p)) :
    v3Prediction p G = v3ZCenter n p -
      Real.log (1 + v3RhoProxy n p) / v3D n p *
        (indepSetCount G (v3ACut n p) - v3Mu n p (v3ACut n p)) := by
  unfold v3Prediction v3Sigma v3SupplyNoise
  dsimp only
  rw [div_mul_div_comm, mul_assoc, mul_div_mul_comm]
  field_simp [Real.sqrt_pos.mpr hμ]
  ring

def V3LayerMiss {n : ℕ} (p ε : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  (v3Chi G : ℝ) < v3Prediction p G - ε * (1 + v3Sigma n p) ∨
    v3Prediction p G + 1 + ε * (1 + v3Sigma n p) < (v3Chi G : ℝ)

private theorem v3_law_le {n : ℕ} {p : ℝ} (fixed : Bool) (hp : 0 ≤ p ∧ p ≤ 1)
    {P Q R : SimpleGraph (Fin n) → Prop} (h : ∀ G, P G → Q G ∨ R G) :
    v3GraphLaw fixed n p P ≤ v3GraphLaw fixed n p Q + v3GraphLaw fixed n p R := by
  cases fixed
  · exact (gnpProb_mono hp.1 hp.2 h).trans (gnpProb_union_le hp.1 hp.2 Q R)
  · exact (gnmProb_mono _ _ h).trans (gnmProb_union_le _ _ Q R)

/-- Integer CDF comparison. The strict upper test uses the integer gap
between k and k+1, retaining the rounding phase even for bounded widths. -/
theorem v3_cdf_sandwich {n : ℕ} {p ε x y : ℝ} (fixed : Bool) (hp : 0 ≤ p ∧ p ≤ 1)
    (k : ℤ) (hs : 0 < v3Sigma n p)
    (hlo : v3ZCenter n p + v3Sigma n p * x + ε * (1 + v3Sigma n p) < k)
    (hhi : (k : ℝ) + ε * (1 + v3Sigma n p) ≤ v3ZCenter n p + v3Sigma n p * y) :
    v3GraphLaw fixed n p (fun G => v3SupplyNoise p G ≤ x) -
      v3GraphLaw fixed n p (V3LayerMiss p ε) ≤ v3GraphLaw fixed n p (fun G => v3Chi G ≤ k) ∧
    v3GraphLaw fixed n p (fun G => v3Chi G ≤ k) ≤
      v3GraphLaw fixed n p (fun G => v3SupplyNoise p G ≤ y) +
      v3GraphLaw fixed n p (V3LayerMiss p ε) := by
  constructor
  · rw [sub_le_iff_le_add]
    refine v3_law_le fixed hp fun G h => or_iff_not_imp_left.mpr fun hbad => Or.inr ?_
    have hk : (k : ℝ) + 1 ≤ (v3Chi G : ℝ) := by
      exact_mod_cast (show k + 1 ≤ v3Chi G by omega)
    unfold v3Prediction
    linarith only [hk, hlo, mul_le_mul_of_nonneg_left h hs.le]
  · refine v3_law_le fixed hp fun G h => or_iff_not_imp_left.mpr fun hbad => Or.inl ?_
    have hk : (v3Chi G : ℝ) ≤ k := by exact_mod_cast h
    unfold v3Prediction
    linarith only [hk, hhi, mul_lt_mul_of_pos_left (lt_of_not_ge hbad) hs]

/-- Transfer a supply CDF at moving integer tests. Hypotheses are stated
on a filter so arbitrary subsequences and the two graph laws use the same
center. The error allowance is relative to 1+σ. -/
theorem v3_layer_cdf_of_supply {p : ℕ → ℝ} {l : Filter ℕ} (fixed : Bool)
    (hp : ∀ᶠ n in l, 0 ≤ p n ∧ p n ≤ 1)
    (hmiss : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      v3GraphLaw fixed n (p n) (V3LayerMiss (p n) ε)) l (𝓝 0))
    {Φ : ℝ → ℝ} (hΦ : ∀ s t, |Φ s - Φ t| ≤ |s - t|)
    (hnoise : ∀ x, Tendsto (fun n =>
      v3GraphLaw fixed n (p n) (fun G => v3SupplyNoise (p n) G ≤ x)) l (𝓝 (Φ x)))
    {c : ℝ} (hc : 0 < c) (hs : ∀ᶠ n in l, c ≤ v3Sigma n (p n))
    {k : ℕ → ℤ} {x : ℝ}
    (hk : Tendsto (fun n => ((k n : ℝ) - v3ZCenter n (p n)) / v3Sigma n (p n)) l (𝓝 x)) :
    Tendsto (fun n => v3GraphLaw fixed n (p n) (fun G => v3Chi G ≤ k n)) l (𝓝 (Φ x)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  let w := δ / 4
  let ε := w * c / (2 * (1 + c))
  have hw : 0 < w := by unfold w; positivity
  have he : 0 < ε := by unfold ε; positivity
  have h1 := hΦ (x-w) x
  have h2 := hΦ (x+w) x
  rw [show x - w - x = -w by ring, abs_neg, abs_of_pos hw, abs_le] at h1
  rw [add_sub_cancel_left, abs_of_pos hw, abs_le] at h2
  filter_upwards [hp, hs, (hmiss ε he).eventually (Iio_mem_nhds hw),
    Metric.tendsto_nhds.mp hk (w/2) (by positivity),
    Metric.tendsto_nhds.mp (hnoise (x-w)) w hw, Metric.tendsto_nhds.mp (hnoise (x+w)) w hw]
    with n hpn hsn hm ht hlo hhi
  rw [Real.dist_eq, abs_lt] at ht hlo hhi ⊢
  have hpos := hc.trans_le hsn
  have he' : ε * (1 + v3Sigma n (p n)) ≤ w / 2 * v3Sigma n (p n) := by
    unfold ε
    field_simp
    linarith
  have hb := v3_cdf_sandwich (x := x-w) (y := x+w) (ε := ε) fixed hpn (k n) hpos
    (by linarith only [he', (lt_div_iff₀ hpos).mp (show x - w/2 <
      ((k n : ℝ) - v3ZCenter n (p n)) / v3Sigma n (p n) by linarith [ht.1])])
    (by linarith only [he', (div_lt_iff₀ hpos).mp (show
      ((k n : ℝ) - v3ZCenter n (p n)) / v3Sigma n (p n) < x + w/2 by linarith [ht.2])])
  have hδ' : δ = 4 * w := by unfold w; ring
  constructor <;> linarith only [hδ', hw, h1.1, h2.2, hlo.1, hhi.2, hm, hb.1, hb.2]

/-- The integer test for a rounded distribution. -/
theorem v3_rounded_test {z σ : ℕ → ℝ} {t u : ℝ} {l : Filter ℕ}
    (ht : 0 < t) (hs : Tendsto σ l (𝓝 t))
    (hu : Tendsto (fun n => z n - (⌊z n⌋ : ℤ)) l (𝓝 u)) (j : ℤ) :
    Tendsto (fun n => (((⌊z n⌋ + j : ℤ) : ℝ) - z n) / σ n) l (𝓝 ((j - u) / t)) := by
  refine ((hu.const_sub (j : ℝ)).div hs ht.ne').congr fun n => ?_
  simp only [Pi.div_apply, Int.cast_add]
  ring

/-- The integer test for a continuous limit. -/
theorem v3_gaussian_test {z σ : ℕ → ℝ} {l : Filter ℕ} (hs : Tendsto σ l atTop) (x : ℝ) :
    Tendsto (fun n => ((⌊z n + x * σ n⌋ : ℤ) - z n) / σ n) l (𝓝 x) := by
  have hlo := (show Tendsto (fun n => 1 / σ n) l (𝓝 0) from tendsto_const_nhds.div_atTop hs).const_sub x
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hs.eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
    linarith [Int.lt_floor_add_one (z n + x * σ n)]
  · filter_upwards [hs.eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ hn]
    linarith [Int.floor_le (z n + x * σ n)]

/-- Two consecutive integers shared by the two models when the width vanishes. -/
noncomputable def v3FirstColor (n : ℕ) (p : ℝ) : ℤ :=
  ⌊v3ZCenter n p + 1 / 2⌋

theorem v3_layer_two_point_of_tight {p : ℕ → ℝ} {l : Filter ℕ} (fixed : Bool)
    (hp : ∀ᶠ n in l, 0 ≤ p n ∧ p n ≤ 1)
    (hmiss : Tendsto (fun n =>
      v3GraphLaw fixed n (p n) (V3LayerMiss (p n) (1 / 8))) l (𝓝 0))
    (htight : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in l,
      v3GraphLaw fixed n (p n) (fun G => B < |v3SupplyNoise (p n) G|) ≤ δ)
    (hs : Tendsto (fun n => v3Sigma n (p n)) l (𝓝 0)) :
    Tendsto (fun n => v3GraphLaw fixed n (p n) (fun G =>
      v3Chi G ≠ v3FirstColor n (p n) ∧ v3Chi G ≠ v3FirstColor n (p n) + 1)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨B, hB, ht⟩ := htight (δ/2) (by positivity)
  filter_upwards [hp, ht, hmiss.eventually (Iio_mem_nhds (half_pos hδ)),
    Metric.tendsto_nhds.mp hs (1 / (8 * (B+1))) (by positivity)] with n hpn ht' hm hsn
  have hn : ∀ E, 0 ≤ v3GraphLaw fixed n (p n) E := by
    cases fixed
    · exact gnpProb_nonneg hpn.1 hpn.2
    · exact gnmProb_nonneg _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn _)]
  refine lt_of_le_of_lt (v3_law_le fixed hpn (Q := V3LayerMiss (p n) (1/8))
    (R := fun G => B < |v3SupplyNoise (p n) G|) ?_) (by linarith)
  intro G hG
  by_contra! h
  have hb := h.2
  have hgood := h.1
  unfold V3LayerMiss v3Prediction at hgood
  push Not at hgood
  rw [Real.dist_eq, sub_zero, lt_div_iff₀ (by positivity)] at hsn
  have hdev := mul_le_mul_of_nonneg_left hb (abs_nonneg (v3Sigma n (p n)))
  rw [← abs_mul] at hdev
  have hsmall : |v3Sigma n (p n) * v3SupplyNoise (p n) G| ≤ 1 / 8 := by
    linarith [abs_nonneg (v3Sigma n (p n))]
  have hsig : v3Sigma n (p n) ≤ 1 := by
    nlinarith [le_abs_self (v3Sigma n (p n)), abs_nonneg (v3Sigma n (p n))]
  have hk := Int.floor_le (v3ZCenter n (p n) + 1 / 2)
  have hk' := Int.lt_floor_add_one (v3ZCenter n (p n) + 1 / 2)
  have hc : v3FirstColor n (p n) ≤ v3Chi G ∧ v3Chi G ≤ v3FirstColor n (p n) + 1 := by
    unfold v3FirstColor
    constructor
    · by_contra! hlt
      have hcast : (v3Chi G : ℝ) + 1 ≤ (⌊v3ZCenter n (p n) + 1 / 2⌋ : ℤ) := by
        exact_mod_cast Int.add_one_le_of_lt hlt
      linarith [(abs_le.mp hsmall).1, hgood.1]
    · by_contra! hgt
      have hcast : ((⌊v3ZCenter n (p n) + 1 / 2⌋ : ℤ) : ℝ) + 1 + 1 ≤ v3Chi G := by
        exact_mod_cast Int.add_one_le_of_lt hgt
      linarith [(abs_le.mp hsmall).2, hgood.2]
  omega

/-- First and second moment tests on a finite fiber. All sums are
unnormalized, so no division by the probability of an exposure is needed. -/
def V3MomentTests {Ω : Type*} (S : Finset Ω) (E : Ω → Prop) (δ : ℝ) : Prop :=
  ∃ L Z : Ω → ℝ, (∀ x ∈ S, 0 ≤ L x) ∧
    (∀ x ∈ S, E x → 1 ≤ L x ∨ Z x = 0) ∧
    (∑ x ∈ S, L x) ≤ δ * S.card ∧ 0 < ∑ x ∈ S, Z x ∧
    S.card * (∑ x ∈ S, (Z x)^2) ≤ (1 + δ) * (∑ x ∈ S, Z x)^2

theorem v3_fiber_failure {Ω : Type*} {S : Finset Ω} {E : Ω → Prop} [DecidablePred E]
    {δ : ℝ} (h : V3MomentTests S E δ) :
    ((S.filter E).card : ℝ) ≤ 2 * δ * S.card := by
  obtain ⟨L, Z, hL, hbad, hfirst, hpos, hsecond⟩ := h
  let m := ∑ x ∈ S, Z x
  let N : ℝ := S.card
  have hm : 0 < m := hpos
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hbound : ((S.filter E).card : ℝ) * m ^ 2 ≤
      ∑ x ∈ S, (L x * m ^ 2 + (N * Z x - m) ^ 2) := by
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_le_sum fun x hx => ?_
    have hl := mul_nonneg (hL x hx) (sq_nonneg m)
    split_ifs with he
    · rcases hbad x hx he with h1 | h0
      · linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg m), sq_nonneg (N * Z x - m)]
      · rw [h0]; linarith
    · exact add_nonneg hl (sq_nonneg _)
  have hid : (∑ x ∈ S, (N * Z x - m) ^ 2) =
      N ^ 2 * (∑ x ∈ S, (Z x) ^ 2) - N * m ^ 2 := by
    calc
      _ = ∑ x ∈ S, (N ^ 2 * (Z x)^2 - 2 * N * m * Z x + m^2) :=
        sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
        dsimp only [N, m]
        ring
  rw [sum_add_distrib, ← sum_mul, hid] at hbound
  change N * _ ≤ (1 + δ) * m^2 at hsecond
  change _ ≤ δ * N at hfirst
  change _ ≤ 2 * δ * N
  apply le_of_mul_le_mul_right _ (pow_pos hm 2)
  linarith only [hbound, mul_le_mul_of_nonneg_right hfirst (sq_nonneg m),
    mul_le_mul_of_nonneg_left hsecond hN]

/-- Exact decomposition by the entire exposed family. Bad families cost
only their total probability, with no local limit estimate for the count. -/
theorem v3_condition_on_family {n M a : ℕ} (E : SimpleGraph (Fin n) → Prop)
    (good : Finset (Finset (Fin n)) → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (htest : ∀ F ∈ (graphsWithEdges n M).image (fun G => v3Family G a), good F →
      V3MomentTests ((graphsWithEdges n M).filter (fun G => v3Family G a = F)) E δ) :
    gnmProb n M E ≤ gnmProb n M (fun G => ¬ good (v3Family G a)) + 2 * δ := by
  let S := graphsWithEdges n M
  let f := fun G : SimpleGraph (Fin n) => v3Family G a
  let bad := fun G => ¬ good (f G)
  have htotal : ((S.filter E).card : ℝ) ≤ ((@Finset.filter _ bad (Classical.decPred bad) S).card : ℝ) + 2 * δ * S.card := by
    have hsum : ∀ P : SimpleGraph (Fin n) → Prop,
        ((S.filter P).card : ℝ) = ∑ F ∈ S.image f,
          (((S.filter (fun G => f G = F)).filter P).card : ℝ) := by
      intro P
      have he := sum_fiberwise_of_maps_to (s := S) (t := S.image f) (g := f)
        (fun G hG => mem_image_of_mem f hG) (fun G => if P G then (1 : ℝ) else 0)
      simpa only [sum_boole] using he.symm
    have hcard : (S.card : ℝ) = ∑ F ∈ S.image f, ((S.filter (fun G => f G = F)).card : ℝ) := by
      simpa using hsum (fun _ => True)
    rw [hsum E, hsum bad, hcard, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun F hF => ?_
    by_cases hg : good F
    · exact (v3_fiber_failure (htest F hF hg)).trans (le_add_of_nonneg_left (by positivity))
    · have hbad : @Finset.filter _ bad (Classical.decPred bad) (S.filter (fun G => f G = F)) = S.filter (fun G => f G = F) := by
        ext G
        simp only [mem_filter, and_iff_left_iff_imp]
        intro hG
        unfold bad
        rwa [hG.2]
      rw [hbad]
      exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
        (le_add_of_nonneg_right (by positivity))
  unfold gnmProb
  rw [← card_graphsWithEdges]
  change _ / (S.card : ℝ) ≤ _ / (S.card : ℝ) + 2 * δ
  by_cases hzero : S.card = 0
  · simp [hzero, hδ]
  have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
  rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
  exact htotal

/-- A uniform moment estimate on typical fibers suffices in both models.
The predicates marking atypical families may depend on M. -/
theorem v3_layer_miss_of_moments {p : ℕ → ℝ}
    (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (hmean : Tendsto (fun n => p n * (n.choose 2 : ℝ)) atTop atTop)
    (ε : ℝ)
    (hwin : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ M : ℕ,
      |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ v3L n * Real.sqrt (p n * (n.choose 2 : ℝ)) →
      let a := v3ACut n (p n)
      ∃ good : Finset (Finset (Fin n)) → Prop,
        gnmProb n M (fun G => ¬ good (v3Family G a)) ≤ δ ∧
        ∀ F ∈ (graphsWithEdges n M).image (fun G => v3Family G a), good F →
          V3MomentTests ((graphsWithEdges n M).filter (fun G => v3Family G a = F))
            (V3LayerMiss (p n) ε) δ) :
    ∀ fixed, Tendsto (fun n => v3GraphLaw fixed n (p n) (V3LayerMiss (p n) ε)) atTop (𝓝 0) := by
  refine v3_graph_law_transfer (fun n => V3LayerMiss (p n) ε) hp hmean le_rfl zero_le_one ?_
  intro δ hd
  filter_upwards [hwin (δ / 3) (by positivity)] with n h
  intro M hM
  obtain ⟨good, hg, ht⟩ := h M hM
  have h' := v3_condition_on_family (V3LayerMiss (p n) ε) good (by positivity) ht
  constructor
  · exact le_trans (by linarith : 0 - δ ≤ 0) (gnmProb_nonneg _ _ _)
  · linarith

/-- The rounded-normal CDF at every integer j, under the layer bound and
the supply CLT. The CDF of ⌈u+t Z⌉ at j is Φ((j-u)/t). -/
theorem v3_rounded_of_layer {p : ℕ → ℝ} {l : Filter ℕ} (fixed : Bool)
    (hp : ∀ᶠ n in l, 0 ≤ p n ∧ p n ≤ 1)
    (hmiss : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      v3GraphLaw fixed n (p n) (V3LayerMiss (p n) ε)) l (𝓝 0))
    (hnoise : ∀ x, Tendsto (fun n =>
      v3GraphLaw fixed n (p n) (fun G => v3SupplyNoise (p n) G ≤ x)) l (𝓝 (stdNormalCDF x)))
    {t u : ℝ} (ht : 0 < t) (hs : Tendsto (fun n => v3Sigma n (p n)) l (𝓝 t))
    (hu : Tendsto (fun n => v3ZCenter n (p n) - (⌊v3ZCenter n (p n)⌋ : ℤ)) l (𝓝 u)) (j : ℤ) :
    Tendsto (fun n => v3GraphLaw fixed n (p n)
      (fun G => v3Chi G - ⌊v3ZCenter n (p n)⌋ ≤ j)) l (𝓝 (stdNormalCDF ((j-u)/t))) := by
  have h := v3_layer_cdf_of_supply fixed hp hmiss stdNormalCDF_sub_le_abs hnoise (half_pos ht)
    (hs.eventually (Ici_mem_nhds (half_lt_self ht))) (v3_rounded_test ht hs hu j)
  exact h.congr fun n => by simp only [sub_le_iff_le_add', add_comm]

/-- Continuous Gaussian CDF for diverging widths. -/
theorem v3_gaussian_of_layer {p : ℕ → ℝ} {l : Filter ℕ} (fixed : Bool)
    (hp : ∀ᶠ n in l, 0 ≤ p n ∧ p n ≤ 1)
    (hmiss : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      v3GraphLaw fixed n (p n) (V3LayerMiss (p n) ε)) l (𝓝 0))
    (hnoise : ∀ x, Tendsto (fun n =>
      v3GraphLaw fixed n (p n) (fun G => v3SupplyNoise (p n) G ≤ x)) l (𝓝 (stdNormalCDF x)))
    (hs : Tendsto (fun n => v3Sigma n (p n)) l atTop) (x : ℝ) :
    Tendsto (fun n => v3GraphLaw fixed n (p n)
      (fun G => ((v3Chi G : ℝ) - v3ZCenter n (p n)) / v3Sigma n (p n) ≤ x))
      l (𝓝 (stdNormalCDF x)) := by
  have h := v3_layer_cdf_of_supply fixed hp hmiss stdNormalCDF_sub_le_abs hnoise zero_lt_one
    (hs.eventually_ge_atTop 1) (v3_gaussian_test (z := fun n => v3ZCenter n (p n)) hs x)
  refine h.congr' ?_
  filter_upwards [hs.eventually_gt_atTop 0] with n hn
  simp only [Int.le_floor, div_le_iff₀ hn, sub_le_iff_le_add']

/-! ### Vanishing probability of intersecting top sets -/

noncomputable def v3PairTerm (n a : ℕ) (p : ℝ) (r : ℕ) : ℝ :=
  (n.choose a : ℝ) * a.choose r * (n-a).choose (a-r) *
    (1-p) ^ (2 * a.choose 2 - r.choose 2)

theorem v3_pair_left {n a r : ℕ} {p : ℝ}
    (hn : 1 ≤ n) (h2a : 2*a ≤ n) (hp : p < 1) (hr : r ≤ a)
    (hsq : 2 * (a : ℝ)^2 / n ≤ Real.log 2) :
    v3PairTerm n a p r ≤ 2 * (v3Mu n p a)^2 *
      (((a : ℝ)^2 / n)^r * Real.exp (v3q p * (r.choose 2 : ℝ))) := by
  have h := choose_overlap_ratio_le h2a hn hr hsq
  have h1p : 0 < 1 - p := sub_pos.mpr hp
  unfold v3PairTerm v3Mu v3q
  rw [mul_assoc (n.choose a : ℝ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    (pow_nonneg h1p.le _)).trans_eq ?_
  have hBr_le : r.choose 2 ≤ a.choose 2 := Nat.choose_le_choose 2 hr
  rw [neg_mul, Real.exp_neg, mul_comm (Real.log _), Real.exp_natCast_mul, Real.exp_log h1p,
    mul_pow, ← pow_mul, show a.choose 2 * 2 = 2 * a.choose 2 by ring,
    show (1 - p) ^ (2 * a.choose 2) = (1 - p) ^ (2 * a.choose 2 - r.choose 2) *
      (1 - p) ^ (r.choose 2) by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
  field_simp

theorem v3_pair_nontrivial {n a r : ℕ} {p : ℝ}
    (hn : 1 ≤ n) (ha : 1 ≤ a) (h2a : 2*a ≤ n) (hp0 : 0 < p) (hp : p ≤ 1/2)
    (hr : 2 ≤ r) (hra : r < a) (hL : 100 ≤ v3L n)
    (hsq : 2 * (a : ℝ)^2 / n ≤ Real.log 2)
    (hlog : Real.log (a : ℝ) ≤ v3L n / 100)
    (hqa : 199/100 * v3L n ≤ v3q p * a) (hqa' : v3q p * a ≤ 201/100 * v3L n)
    (hμ : v3Mu n p a ≤ Real.sqrt n) :
    v3PairTerm n a p r ≤ 2 * Real.exp (-(v3L n)/10) := by
  let L := v3L n
  let q := v3q p
  have hq : 0 < q := v3q_pos hp0 (by linarith)
  have hq' : q ≤ 1 := by
    unfold q
    nlinarith [v3q_le_p_add_sq hp0.le hp]
  have h1p : 0 < 1-p := by linarith
  have hn0 : 0 < (n : ℝ) := by positivity
  have ha0 : 0 < (a : ℝ) := by positivity
  have hm := v3Mu_nonneg n a (hp.trans (by norm_num))
  have hLexp : Real.exp L = (n : ℝ) := Real.exp_log hn0
  by_cases hb : 4*r ≤ 3*a
  · have hu := v3_pair_left hn h2a (by linarith : p < 1) hra.le hsq
    have hnμ : (v3Mu n p a)^2 ≤ n :=
      (pow_le_pow_left₀ hm hμ 2).trans_eq (Real.sq_sqrt hn0.le)
    refine hu.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnμ (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)).trans ?_)
    have hid : ((a : ℝ)^2 / n)^r = Real.exp (r * (2 * Real.log a - L)) := by
      rw [Real.exp_natCast_mul, Real.exp_sub, two_mul, Real.exp_add, Real.exp_log ha0, hLexp, sq]
    rw [hid, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
    conv_lhs => lhs; rw [← hLexp]
    rw [← Real.exp_add, Real.exp_le_exp, choose_two_cast]
    have hbr : 4*(r : ℝ) ≤ 3*a := by exact_mod_cast hb
    have hr2 : 2 ≤ (r : ℝ) := by exact_mod_cast hr
    have hbase : 0 ≤ 98/100*L - q*((r : ℝ)+1)/2 := by
      linarith only [mul_le_mul_of_nonneg_left hbr hq.le, hqa', hL, hq']
    linarith only [mul_nonneg (sub_nonneg.mpr hr2) hbase,
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg r), hL, hq']
  · let m := a-r
    have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hBr : r.choose 2 ≤ a.choose 2 := Nat.choose_le_choose 2 hra.le
    have hid : v3PairTerm n a p r = v3Mu n p a * ((a.choose m : ℝ) *
        (n-a).choose m * (1-p)^(a.choose 2 - r.choose 2)) := by
      unfold v3PairTerm v3Mu m
      rw [Nat.choose_symm hra.le, show 2*a.choose 2 - r.choose 2 =
        a.choose 2 + (a.choose 2 - r.choose 2) by omega, pow_add]
      ring
    have hc : (a.choose m : ℝ) * (n-a).choose m ≤ ((a : ℝ)*n)^m := by
      rw [mul_pow]
      exact mul_le_mul (by exact_mod_cast Nat.choose_le_pow a m)
        (by exact_mod_cast (Nat.choose_le_pow (n-a) m).trans (Nat.pow_le_pow_left (Nat.sub_le n a) m))
        (by positivity) (by positivity)
    have hroot : Real.sqrt n = Real.exp (L/2) := by rw [Real.exp_half, hLexp]
    have hpow : ((a : ℝ)*n)^m = Real.exp (m * (Real.log a + L)) := by
      rw [Real.exp_natCast_mul, Real.exp_add, Real.exp_log ha0, hLexp]
    have hpw : (1-p)^(a.choose 2 - r.choose 2) =
        Real.exp (-q * ((a.choose 2 : ℝ) - (r.choose 2 : ℝ))) := by
      rw [← Nat.cast_sub hBr, mul_comm, Real.exp_natCast_mul, show -q = Real.log (1-p) by
        unfold q v3q; ring, Real.exp_log h1p]
    rw [hid]
    refine (mul_le_mul hμ (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
      (by positivity)).trans ?_
    rw [hroot, hpow, hpw, ← Real.exp_add, ← Real.exp_add]
    apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num : (1 : ℝ) ≤ 2))
    rw [Real.exp_le_exp, choose_two_cast, choose_two_cast]
    have hbr : 3*(a : ℝ) ≤ 4*r := by exact_mod_cast (show 3*a ≤ 4*r by omega)
    have hbase : 17/10 * L ≤ q*((a : ℝ) + r - 1)/2 := by
      linarith only [hqa, mul_le_mul_of_nonneg_left hbr hq.le, hq', hL]
    have hmc : (m : ℝ) = a - (r : ℝ) := Nat.cast_sub hra.le
    have hmul := mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg m)
    rw [hmc] at hmul
    have hml := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)
    have hml' := mul_le_mul_of_nonneg_right hm' (by linarith : 0 ≤ L)
    rw [hmc] at hml hml' ⊢
    linarith only [hmul, hml, hml', hL]

private theorem v3_pair_sum_bound {n a : ℕ} {p : ℝ}
    (hn : 2 ≤ n) (ha : 2 ≤ a) (h2a : 2*a ≤ n) (hp0 : 0 < p) (hp : p ≤ 1/2)
    (hL : 100 ≤ v3L n) (hsq : 2 * (a : ℝ)^2 / n ≤ Real.log 2)
    (hlog : Real.log (a : ℝ) ≤ v3L n / 100)
    (hqa : 199/100 * v3L n ≤ v3q p * a) (hqa' : v3q p * a ≤ 201/100 * v3L n)
    (hμ : v3Mu n p a ≤ Real.sqrt n / v3L n ^ 4) :
    (∑ r ∈ Icc 1 (a-1), v3PairTerm n a p r) ≤
      2 * (a : ℝ)^2 / v3L n ^ 8 + a * (2 * Real.exp (-(v3L n)/10)) := by
  have hp1 : p < 1 := by linarith
  have hm := v3Mu_nonneg n a hp1.le
  have hn0 : 0 < (n : ℝ) := by positivity
  have hl : 1 ≤ v3L n := by linarith
  have hsplit : Icc 1 (a-1) = insert 1 (Icc 2 (a-1)) := by
    ext r; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp)]
  apply add_le_add
  · have h1 := v3_pair_left (by omega : 1 ≤ n) h2a hp1 (by omega : 1 ≤ a) hsq
    rw [pow_one, Nat.choose_eq_zero_of_lt (by decide : 1 < 2), Nat.cast_zero, mul_zero,
      Real.exp_zero, mul_one] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hμ 2) (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity)).trans_eq ?_)
    rw [div_pow, Real.sq_sqrt hn0.le, ← pow_mul]
    field_simp
  · have hμ' := hμ.trans (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hl))
    apply le_trans (sum_le_card_nsmul _ _ _ (fun r hr =>
      v3_pair_nontrivial (by omega) (by omega) h2a hp0 hp (mem_Icc.mp hr).1
        (by have := (mem_Icc.mp hr).2; omega) hL hsq hlog hqa hqa' hμ'))
    rw [nsmul_eq_mul, Nat.card_Icc]
    gcongr
    omega

theorem v3_both_disjoint_bound {n a : ℕ} {p : ℝ}
    (fixed : Bool) (hn : 2 ≤ n) (ha : 2 ≤ a) (h2a : 2*a ≤ n) (hp0 : 0 < p) (hp : p ≤ 1/2)
    (hL : 100 ≤ v3L n) (hsq : 2 * (a : ℝ)^2 / n ≤ Real.log 2)
    (hlog : Real.log (a : ℝ) ≤ v3L n / 100)
    (hqa : 199/100 * v3L n ≤ v3q p * a) (hqa' : v3q p * a ≤ 201/100 * v3L n)
    (hμ : v3Mu n p a ≤ Real.sqrt n / v3L n ^ 4) :
    v3GraphLaw fixed n p (fun G => ¬ V3Disjoint G a) ≤ Real.exp 2 *
      (2 * (a : ℝ)^2 / v3L n ^ 8 + a * (2 * Real.exp (-(v3L n)/10))) := by
  have hp1 : p < 1 := by linarith
  have hq : 0 ≤ 1-p := by linarith
  have hN : 1 ≤ n.choose 2 := Nat.choose_pos hn
  have hcomp : v3GraphLaw fixed n p (fun G => ¬ V3Disjoint G a) ≤
      Real.exp 2 * ∑ r ∈ Icc 1 (a-1), v3PairTerm n a p r := by
    cases fixed
    · exact (v3_disjoint_gnp a hp0.le hp1.le).trans
        (le_mul_of_one_le_left (sum_nonneg fun r _ => by positivity)
          (Real.one_le_exp (by norm_num)))
    · refine (v3_disjoint_gnm a ⌊p * n.choose 2⌋₊).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun r _ => ?_
      have hF : 2 * a.choose 2 - r.choose 2 ≤ n.choose 2 := by
        have h : 2 * (a.choose 2 : ℝ) ≤ n.choose 2 := by
          rw [choose_two_cast, choose_two_cast]
          have h' : 2 * (a : ℝ) ≤ n := by exact_mod_cast h2a
          have ha' : 2 ≤ (a : ℝ) := by exact_mod_cast ha
          nlinarith
        exact (Nat.sub_le _ _).trans (by exact_mod_cast h)
      have hexp : Real.exp (2 * ((2 * a.choose 2 - r.choose 2 : ℕ) : ℝ) / n.choose 2) ≤
          Real.exp 2 := Real.exp_le_exp.mpr (by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hN)]
        gcongr)
      have h1 := choose_sub_div_choose_le_exp_mul_pow hN hp0.le hp (2 * a.choose 2 - r.choose 2)
      unfold v3PairTerm
      apply le_trans (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hexp
        (pow_nonneg hq _))) (by positivity))
      exact le_of_eq (by ring)
  refine hcomp.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  exact v3_pair_sum_bound hn ha h2a hp0 hp hL hsq hlog hqa hqa' hμ

theorem v3_cut_geometry {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c) :
    ∀ᶠ n in atTop, let a := v3ACut n (p n);
                    2 ≤ a ∧ 2*a ≤ n ∧ 0 < p n ∧ p n ≤ 1/2 ∧
                    2 * (a : ℝ)^2 / n ≤ Real.log 2 ∧
                    Real.log (a : ℝ) ≤ v3L n / 100 ∧
                    199/100 * v3L n ≤ v3q (p n) * a ∧
                    v3q (p n) * a ≤ 201/100 * v3L n ∧
                    (a : ℝ) ≤ (10 / c) * v3L n ^ 2 := by
  obtain ⟨_, ht, hu, hs, _, _⟩ := v3Regime_basic_asymp hr
  have hc := hr.1
  have hsq : Tendsto (fun n : ℕ => 2 * ((10/c) * v3L n ^ 2)^2 / n) atTop (𝓝 0) := by
    have h := (tendsto_log_pow_div_rpow_zero 4 (by norm_num : (0 : ℝ) < 1)).const_mul (2 * (10/c)^2)
    rw [mul_zero] at h
    exact h.congr fun n => by rw [Real.rpow_one]; unfold v3L; ring
  have hlog : Tendsto (fun n => Real.log (10/c) / v3L n +
      2 * (Real.log (v3L n) / v3L n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n => Real.log (10/c) / v3L n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    have h' : Tendsto (fun n => Real.log (v3L n) / v3L n) atTop (𝓝 0) := by
      simpa [Function.comp_def, v3L] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_nat_atTop
    simpa using h.add (h'.const_mul 2)
  filter_upwards [tendsto_log_nat_atTop.eventually_ge_atTop 10000, eventually_ge_atTop 1,
    hr.2.1, ht.eventually_ge_atTop 100, hu, v3ACut_bounds hr,
    hs.eventually (Ioo_mem_nhds (by norm_num : (999/1000 : ℝ) < 1) (by norm_num : (1 : ℝ) < 1001/1000)),
    hsq.eventually (Iio_mem_nhds (lt_min (Real.log_pos (by norm_num : (1 : ℝ) < 2)) zero_lt_one)),
    hlog.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/100))]
    with n hL hn hp hH hhl ha hrat hsq' hlog'
  let H := v3H (p n)
  let L := v3L n
  let a := v3ACut n (p n)
  change 10000 ≤ L at hL
  change 100 ≤ H at hH
  have hL0 : 0 < L := by linarith
  have hH0 : 0 < H := by linarith
  have hp0 := (div_pos hc hL0).trans_le hp.1
  have hq := v3q_pos hp0 (by linarith [hp.2])
  have hqH : v3q (p n) * H = 1 := mul_one_div_cancel hq.ne'
  have hden : 0 < 2*H*L := by positivity
  have hs1 := (lt_div_iff₀ hden).mp hrat.1
  have hs2 := (div_lt_iff₀ hden).mp hrat.2
  have hd : 2 * H / L ≤ H := by rw [div_le_iff₀ hL0]; nlinarith
  have hlower : 199/100 * H * L ≤ a := by
    nlinarith only [hs1, ha.2.2.1, hH, hL, hd]
  have hupper : (a : ℝ) ≤ 201/100 * H * L := by
    nlinarith only [hs2, ha.2.2.2.1, hH, hL]
  have ha2 : 2 ≤ (a : ℝ) := by nlinarith only [hH, hL, hlower]
  have haC : (a : ℝ) ≤ 10/c * L^2 := by
    have h1 : H ≤ 2/c * L := hhl
    linarith only [hupper, mul_le_mul_of_nonneg_right h1 hL0.le,
      show 10/c * L^2 = 5 * (2/c * L * L) by ring,
      show 0 ≤ 2/c * L * L by positivity]
  have hsq2 : 2 * (a : ℝ)^2 / n ≤ min (Real.log 2) 1 := by
    apply le_trans _ (le_of_lt hsq')
    gcongr
  have h2a : 2*a ≤ n := by
    have h1 := (div_le_one (by positivity : 0 < (n : ℝ))).mp (hsq2.trans (min_le_right _ _))
    exact_mod_cast (show 2 * (a : ℝ) ≤ n by nlinarith only [ha2, h1])
  refine ⟨by exact_mod_cast ha2, h2a, hp0, hp.2, hsq2.trans (min_le_left _ _), ?_, ?_, ?_, haC⟩
  · have h := Real.log_le_log (by linarith : 0 < (a : ℝ)) haC
    rw [Real.log_mul (by positivity) (pow_pos hL0 2).ne', Real.log_pow, Nat.cast_ofNat] at h
    rw [← mul_div_assoc, ← add_div, div_lt_iff₀ hL0] at hlog'
    linarith only [h, hlog']
  · linarith only [mul_le_mul_of_nonneg_left hlower hq.le, congrArg (· * L) hqH]
  · linarith only [mul_le_mul_of_nonneg_left hupper hq.le, congrArg (· * L) hqH]

/-- Under small supply the actual top sets are pairwise disjoint with high
probability in either graph model, along any subsequence in the regime. -/
theorem v3_disjoint_whp {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4)
    (fixed : Bool) :
    Tendsto (fun n => v3GraphLaw fixed n (p n)
      (fun G => ¬ V3Disjoint G (v3ACut n (p n)))) l (𝓝 0) := by
  have hL : Tendsto v3L l atTop := tendsto_log_nat_atTop.mono_left hl
  have h₁ : Tendsto (fun n => 2 * (10 / c)^2 / v3L n ^ 4) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hL)
  have h₂ := ((tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1/10)).mono_left hl).const_mul
    (2 * (10 / c))
  have h := (h₁.add h₂).const_mul (Real.exp 2)
  rw [mul_zero, add_zero, mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [(v3_cut_geometry hr).filter_mono hl] with n hn
    cases fixed
    · exact gnpProb_nonneg hn.2.2.1.le (hn.2.2.2.1.trans (by norm_num)) _
    · exact gnmProb_nonneg _ _ _
  · filter_upwards [(v3_cut_geometry hr).filter_mono hl, (eventually_ge_atTop 2).filter_mono hl,
      hμ, hL.eventually_ge_atTop 100] with n hn hn2 hm hl'
    obtain ⟨ha, h2a, hp, hp', hsq, hlog, hlo, hhi, hC⟩ := hn
    refine (v3_both_disjoint_bound fixed hn2 ha h2a hp hp' hl' hsq hlog hlo hhi hm).trans ?_
    have hL0 : 0 < v3L n := by linarith
    have hex : Real.exp (-(v3L n)/10) = 1 / (n : ℝ) ^ ((1 : ℝ)/10) := by
      rw [Real.rpow_def_of_pos (by positivity), one_div, ← Real.exp_neg]
      unfold v3L
      congr 1
      ring
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply add_le_add
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hC 2) (by norm_num : (0 : ℝ) ≤ 2))
        (by positivity : 0 ≤ v3L n ^ 8)).trans_eq (by field_simp)
    · rw [hex]
      apply (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ 2 * (1 / (n : ℝ) ^ ((1 : ℝ)/10)))).trans_eq
      unfold v3L
      ring

/-! ### Supply fluctuations around the same binomial mean in both models -/

private noncomputable def v3Support (fixed : Bool) (n : ℕ) (p : ℝ) :=
  if fixed then graphsWithEdges n ⌊p * n.choose 2⌋₊ else (univ : Finset (SimpleGraph (Fin n)))

private noncomputable def v3Weight {n : ℕ} (fixed : Bool) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  if fixed then 1 / ((n.choose 2).choose ⌊p * n.choose 2⌋₊ : ℝ) else gnpWeight n p G

private theorem v3_weight_nonneg {n : ℕ} (fixed : Bool) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (G : SimpleGraph (Fin n)) : 0 ≤ v3Weight fixed p G := by
  cases fixed
  · exact gnpWeight_nonneg hp hp' G
  · simp only [v3Weight, ↓reduceIte]
    positivity

private theorem v3_weight_event {n : ℕ} (fixed : Bool) (p : ℝ) (E : SimpleGraph (Fin n) → Prop)
    [DecidablePred E] :
    (∑ G ∈ v3Support fixed n p, v3Weight fixed p G * (if E G then 1 else 0)) =
      v3GraphLaw fixed n p E := by
  have hi : (fun G => if E G then (1 : ℝ) else 0) =
      (fun G => @ite ℝ (E G) (Classical.propDecidable _) 1 0) := by
    funext G
    split_ifs <;> rfl
  cases fixed
  · change gnpExp n p (fun G => if E G then 1 else 0) = gnpProb n p E
    rw [hi, gnpProb_eq_exp_indicator]
  · simp only [v3Support, v3Weight, v3GraphLaw, ↓reduceIte]
    rw [← mul_sum, hi, gnmProb_eq_exp_indicator]
    unfold gnmExp
    ring

private theorem v3_weight_mass {n : ℕ} (fixed : Bool) {p : ℝ} (hp : p ≤ 1) :
    ∑ G ∈ v3Support fixed n p, v3Weight fixed p G = 1 := by
  cases fixed
  · exact sum_gnpWeight n p
  · have hm : ⌊p * n.choose 2⌋₊ ≤ n.choose 2 :=
      Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hp)
    simpa [v3Support, v3Weight, v3GraphLaw, gnmProb_univ hm] using
      v3_weight_event true p (fun _ : SimpleGraph (Fin n) => True)

private noncomputable def v3Avoid (fixed : Bool) (n : ℕ) (p : ℝ) (f : ℕ) : ℝ :=
  if fixed then
    ((n.choose 2 - f).choose ⌊p * n.choose 2⌋₊ : ℝ) /
      ((n.choose 2).choose ⌊p * n.choose 2⌋₊ : ℝ)
  else (1-p)^f

private theorem v3_weight_avoid {n : ℕ} (fixed : Bool) (p : ℝ) {B : Finset (Sym2 (Fin n))}
    (hB : B ⊆ edgePairs n) :
    v3GraphLaw fixed n p (fun G => Disjoint B G.edgeFinset) = v3Avoid fixed n p B.card := by
  cases fixed
  · simpa [v3GraphLaw, v3Avoid] using gnpProb_sub_edges p ∅ B (empty_subset _) hB (disjoint_empty_left _)
  · simpa [v3GraphLaw, v3Avoid] using gnmProb_sub_edges (m := ⌊p * n.choose 2⌋₊) ∅ B (empty_subset _) hB
      (disjoint_empty_left _) (Nat.zero_le _)

/-- Exact pair sum before estimating overlaps. The diagonal r=a is included. -/
private theorem v3_supply_moments (fixed : Bool) (n a : ℕ) (p : ℝ) :
    (∑ G ∈ v3Support fixed n p, v3Weight fixed p G * (indepSetCount G a : ℝ)) =
        n.choose a * v3Avoid fixed n p (a.choose 2) ∧
    (∑ G ∈ v3Support fixed n p, v3Weight fixed p G * (indepSetCount G a : ℝ)^2) =
        ∑ r ∈ range (a+1), (n.choose a : ℝ) * a.choose r * (n-a).choose (a-r) *
          v3Avoid fixed n p (2 * a.choose 2 - r.choose 2) := by
  let U := (univ : Finset (Fin n)).powersetCard a
  have hU : U.card = n.choose a := by simp [U, card_powersetCard]
  constructor
  · simp_rw [indepSetCount_eq_sum_indicator, mul_sum]
    rw [sum_comm]
    have h : ∀ S ∈ U, (∑ G ∈ v3Support fixed n p, v3Weight fixed p G *
        (if isIndepSet G S then 1 else 0)) = v3Avoid fixed n p (a.choose 2) := by
      intro S hS
      rw [v3_weight_event]
      simp_rw [isIndepSet_iff_disjoint_edgeFinset]
      rw [v3_weight_avoid fixed p (indepEdges_subset_edgePairs _), card_indepEdges,
        (mem_powersetCard.mp hS).2]
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul, hU]
  · let I (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℝ :=
      if isIndepSet G S then 1 else 0
    have h1 : ∀ G : SimpleGraph (Fin n), v3Weight fixed p G * (indepSetCount G a : ℝ)^2 =
        ∑ S ∈ U, ∑ T ∈ U, v3Weight fixed p G * (I G S * I G T) := by
      intro G
      rw [sq, indepSetCount_eq_sum_indicator, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by rw [mul_sum, mul_sum]
    simp_rw [h1]
    rw [sum_comm]
    let K (r : ℕ) := v3Avoid fixed n p (2 * a.choose 2 - r.choose 2)
    have h2 : ∀ S ∈ U, (∑ G ∈ v3Support fixed n p, ∑ T ∈ U, v3Weight fixed p G *
        (I G S * I G T)) = ∑ r ∈ range (a+1), (a.choose r : ℝ) * (n-a).choose (a-r) * K r := by
      intro S hS
      have hc := (mem_powersetCard.mp hS).2
      rw [sum_comm, ← sum_fiberwise_of_maps_to (g := fun T => (S ∩ T).card)
        (t := range (a+1)) (fun T _ => mem_range.mpr (Nat.lt_succ_of_le
          ((card_le_card inter_subset_left).trans hc.le)))]
      refine sum_congr rfl fun r _ => ?_
      have he : ∀ T ∈ U.filter (fun T => (S ∩ T).card = r),
          (∑ G ∈ v3Support fixed n p, v3Weight fixed p G * (I G S * I G T)) = K r := by
        intro T hT
        obtain ⟨ht, hst⟩ := mem_filter.mp hT
        have hid : ∀ G, I G S * I G T =
            if Disjoint (indepEdges S ∪ indepEdges T) G.edgeFinset then (1 : ℝ) else 0 := by
          intro G
          simp only [I, isIndepSet_iff_disjoint_edgeFinset, disjoint_union_left]
          split_ifs <;> simp_all only [mul_one, mul_zero] <;> tauto
        simp_rw [hid]
        rw [v3_weight_event, v3_weight_avoid fixed p (union_subset (indepEdges_subset_edgePairs _)
          (indepEdges_subset_edgePairs _)), card_union_indepEdges, hc, (mem_powersetCard.mp ht).2,
          hst, ← two_mul]
      rw [sum_congr rfl he, sum_const, nsmul_eq_mul,
        card_powersetCard_inter_card_eq hc, Nat.cast_mul]
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, hU, mul_sum]
    exact sum_congr rfl fun r _ => by unfold K; ring

private theorem v3_avoid_approx {n F : ℕ} (fixed : Bool) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (hn : 4 ≤ n) (hF : 8 * (F : ℝ)^2 * n ≤ n.choose 2) :
    (1 - 1/(n : ℝ)) * (1-p)^F ≤ v3Avoid fixed n p F ∧
    v3Avoid fixed n p F ≤ (1 + 2/(n : ℝ)) * (1-p)^F := by
  have hn' : 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by positivity
  have hq : 0 < 1-p := by linarith
  have hN : 4 ≤ n.choose 2 := le_trans (by decide : 4 ≤ Nat.choose 4 2) (Nat.choose_le_choose 2 hn)
  have hN0 : 0 < (n.choose 2 : ℝ) := by positivity
  have hf : (F : ℝ) ≤ (F : ℝ)^2 := by
    rcases F with _ | f
    · simp
    · have : 1 ≤ ((f+1 : ℕ) : ℝ) := by simp
      nlinarith
  have h4 : 4 * (F : ℝ) ≤ n.choose 2 := by
    nlinarith only [hF, hn', hf, sq_nonneg (F : ℝ), mul_le_mul_of_nonneg_right hn' (sq_nonneg (F : ℝ))]
  cases fixed
  · exact ⟨mul_le_of_le_one_left (by positivity) (by simp),
      le_mul_of_one_le_left (pow_nonneg hq.le _) (le_add_of_nonneg_right (by positivity))⟩
  let M := ⌊p * n.choose 2⌋₊
  let N : ℝ := n.choose 2
  let u := (M : ℝ) / N
  have hu : u ≤ p := (div_le_iff₀ hN0).mpr (Nat.floor_le (by positivity))
  have hu0 : 0 ≤ u := by unfold u N; positivity
  have hu1 : u ≤ 1/2 := hu.trans hp'
  have hM : 2*M ≤ n.choose 2 := by
    have h := (div_le_iff₀ hN0).mp hu1
    exact_mod_cast (show 2*(M : ℝ) ≤ n.choose 2 by linarith)
  have h4' : 4*F ≤ n.choose 2 := by exact_mod_cast h4
  have hf' : 2 * (F : ℝ) / N ≤ 1 / n := by
    rw [div_le_div_iff₀ hN0 hn0]
    linarith only [hF, mul_le_mul_of_nonneg_right hf hn0.le, mul_nonneg (Nat.cast_nonneg F) hn0.le]
  constructor
  · have hl := (v3_log_fixedM_avoid_bounds hN h4' hM).1
    let P := v3Avoid true n p F
    have hP : 0 < P := div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega : M ≤ n.choose 2 - F)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega : M ≤ n.choose 2)))
    have hratio : u / (1-u) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hcost : u / (1-u) * ((F : ℝ)^2 / (2*N)) + 8*u*F^3/N^2 ≤ 1/n := by
      have ht : (F : ℝ)^2 / (2*N) + 8*u*F^3/N^2 ≤ 2*(F : ℝ)^2/N := by
        have hN' : 0 < N := hN0
        field_simp
        linarith only [mul_le_mul_of_nonneg_right hu1 (show 0 ≤ (F : ℝ)^3 by positivity),
          mul_le_mul_of_nonneg_right h4 (sq_nonneg (F : ℝ)),
          show 0 ≤ N * F^2 by positivity]
      have hb : 2*(F : ℝ)^2/N ≤ 1/n := by
        rw [div_le_div_iff₀ hN0 hn0]
        linarith only [hF, hN0]
      have ht' := mul_le_mul_of_nonneg_right hratio (show 0 ≤ (F : ℝ)^2/(2*N) by unfold N; positivity)
      linarith
    have hlog := mul_le_mul_of_nonneg_right (Real.log_le_log hq (sub_le_sub_left hu 1)) (Nat.cast_nonneg F)
    have hlow : -(1/(n : ℝ)) + F * Real.log (1-p) ≤ Real.log P := by
      change - -Real.log (1-u) * (F : ℝ) - u/(1-u)*((F : ℝ)^2/(2*N)) - 8*u*F^3/N^2 ≤ Real.log P at hl
      linarith only [hl, hcost, hlog]
    have he := Real.exp_le_exp.mpr hlow
    rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log hq, Real.exp_log hP] at he
    exact (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(1/(n : ℝ)))] :
      1 - 1/(n : ℝ) ≤ Real.exp (-(1/(n : ℝ)))) (pow_nonneg hq.le F)).trans he
  · refine (choose_sub_div_choose_le_exp_mul_pow (by omega : 1 ≤ n.choose 2) hp hp' F).trans ?_
    rw [mul_comm (1 + _)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
    have h1 : 1/(n : ℝ) ≤ 1 := (div_le_one hn0).mpr (by linarith)
    refine (Real.exp_le_exp.mpr hf').trans ((exp_le_one_add_add_sq (by positivity) h1).trans ?_)
    rw [show (2 : ℝ)/n = 2*(1/n) by ring]
    nlinarith [show 0 ≤ 1/(n : ℝ) by positivity]

private theorem v3_supply_sq_error {n a : ℕ} {p : ℝ} (fixed : Bool)
    (hn : 4 ≤ n) (ha : 2 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (hF : 8 * (2 * (a.choose 2 : ℝ))^2 * n ≤ n.choose 2)
    (hμ : v3Mu n p a ≤ n) (hmid : (∑ r ∈ Icc 1 (a-1), v3PairTerm n a p r) ≤ v3Mu n p a) :
    (∑ G ∈ v3Support fixed n p, v3Weight fixed p G *
      ((indepSetCount G a : ℝ) - v3Mu n p a)^2) ≤ 10 * v3Mu n p a := by
  let μ := v3Mu n p a
  let w := fun G : SimpleGraph (Fin n) => v3Weight fixed p G
  let S := v3Support fixed n p
  let I := fun G : SimpleGraph (Fin n) => (indepSetCount G a : ℝ)
  have hp1 : p ≤ 1 := by linarith
  have hq : 0 ≤ 1 - p := by linarith
  have hm : 0 ≤ μ := v3Mu_nonneg n a hp1
  have hn0 : 0 < (n : ℝ) := by positivity
  have hN : 2/(n : ℝ) ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast (show 2 ≤ n by omega))
  have h₁ : (1 - 1/(n : ℝ)) * μ ≤ ∑ G ∈ S, w G * I G := by
    rw [(v3_supply_moments fixed n a p).1]
    unfold μ v3Mu
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (v3_avoid_approx fixed hp hp' hn
      (by apply le_trans _ hF; gcongr; linarith [Nat.cast_nonneg (α := ℝ) (a.choose 2)])).1
        (Nat.cast_nonneg _)
  have hpair : (∑ r ∈ range (a+1), v3PairTerm n a p r) ≤ μ^2 + 2*μ := by
    have hsplit : range (a+1) = insert 0 (insert a (Icc 1 (a-1))) := by
      ext i; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit, sum_insert (by simp; omega), sum_insert (by simp; omega)]
    have hd : v3PairTerm n a p a = μ := by
      simp [v3PairTerm, μ, v3Mu, show 2 * a.choose 2 - a.choose 2 = a.choose 2 by omega]
    have hz : v3PairTerm n a p 0 ≤ μ^2 := by
      simp only [v3PairTerm, μ, v3Mu, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.sub_zero, Nat.choose_eq_zero_of_lt (by decide : 0 < 2)]
      rw [mul_pow, mul_comm 2 (a.choose 2), pow_mul, sq (n.choose a : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.choose_le_choose a (Nat.sub_le n a)))
          (Nat.cast_nonneg _)) (by positivity)
    change _ ≤ μ at hmid
    linarith
  have h₂ : (∑ G ∈ S, w G * I G ^ 2) ≤ (1 + 2/(n : ℝ)) * (μ^2 + 2*μ) := by
    rw [(v3_supply_moments fixed n a p).2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpair (by positivity : 0 ≤ 1 + 2/(n : ℝ)))
    rw [mul_sum]
    refine sum_le_sum fun r _ => ?_
    let F := 2 * a.choose 2 - r.choose 2
    have hf : (F : ℝ) ≤ 2 * (a.choose 2 : ℝ) := by exact_mod_cast (Nat.sub_le _ _)
    have hu := (v3_avoid_approx (F := F) fixed hp hp' hn (by apply le_trans _ hF; gcongr)).2
    unfold v3PairTerm
    rw [mul_left_comm (1 + _)]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hi : (∑ G ∈ S, w G * (I G - μ)^2) =
      (∑ G ∈ S, w G * I G ^ 2) - 2 * μ * (∑ G ∈ S, w G * I G) + μ^2 := by
    conv_rhs => arg 2; rw [← one_mul (μ^2), ← v3_weight_mass (n := n) fixed hp1]
    rw [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold w; ring
  change (∑ G ∈ S, w G * (I G - μ)^2) ≤ 10 * μ
  rw [hi]
  have hsmall : (1/(n : ℝ))*μ^2 ≤ μ := by
    rw [one_div, inv_mul_le_iff₀ hn0, sq]
    exact mul_le_mul_of_nonneg_right hμ hm
  rw [show 2/(n : ℝ) = 2*(1/n) by ring] at h₂ hN
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hm, hsmall, mul_le_mul_of_nonneg_right hN hm, hm]

/-- The intersecting-pair contribution is negligible even relative to
the mean, whose lower bound can tend to zero. -/
private theorem v3_supply_estimates {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c) :
    ∀ᶠ n in atTop, let a := v3ACut n (p n);
      8 * (2 * (a.choose 2 : ℝ))^2 * n ≤ n.choose 2 ∧
      (v3Mu n (p n) a ≤ Real.sqrt n / v3L n ^ 4 →
        (∑ r ∈ Icc 1 (a-1), v3PairTerm n a (p n) r) ≤ v3Mu n (p n) a) := by
  let C := 10/c
  have hc := hr.1
  have hC : 0 < C := by unfold C; positivity
  have h8 : Tendsto (fun n : ℕ => v3L n ^ 8 / n) atTop (𝓝 0) := by
    simpa [v3L] using tendsto_log_pow_div_rpow_zero 8 (by norm_num : (0 : ℝ) < 1)
  have h3 := (tendsto_log_pow_div_rpow_zero 3 (by norm_num : (0 : ℝ) < 1/10)).const_mul (2*C)
  have h' : Tendsto (fun n => 2 * C^2 / v3L n ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_log_nat_atTop)
  have hsum := h'.add h3
  rw [mul_zero, add_zero] at hsum
  filter_upwards [v3_cut_geometry hr, v3ACut_bounds hr, eventually_ge_atTop 4,
    tendsto_log_nat_atTop.eventually_ge_atTop 100,
    h8.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (32 * C^4))),
    hsum.eventually (Iio_mem_nhds zero_lt_one)] with n h ha hn hl h8n hb
  intro a
  obtain ⟨ha2, h2a, hp, hp', hsq, hlog, hlo, hhi, hca⟩ := h
  change 100 ≤ v3L n at hl
  have hL0 : 0 < v3L n := by linarith
  have hn0 : 0 < (n : ℝ) := by positivity
  change (a : ℝ) ≤ C * v3L n ^ 2 at hca
  constructor
  · have h0 : 2 * (a.choose 2 : ℝ) ≤ (C * v3L n ^ 2)^2 := by
      rw [choose_two_cast]
      apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg a) hca 2)
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h0 2) (by norm_num : (0 : ℝ) ≤ 8)) hn0.le)
    rw [div_lt_div_iff₀ hn0 (by positivity)] at h8n
    rw [choose_two_cast]
    have h1 : 2 ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    linarith only [mul_lt_mul_of_pos_right h8n hn0, mul_le_mul_of_nonneg_right h1 hn0.le]
  · intro hm
    refine (v3_pair_sum_bound (by omega) ha2 h2a hp hp' hl hsq hlog hlo hhi hm).trans ?_
    have hL1 : 1 < v3L n := by linarith
    refine le_trans ?_ ((one_div_le_one_div_of_le (Real.log_pos hL1)
      (by linarith [Real.log_le_sub_one_of_pos hL0] : Real.log (v3L n) ≤ v3L n)).trans ha.1)
    rw [le_div_iff₀ hL0, add_mul]
    have hex : Real.exp (-(v3L n)/10) = 1 / (n : ℝ) ^ ((1 : ℝ)/10) := by
      rw [Real.rpow_def_of_pos hn0, one_div, ← Real.exp_neg]
      unfold v3L
      congr 1
      ring
    rw [hex]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hca 2)
        (by norm_num : (0 : ℝ) ≤ 2)) (by positivity : 0 ≤ v3L n ^ 8)) hL0.le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hca
        (by positivity : 0 ≤ 2 * (1 / (n : ℝ) ^ ((1 : ℝ)/10)))) hL0.le)) ?_
    refine le_trans (le_of_eq ?_) (le_of_lt hb)
    change _ = 2*C^2 / v3L n ^ 3 + 2*C * (v3L n ^ 3 / (n : ℝ) ^ ((1 : ℝ)/10))
    field_simp

/-- Tightness about μ in either model. The estimate is uniform down to
μ = 1/log L. No assertion about a relative local Poisson law is used. -/
theorem v3_supply_tight {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4)
    (fixed : Bool) (δ : ℝ) (hd : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in l,
      v3GraphLaw fixed n (p n) (fun G => B < |v3SupplyNoise (p n) G|) ≤ δ := by
  let B := Real.sqrt (10/δ)
  have hB : 0 < B := by unfold B; positivity
  have hB' : δ * B^2 = 10 := by unfold B; rw [Real.sq_sqrt (by positivity)]; field_simp
  refine ⟨B, hB, ?_⟩
  filter_upwards [(v3_supply_estimates hr).filter_mono hl, (v3_cut_geometry hr).filter_mono hl,
    (v3ACut_bounds hr).filter_mono hl, hμ, (eventually_ge_atTop 4).filter_mono hl,
    tendsto_log_nat_atTop.eventually_gt_atTop 1 |>.filter_mono hl] with n hs hg ha hm hn hL
  let a := v3ACut n (p n)
  let μ := v3Mu n (p n) a
  have hpos : 0 < μ := (one_div_pos.mpr (Real.log_pos hL)).trans_le ha.1
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hmn : μ ≤ n := hm.trans ((div_le_self (Real.sqrt_nonneg _)
    (one_le_pow₀ hL.le)).trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩))
  have hp := hg.2.2.1
  have hp' := hg.2.2.2.1
  have hv := v3_supply_sq_error fixed hn hg.1 hp.le hp' hs.1 hmn (hs.2 hm)
  apply le_of_mul_le_mul_right _ (show 0 < B^2 * μ by positivity)
  rw [← mul_assoc δ, hB']
  refine le_trans ?_ hv
  rw [← v3_weight_event, sum_mul]
  refine sum_le_sum fun G _ => ?_
  have hw := v3_weight_nonneg fixed hp.le (hp'.trans (by norm_num)) G
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hw
  split_ifs with h
  · change B < |(μ - (indepSetCount G a : ℝ)) / Real.sqrt μ| at h
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos), lt_div_iff₀ (Real.sqrt_pos.mpr hpos),
      abs_sub_comm] at h
    have hsq := pow_le_pow_left₀ (by positivity) h.le 2
    rw [mul_pow, Real.sq_sqrt hpos.le, sq_abs] at hsq
    rw [one_mul]
    exact hsq
  · rw [zero_mul]
    exact sq_nonneg _

theorem v3_regime_prob {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c) :
    ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1 := by
  filter_upwards [v3_cut_geometry hr] with n h
  exact ⟨h.2.2.1.le, h.2.2.2.1.trans (by norm_num)⟩

/-- The same first integer works in both models. The only remaining
probabilistic input here is the conditional colouring estimate. -/
theorem v3_small_supply_two_point {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4)
    (fixed : Bool)
    (hmiss : Tendsto (fun n =>
      v3GraphLaw fixed n (p n) (V3LayerMiss (p n) (1 / 8))) l (𝓝 0))
    (hs : Tendsto (fun n => v3Sigma n (p n)) l (𝓝 0)) :
    Tendsto (fun n => v3GraphLaw fixed n (p n) (fun G =>
      v3Chi G ≠ v3FirstColor n (p n) ∧ v3Chi G ≠ v3FirstColor n (p n) + 1)) l (𝓝 0) :=
  v3_layer_two_point_of_tight fixed ((v3_regime_prob hr).filter_mono hl) hmiss
    (v3_supply_tight hr hl hμ fixed) hs

/-! ### The independent comparison law -/

private theorem v3_card_law (U : Finset α) (p : ℝ) (E : ℕ → Prop) [DecidablePred E] :
    powersetProb U p (fun T => E T.card) =
      ∑ j ∈ (range (U.card + 1)).filter E, binomProb U.card p j := by
  rw [powersetProb_eq_sum_fixedCardProb, sum_filter]
  refine sum_congr rfl fun j hj => ?_
  split_ifs with h
  · rw [fixedCardProb_eq_one_of_forall U (Nat.lt_succ_iff.mp (mem_range.mp hj))
      (fun T hT => by rwa [(mem_powersetCard.mp hT).2]), mul_one]
  · rw [fixedCardProb_eq_zero_of_forall U j (fun T hT => by rwa [(mem_powersetCard.mp hT).2]),
      mul_zero]

private theorem v3_card_cheb (U : Finset α) {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 < t) :
    powersetProb U p (fun S => t ≤ |(S.card : ℝ) - p * U.card|) ≤
      p * (1 - p) * U.card / t^2 := by
  rw [le_div_iff₀ (by positivity)]
  let m : ℝ := p * U.card
  have h := v3_subfamily_moments U p
  have hv : powersetExp U p (fun S => ((S.card : ℝ) - m)^2) = p * (1 - p) * U.card := by
    calc
      _ = powersetExp U p (fun S => (S.card : ℝ)^2) -
          2*m*powersetExp U p (fun S => (S.card : ℝ)) +
          m^2 * ∑ S ∈ U.powerset, bernoulliWeight U p S := by
        unfold powersetExp
        rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun S _ => by ring
      _ = _ := by rw [h.1, h.2, sum_bernoulliWeight]; unfold m; ring
  rw [← hv, powersetProb, powersetExp, powersetExp, sum_mul]
  refine sum_le_sum fun S _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (bernoulliWeight_nonneg U hp hp' S)
  split_ifs with hs
  · rw [one_mul]
    simpa only [sq_abs] using pow_le_pow_left₀ ht.le hs 2
  · rw [zero_mul]
    exact sq_nonneg _

/-! ### A one-sided bound for every disjoint fibre -/

private theorem v3_gnp_powerset {n : ℕ} (p : ℝ) (E : SimpleGraph (Fin n) → Prop) :
    gnpProb n p E = powersetProb (edgePairs n) p (fun T => E (graphOfFinset T)) := by
  rw [powersetProb_eq_sum_fixedCardProb, card_edgePairs, gnpProb_eq_sum_gnmProb]
  exact sum_congr rfl fun j _ => by rw [fixedCardProb_edgePairs_eq_gnmProb, gnpProb_edgeCard_eq]; rfl

theorem v3_force_size {n a : ℕ} {F : Finset (Finset (Fin n))}
    (hF : F ⊆ univ.powersetCard a) (hd : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id) :
    F.biUnion indepEdges ⊆ edgePairs n ∧
    (F.biUnion indepEdges).card = a.choose 2 * F.card ∧
    (F.biUnion indepEdges).card ≤ n*a := by
  have hcard : ∀ S ∈ F, S.card = a := fun _ h => (mem_powersetCard.mp (hF h)).2
  have hh : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) indepEdges := by
    intro S hS T hT hne
    by_contra h
    have h' := (not_disjoint_indepEdges_iff S T).mp h
    have hz : Disjoint S T := hd hS hT hne
    rw [disjoint_iff_inter_eq_empty.mp hz, card_empty] at h'
    omega
  have he : (F.biUnion indepEdges).card = a.choose 2 * F.card := by
    rw [card_biUnion hh, sum_congr rfl (show ∀ S ∈ F, (indepEdges S).card = a.choose 2 from
      fun S hS => by rw [card_indepEdges, hcard S hS]), sum_const, smul_eq_mul, mul_comm]
  refine ⟨biUnion_subset.mpr fun S _ => indepEdges_subset_edgePairs S, he, ?_⟩
  have hn := card_le_univ (F.biUnion id)
  rw [card_biUnion hd, Fintype.card_fin] at hn
  change ∑ S ∈ F, S.card ≤ n at hn
  rw [sum_congr rfl hcard, sum_const, smul_eq_mul] at hn
  rw [he, mul_comm]
  have hB : a.choose 2 ≤ a*a := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  exact (Nat.mul_le_mul_left F.card hB).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hn)

/-- A fibre is specified by two edge conditions, including the exclusion
of every unlisted independent a-set. -/
theorem v3_fiber_iff {n a : ℕ} {F : Finset (Finset (Fin n))}
    (hF : F ⊆ univ.powersetCard a) (G : SimpleGraph (Fin n)) :
    v3Family G a = F ↔ Disjoint G.edgeFinset (F.biUnion indepEdges) ∧
      ∀ B ∈ extraIndepEdgeFamily n a F, ¬ Disjoint G.edgeFinset B := by
  constructor
  · intro h
    constructor
    · rw [disjoint_left]
      intro e he h'
      obtain ⟨S, hS, he'⟩ := mem_biUnion.mp h'
      rw [← h] at hS
      exact disjoint_left.mp ((isIndepSet_iff_disjoint_edgeFinset G S).mp (mem_filter.mp hS).2) he' he
    · intro B hB
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hB
      obtain ⟨hU, hnot⟩ := mem_sdiff.mp hS
      intro hd
      exact hnot (h ▸ (show S ∈ v3Family G a from mem_filter.mpr
        ⟨hU, (isIndepSet_iff_disjoint_edgeFinset G S).mpr hd.symm⟩))
  · rintro ⟨hd, he⟩
    ext S
    rw [v3Family, mem_filter, isIndepSet_iff_disjoint_edgeFinset]
    constructor
    · rintro ⟨hU, hs⟩
      by_contra hn
      exact he _ (mem_image_of_mem indepEdges (Finset.mem_sdiff.mpr ⟨hU, hn⟩)) hs.symm
    · intro hs
      exact ⟨hF hs, hd.symm.mono_left (fun _ h => mem_biUnion.mpr ⟨S, hs, h⟩)⟩


private theorem v3_no_extra {n a : ℕ} (ha : 2 ≤ a) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) {F : Finset (Finset (Fin n))}
    (hF : F ⊆ univ.powersetCard a) (hB : F.biUnion indepEdges ⊆ edgePairs n) :
    powersetProb (edgePairs n \ F.biUnion indepEdges) q
      (fun T => ∀ B ∈ extraIndepEdgeFamily n a F, ¬ Disjoint T B) ≤
    Real.exp (-((n.choose a - F.card : ℕ) : ℝ) * (1-q)^(a.choose 2) +
      (∑ r ∈ Icc 1 (a-1), v3PairTerm n a p r) / 2) := by
  refine (janson_upper_sdiff_exp _ _ hB (hp.trans hpq) hq _ ?_).trans (Real.exp_le_exp.mpr ?_)
  · intro B h
    obtain ⟨S, _, rfl⟩ := mem_image.mp h
    exact indepEdges_subset_edgePairs _
  have hs : (∑ B ∈ extraIndepEdgeFamily n a F, (1-q)^B.card) =
      ((n.choose a - F.card : ℕ) : ℝ) * (1-q)^(a.choose 2) := by
    unfold extraIndepEdgeFamily
    rw [sum_image ((indepEdges_injOn_powersetCard ha).mono
      (show (↑((univ.powersetCard a : Finset (Finset (Fin n))) \ F) : Set (Finset (Fin n))) ⊆
        ↑(univ.powersetCard a : Finset (Finset (Fin n))) from fun _ h => (Finset.mem_sdiff.mp h).1))]
    rw [sum_congr rfl (show ∀ S ∈ (univ.powersetCard a : Finset (Finset (Fin n))) \ F,
      (1-q)^(indepEdges S).card = (1-q)^(a.choose 2) from fun S h => by
        rw [card_indepEdges, (mem_powersetCard.mp (mem_sdiff.mp h).1).2])]
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hF, card_powersetCard, card_univ, Fintype.card_fin]
  rw [hs, neg_mul]
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (jansonDelta_extraIndepEdgeFamily_le ha (hp.trans hpq) hq F).trans ?_
  have h1p : 0 ≤ 1-p := by linarith
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show Icc 2 (a-1) ⊆ Icc 1 (a-1) from fun _ h =>
      mem_Icc.mpr ⟨by have := (mem_Icc.mp h).1; omega, (mem_Icc.mp h).2⟩)
    (f := v3PairTerm n a p) (fun _ _ _ => by unfold v3PairTerm; positivity))
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hq) (sub_le_sub_left hpq _) _) (by positivity)

private theorem v3_tail_card {n a : ℕ} (hn : 4 ≤ n) (ha : 2 ≤ a)
    (hna : 64*(a : ℝ) ≤ n) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (B : Finset (Sym2 (Fin n))) (hB : B ⊆ edgePairs n) (hb : B.card ≤ n*a) :
    let U := edgePairs n \ B
    let q := p + 16*(a : ℝ)/n
    ⌊p * n.choose 2⌋₊ ≤ U.card ∧
    1 - 1/(a : ℝ)^2 ≤ powersetProb U q (fun T => ⌊p * n.choose 2⌋₊ ≤ T.card) := by
  intro U q
  have hn' : 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by positivity
  have ha0 : 0 < (a : ℝ) := by positivity
  have hq : q ≤ 1 := by
    unfold q
    rw [← le_sub_iff_add_le', div_le_iff₀ hn0]
    nlinarith
  have hq0 : 0 ≤ q := by unfold q; positivity
  have hN : (n : ℝ)^2/4 ≤ n.choose 2 ∧ (n.choose 2 : ℝ) ≤ (n : ℝ)^2 := by
    rw [choose_two_cast]
    constructor <;> nlinarith
  have hU : (U.card : ℝ) = (n.choose 2 : ℝ) - B.card := by
    unfold U
    rw [card_sdiff_of_subset hB, card_edgePairs, Nat.cast_sub (by simpa [card_edgePairs] using card_le_card hB)]
  have hB' : (B.card : ℝ) ≤ (n : ℝ)*a := by exact_mod_cast hb
  have h1 : 4*(n : ℝ)*a ≤ (n.choose 2 : ℝ)*(16*(a : ℝ)/n) := by
    rw [← mul_div_assoc, le_div_iff₀ hn0]
    nlinarith only [mul_le_mul_of_nonneg_right hN.1 ha0.le]
  have h2 : (B.card : ℝ)*q ≤ (n : ℝ)*a :=
    (mul_le_of_le_one_right (by positivity) hq).trans hB'
  have hf := Nat.floor_le (show 0 ≤ p * n.choose 2 by positivity)
  have hgap : (⌊p * n.choose 2⌋₊ : ℝ) + (n : ℝ)*a ≤ q * U.card := by
    rw [hU, mul_sub, mul_comm q (B.card : ℝ)]
    unfold q at *
    linarith only [hf, h1, h2, mul_pos hn0 ha0]
  constructor
  · have hu := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) U.card) hq
    exact_mod_cast (show (⌊p * n.choose 2⌋₊ : ℝ) ≤ U.card by nlinarith)
  · rw [sub_le_comm, ← powersetProb_compl]
    refine le_trans (powersetProb_mono hq0 hq ?_) ((v3_card_cheb U hq0 hq
      (mul_pos hn0 ha0)).trans ?_)
    · intro T _ ht
      have h : (T.card : ℝ) < ⌊p * n.choose 2⌋₊ := by exact_mod_cast lt_of_not_ge ht
      exact le_trans (by linarith only [hgap, h] : (n : ℝ)*a ≤ -((T.card : ℝ) - q * U.card))
        (neg_le_abs _)
    · rw [div_le_div_iff₀ (by positivity) (by positivity), mul_pow, one_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact (mul_le_of_le_one_left (by positivity)
        ((mul_le_of_le_one_right hq0 (by linarith : 1-q ≤ 1)).trans hq)).trans
          (by linarith [hN.2, Nat.cast_nonneg (α := ℝ) B.card])



private theorem v3_fiber_raw {n a : ℕ} (hn : 4 ≤ n) (ha : 2 ≤ a)
    (hna : 64*(a : ℝ) ≤ n) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    {F : Finset (Finset (Fin n))} (hF : F ⊆ univ.powersetCard a)
    (hd : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id) (fixed : Bool) :
    ∃ q : ℝ, p ≤ q ∧ q ≤ p + 16*(a : ℝ)/n ∧
      v3GraphLaw fixed n p (fun G => v3Family G a = F) * (1 - 1/(a : ℝ)^2) ≤
        ((1-p)^(a.choose 2))^F.card * Real.exp (8*(a : ℝ)/n) *
        Real.exp (-((n.choose a - F.card : ℕ) : ℝ) * (1-q)^(a.choose 2) +
          (∑ r ∈ Icc 1 (a-1), v3PairTerm n a p r) / 2) := by
  obtain ⟨hB, hc, hb⟩ := v3_force_size hF hd
  let B := F.biUnion indepEdges
  let U := edgePairs n \ B
  let E := fun T => ∀ C ∈ extraIndepEdgeFamily n a F, ¬ Disjoint T C
  have hn0 : 0 < (n : ℝ) := by positivity
  have ha' : 2 ≤ (a : ℝ) := by exact_mod_cast ha
  have h1p : 0 ≤ 1-p := by linarith
  have htail : 0 ≤ 1-1/(a : ℝ)^2 := sub_nonneg.mpr
    (div_le_one_of_le₀ (by nlinarith) (sq_nonneg _))
  cases fixed
  · refine ⟨p, le_rfl, le_add_of_nonneg_right (by positivity), ?_⟩
    change gnpProb n p _ * _ ≤ _
    rw [v3_gnp_powerset]
    refine (mul_le_of_le_one_right (powersetProb_nonneg hp (by linarith) _)
      (sub_le_self _ (by positivity))).trans ?_
    refine (powersetProb_mono hp (by linarith) (E₂ := fun T => Disjoint T B ∧ E T) ?_).trans ?_
    · intro T hT h
      have hh := (v3_fiber_iff hF _).mp h
      rwa [edgeFinset_graphOfFinset (mem_powerset.mp hT)] at hh
    rw [powersetProb_disjoint_and _ _ hB, hc, pow_mul]
    exact mul_le_mul (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
      (v3_no_extra ha hp le_rfl (by linarith) hF hB)
      (powersetProb_nonneg hp (by linarith) _) (by positivity)
  · let q := p + 16*(a : ℝ)/n
    have hpq : p ≤ q := le_add_of_nonneg_right (by positivity)
    have hq : q ≤ 1 := by
      unfold q
      rw [← le_sub_iff_add_le', div_le_iff₀ hn0]
      nlinarith
    refine ⟨q, hpq, le_rfl, ?_⟩
    let M := ⌊p * n.choose 2⌋₊
    obtain ⟨hm, ht⟩ := v3_tail_card hn ha hna hp hp' B hB hb
    have hsub : gnmProb n M (fun G => v3Family G a = F) ≤
        gnmProb n M (fun G => Disjoint G.edgeFinset B) * fixedCardProb U M E := by
      refine (gnmProb_mono n M (E₂ := fun G => Disjoint G.edgeFinset B ∧ E G.edgeFinset)
        (fun _ h => (v3_fiber_iff hF _).mp h)).trans ?_
      rw [gnmProb_cond_disjoint_eq_fixedCardProb hB (fun G => E G.edgeFinset)]
      apply mul_le_mul_of_nonneg_left _ (gnmProb_nonneg _ _ _)
      apply fixedCardProb_mono_event
      intro T hT
      rw [edgeFinset_graphOfFinset (Subset.trans (mem_powersetCard.mp hT).1 Finset.sdiff_subset)]
      exact id
    have hprob : gnmProb n M (fun G => Disjoint G.edgeFinset B) ≤
        ((1-p)^(a.choose 2))^F.card * Real.exp (8*(a : ℝ)/n) := by
      have hN : 1 ≤ n.choose 2 := Nat.choose_pos (by omega)
      have hd' : 2*(B.card : ℝ)/n.choose 2 ≤ 8*(a : ℝ)/n := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hN) hn0, choose_two_cast]
        have hr : (B.card : ℝ) ≤ (n : ℝ)*a := by exact_mod_cast hb
        have hn' : 4 ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [mul_le_mul_of_nonneg_right hr hn0.le,
          mul_nonneg (show 0 ≤ (n : ℝ)*a by positivity) (show 0 ≤ (n : ℝ)-2 by linarith)]
      have h := v3_weight_avoid true p hB
      simp only [v3GraphLaw, v3Avoid, ↓reduceIte] at h
      rw [show gnmProb n M (fun G => Disjoint G.edgeFinset B) =
        gnmProb n M (fun G => Disjoint B G.edgeFinset) by simp [disjoint_comm], h]
      refine (choose_sub_div_choose_le_exp_mul_pow hN hp hp' B.card).trans ?_
      rw [← pow_mul, ← hc]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd') (by positivity)
    refine (mul_le_mul_of_nonneg_right hsub htail).trans ?_
    rw [mul_assoc]
    refine mul_le_mul hprob ?_ (mul_nonneg (fixedCardProb_nonneg _ _ _) htail) (by positivity)
    refine (mul_le_mul_of_nonneg_left ht (fixedCardProb_nonneg U M E)).trans ?_
    refine (fixedCardProb_mul_tail_le_powersetProb U hm (hp.trans hpq) hq ?_).trans
      (v3_no_extra ha hp hpq hq hF hB)
    intro T _ W _ htw h C hC hdis
    exact h C hC (hdis.mono_left htw)

noncomputable def v3FamilyError (n a : ℕ) (p : ℝ) : ℝ :=
  8*(a : ℝ)/n + (∑ r ∈ Icc 1 (a-1), v3PairTerm n a p r)/2 +
    v3Mu n p a * (32*(a : ℝ)^3/n + (1-p)^(a.choose 2))

/-- One-sided domination for every disjoint labelled family. -/
theorem v3_family_domination {n a : ℕ} (hn : 4 ≤ n) (ha : 2 ≤ a)
    (hna : 64*(a : ℝ) ≤ n) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ht : (1-p)^(a.choose 2) ≤ 1/2)
    {F : Finset (Finset (Fin n))} (hF : F ⊆ univ.powersetCard a)
    (hd : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id) (fixed : Bool) :
    v3GraphLaw fixed n p (fun G => v3Family G a = F) * (1 - 1/(a : ℝ)^2) ≤
      bernoulliWeight (univ.powersetCard a) ((1-p)^(a.choose 2)) F *
        Real.exp (v3FamilyError n a p) := by
  obtain ⟨q, hpq, hq, h⟩ := v3_fiber_raw hn ha hna hp hp' hF hd fixed
  have hn0 : 0 < (n : ℝ) := by positivity
  have h1p : 0 < 1-p := by linarith
  let t := (1-p)^a.choose 2
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ha0 : 0 < (a : ℝ) := by positivity
  have hd' : t * (1 - 32*(a : ℝ)^3/n) ≤ (1-q)^a.choose 2 := by
    have hB : (a.choose 2 : ℝ) ≤ (a : ℝ)^2 := by rw [choose_two_cast]; nlinarith
    have hu : 0 ≤ 1 + -(32*(a : ℝ)/n) := by
      have : 32*(a : ℝ)/n ≤ 1 := by rw [div_le_iff₀ hn0]; linarith
      linarith
    have hl : (1-p)*(1 + -(32*(a : ℝ)/n)) ≤ 1-q := by
      rw [mul_div_assoc] at hq ⊢
      linarith only [hq, mul_le_mul_of_nonneg_right hp' (show 0 ≤ (a : ℝ)/n by positivity)]
    refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg h1p.le hu) hl (a.choose 2))
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ ht0
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(32*(a : ℝ)/n)) (a.choose 2))
    rw [mul_neg, ← mul_div_assoc, ← sub_eq_add_neg]
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (by nlinarith only [mul_le_mul_of_nonneg_right hB ha0.le]) hn0.le) _
  refine h.trans ?_
  unfold bernoulliWeight
  rw [card_powersetCard, card_univ, Fintype.card_fin, mul_assoc, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let k := n.choose a - F.card
  have hl : 0 < 1-t := by change t ≤ 1/2 at ht; linarith
  change _ ≤ (1-t)^k * Real.exp _
  rw [← Real.exp_log hl, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  have hk : (k : ℝ) ≤ n.choose a := by exact_mod_cast Nat.sub_le _ _
  have he := mul_le_mul_of_nonneg_right hk (show 0 ≤ t*(32*(a : ℝ)^3/n + t) by positivity)
  unfold v3FamilyError v3Mu
  dsimp [k, t] at *
  linarith only [he, mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α := ℝ) (n.choose a-F.card)),
    mul_le_mul_of_nonneg_left (le_log_one_sub_quad ht0 ht) (Nat.cast_nonneg (α := ℝ) (n.choose a-F.card))]



private theorem v3_family_upper {n a : ℕ} (hn : 4 ≤ n) (ha : 2 ≤ a)
    (hna : 64*(a : ℝ) ≤ n) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ht : (1-p)^(a.choose 2) ≤ 1/2) (fixed : Bool)
    (E : Finset (Finset (Fin n)) → Prop) :
    v3GraphLaw fixed n p (fun G => E (v3Family G a)) ≤
      powersetProb (univ.powersetCard a) ((1-p)^(a.choose 2)) E +
        (v3GraphLaw fixed n p (fun G => ¬ V3Disjoint G a) + 1/(a : ℝ)^2 +
          (Real.exp (v3FamilyError n a p) - 1)) := by
  let P := v3GraphLaw fixed n p
  let t := (1-p)^a.choose 2
  let V := (univ : Finset (Fin n)).powersetCard a
  let A := V.powerset.filter E
  let D := A.filter (fun F : Finset (Finset (Fin n)) => Set.PairwiseDisjoint (F : Set (Finset (Fin n))) id)
  let B := fun G : SimpleGraph (Fin n) => ¬ V3Disjoint G a
  let X := fun G : SimpleGraph (Fin n) => ∃ F ∈ D, v3Family G a = F
  have hp1 : p ≤ 1 := by linarith
  have h1p : 0 ≤ 1-p := by linarith
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht1 : t ≤ 1 := ht.trans (by norm_num)
  have hmono : ∀ {U W}, (∀ x, U x → W x) → P U ≤ P W := by
    cases fixed
    · exact fun h => gnpProb_mono hp hp1 h
    · exact fun h => gnmProb_mono _ _ h
  have hadd : ∀ U W, P (fun G => U G ∨ W G) ≤ P U + P W := by
    cases fixed
    · exact gnpProb_union_le hp hp1
    · exact gnmProb_union_le _ _
  have hzero : P (fun _ => False) = 0 := by
    cases fixed <;> simp [P, v3GraphLaw, gnpProb, gnmProb]
  have hu : P (fun _ => True) = 1 := by
    unfold P
    rw [← v3_weight_event]
    simpa using v3_weight_mass (n := n) fixed hp1
  have hs : P (fun G => E (v3Family G a)) ≤ P B + P X := by
    refine (hmono ?_).trans (hadd B X)
    intro G hG
    by_cases h : V3Disjoint G a
    · exact Or.inr ⟨v3Family G a, mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_powerset.mpr (filter_subset _ _), hG⟩, h⟩, rfl⟩
    · exact Or.inl h
  have ha' : 2 ≤ (a : ℝ) := by exact_mod_cast ha
  have htail : 0 ≤ 1-1/(a : ℝ)^2 := sub_nonneg.mpr
    (div_le_one_of_le₀ (by nlinarith) (sq_nonneg _))
  have hx : P X * (1-1/(a : ℝ)^2) ≤ powersetProb V t E * Real.exp (v3FamilyError n a p) := by
    rw [powersetProb_eq_sum_filter]
    refine (mul_le_mul_of_nonneg_right (v3_union_bound P hmono hzero hadd D
      (fun F G => v3Family G a = F)) htail).trans ?_
    rw [sum_mul, sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show D ⊆ A from filter_subset _ A)
      (fun F _ _ => mul_nonneg (bernoulliWeight_nonneg V ht0 ht1 F) (Real.exp_pos _).le))
    refine sum_le_sum fun F hF => ?_
    obtain ⟨hmem, hd⟩ := mem_filter.mp hF
    exact v3_family_domination hn ha hna hp hp' ht (mem_powerset.mp (mem_filter.mp hmem).1) hd fixed
  have hX := (hmono (U := X) (fun _ _ => trivial)).trans_eq hu
  have he : 0 ≤ v3FamilyError n a p := by
    have hsum : 0 ≤ ∑ r ∈ Icc 1 (a-1), v3PairTerm n a p r :=
      sum_nonneg fun _ _ => by unfold v3PairTerm; positivity
    unfold v3FamilyError v3Mu
    positivity
  change P _ ≤ powersetProb V t E + (P B + _ + _)
  linarith only [hs, hx, mul_le_mul_of_nonneg_right hX (by positivity : 0 ≤ 1/(a : ℝ)^2),
    mul_le_mul_of_nonneg_right (powersetProb_le_one (S := V) ht0 ht1 E)
      (sub_nonneg.mpr (Real.one_le_exp he))]

private theorem v3_law_compl {n : ℕ} (fixed : Bool) {p : ℝ} (hp : p ≤ 1)
    (E : SimpleGraph (Fin n) → Prop) :
    v3GraphLaw fixed n p (fun G => ¬ E G) = 1 - v3GraphLaw fixed n p E := by
  rw [← v3_weight_event, ← v3_weight_event, ← v3_weight_mass (n := n) fixed hp,
    ← sum_sub_distrib]
  exact sum_congr rfl fun G _ => by by_cases h : E G <;> simp [h, v3_weight_mass fixed hp]

noncomputable def v3Trial (n : ℕ) (p : ℝ) : ℝ :=
  (1-p)^(v3ACut n p).choose 2

theorem v3_cut_top {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c) :
    Tendsto (fun n => (v3ACut n (p n) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_log_nat_atTop
  filter_upwards [v3_cut_geometry hr, tendsto_log_nat_atTop.eventually_gt_atTop 0,
    (v3Regime_basic_asymp hr).1.eventually (Iio_mem_nhds zero_lt_one)] with n h hl hq
  change 0 < v3L n at hl
  change v3L n ≤ _
  linarith only [hl, h.2.2.2.2.2.2.1, mul_le_of_le_one_left
    (Nat.cast_nonneg (α := ℝ) (v3ACut n (p n))) (le_of_lt hq)]

private theorem v3_trials_ev {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c) :
    ∀ᶠ n in atTop, 64*(v3ACut n (p n) : ℝ) ≤ n ∧ 0 < v3Trial n (p n) ∧
      v3Trial n (p n) ≤ 1/(n : ℝ) ∧ v3Trial n (p n) ≤ 1/2 := by
  have hc := hr.1
  have h := (tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1)).const_mul (64*(10/c))
  rw [mul_zero] at h
  filter_upwards [v3_cut_geometry hr, (v3_cut_top hr).eventually_ge_atTop 3,
    eventually_ge_atTop 4, tendsto_log_nat_atTop.eventually_gt_atTop 0,
    h.eventually (Iio_mem_nhds zero_lt_one)] with n hg ha hn hL h'
  let a := v3ACut n (p n)
  obtain ⟨_, _, hp, hp', _, _, hlo, _, hca⟩ := hg
  have hn0 : 0 < (n : ℝ) := by positivity
  have hp1 : 0 < 1-p n := by linarith
  change 0 < v3L n at hL
  change 64*(10/c)*(v3L n ^ 2 / (n : ℝ)^(1 : ℝ)) < 1 at h'
  rw [Real.rpow_one, ← mul_div_assoc, div_lt_iff₀ hn0] at h'
  have hu : v3Trial n (p n) ≤ 1/(n : ℝ) := by
    have hq : 0 ≤ v3q (p n) := neg_nonneg.mpr (Real.log_nonpos hp1.le (by linarith))
    have hb : (a : ℝ) ≤ a.choose 2 := by rw [choose_two_cast]; change 3 ≤ (a : ℝ) at ha; nlinarith
    have he : v3Trial n (p n) = Real.exp (-(v3q (p n) * (a.choose 2 : ℝ))) := by
      rw [v3q, neg_mul, neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hp1]
      rfl
    rw [he, one_div, ← Real.exp_log hn0, ← Real.exp_neg, Real.exp_le_exp]
    change -(v3q (p n) * (a.choose 2 : ℝ)) ≤ -v3L n
    linarith only [hL, hlo, mul_le_mul_of_nonneg_left hb hq]
  exact ⟨by linarith only [h', hca], by unfold v3Trial; positivity, hu,
    hu.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega)))⟩

theorem v3_trial_zero {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c) :
    Tendsto (fun n => v3Trial n (p n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    ((v3_trials_ev hr).mono fun _ h => h.2.1.le) ((v3_trials_ev hr).mono fun _ h => h.2.2.1)
private theorem v3_overlap_zero {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4)
    : Tendsto (fun n => ∑ r ∈ Icc 1 (v3ACut n (p n)-1),
        v3PairTerm n (v3ACut n (p n)) (p n) r) l (𝓝 0) := by
  have hL : Tendsto v3L l atTop := tendsto_log_nat_atTop.mono_left hl
  have h₁ : Tendsto (fun n => 2 * (10 / c)^2 / v3L n ^ 4) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hL)
  have h₂ := ((tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1/10)).mono_left hl).const_mul
    (2 * (10 / c))
  have h := h₁.add h₂
  rw [mul_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [(v3_cut_geometry hr).filter_mono hl] with n hn
    have h1 : 0 ≤ 1 - p n := by linarith [hn.2.2.2.1]
    exact sum_nonneg fun _ _ => by unfold v3PairTerm; positivity
  · filter_upwards [(v3_cut_geometry hr).filter_mono hl, (eventually_ge_atTop 2).filter_mono hl,
      hμ, hL.eventually_ge_atTop 100] with n hn hn2 hm hl'
    obtain ⟨ha, h2a, hp, hp', hsq, hlog, hlo, hhi, hC⟩ := hn
    refine (v3_pair_sum_bound hn2 ha h2a hp hp' hl' hsq hlog hlo hhi hm).trans ?_
    have hL0 : 0 < v3L n := by linarith
    have hex : Real.exp (-(v3L n)/10) = 1 / (n : ℝ) ^ ((1 : ℝ)/10) := by
      rw [Real.rpow_def_of_pos (by positivity), one_div, ← Real.exp_neg]
      unfold v3L
      congr 1
      ring
    apply add_le_add
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hC 2) (by norm_num : (0 : ℝ) ≤ 2))
        (by positivity : 0 ≤ v3L n ^ 8)).trans_eq (by field_simp)
    · rw [hex]
      apply (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ 2 * (1 / (n : ℝ) ^ ((1 : ℝ)/10)))).trans_eq
      unfold v3L
      ring



private theorem v3_family_error_zero {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4) :
    Tendsto (fun n => v3FamilyError n (v3ACut n (p n)) (p n)) l (𝓝 0) := by
  let C := 10/c
  have hc := hr.1
  have hC : 0 < C := by unfold C; positivity
  have h₂ := ((tendsto_log_pow_div_rpow_zero 2 (by norm_num : (0 : ℝ) < 1)).mono_left hl).const_mul (8*C)
  have h₆ := ((tendsto_log_pow_div_rpow_zero 6 (by norm_num : (0 : ℝ) < 1/2)).mono_left hl).const_mul
    (32*C^3)
  have h₀ : Tendsto (fun n : ℕ => 1 / Real.sqrt n) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.mono_left hl))
  have h := (h₂.add ((v3_overlap_zero hr hl hμ).div_const 2)).add (h₆.add h₀)
  simp only [mul_zero, zero_div, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [(v3_cut_geometry hr).filter_mono hl] with n hg
    have h1 : 0 ≤ 1 - p n := by linarith [hg.2.2.2.1]
    have hs : 0 ≤ ∑ r ∈ Icc 1 (v3ACut n (p n)-1), v3PairTerm n (v3ACut n (p n)) (p n) r :=
      sum_nonneg fun _ _ => by unfold v3PairTerm; positivity
    unfold v3FamilyError v3Mu
    positivity
  · filter_upwards [(v3_cut_geometry hr).filter_mono hl, (v3_trials_ev hr).filter_mono hl,
      (eventually_ge_atTop 4).filter_mono hl, hμ,
      (tendsto_log_nat_atTop.eventually_ge_atTop 1).filter_mono hl] with n hg ht hn hm hL
    let a := v3ACut n (p n)
    have hca : (a : ℝ) ≤ C * v3L n ^ 2 := hg.2.2.2.2.2.2.2.2
    have hn0 : 0 < (n : ℝ) := by positivity
    have h1 : 0 ≤ 1 - p n := by linarith [hg.2.2.2.1]
    rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
    unfold v3FamilyError
    apply add_le_add
    · refine add_le_add ?_ le_rfl
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hca (by norm_num :
        (0 : ℝ) ≤ 8)) hn0.le).trans_eq (by unfold v3L; ring)
    · refine (mul_le_mul (hm.trans (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hL)))
        (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hca 3) (by norm_num : (0 : ℝ) ≤ 32)) hn0.le)
          ht.2.2.1) (add_nonneg (by positivity) ht.2.1.le) (Real.sqrt_nonneg _)).trans_eq ?_
      unfold v3L
      field_simp
      ring_nf
      exact Real.sq_sqrt hn0.le

/-- Total variation comparison in the small-supply range, tested on
arbitrary events of the whole family, in either model. -/
theorem v3_family_comparison {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4)
    (fixed : Bool) (E : ∀ n, Finset (Finset (Fin n)) → Prop) :
    Tendsto (fun n =>
      v3GraphLaw fixed n (p n) (fun G => E n (v3Family G (v3ACut n (p n)))) -
      powersetProb (univ.powersetCard (v3ACut n (p n))) (v3Trial n (p n)) (E n)) l (𝓝 0) := by
  have h₁ : Tendsto (fun n => 1/(v3ACut n (p n) : ℝ)^2) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      ((v3_cut_top hr).mono_left hl))
  have h := ((v3_disjoint_whp hr hl hμ fixed).add h₁).add
    (((Real.continuous_exp.tendsto 0).comp (v3_family_error_zero hr hl hμ)).sub_const 1)
  simp only [Function.comp_def, Real.exp_zero, sub_self, add_zero] at h
  have h' := h.neg
  rw [neg_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' h ?_ ?_
  · filter_upwards [(v3_cut_geometry hr).filter_mono hl, (v3_trials_ev hr).filter_mono hl,
      (eventually_ge_atTop 4).filter_mono hl] with n hg ht hn
    have h := v3_family_upper hn hg.1 ht.1 hg.2.2.1.le hg.2.2.2.1 ht.2.2.2 fixed
      (fun F => ¬ E n F)
    rw [v3_law_compl fixed (hg.2.2.2.1.trans (by norm_num))
      (fun G => E n (v3Family G (v3ACut n (p n)))), powersetProb_compl] at h
    unfold v3Trial
    linarith only [h]
  · filter_upwards [(v3_cut_geometry hr).filter_mono hl, (v3_trials_ev hr).filter_mono hl,
      (eventually_ge_atTop 4).filter_mono hl] with n hg ht hn
    exact sub_le_iff_le_add'.mpr (v3_family_upper hn hg.1 ht.1 hg.2.2.1.le hg.2.2.2.1
      ht.2.2.2 fixed (E n))

private theorem v3_reflect {β : ℕ → Type} [∀ n, DecidableEq (β n)]
    (U : ∀ n, Finset (β n)) {l : Filter ℕ} (t μ : ℕ → ℝ)
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ n in l, 0 < t n ∧ t n < 1)
    (hm : Tendsto μ l atTop)
    (hc : ∀ y, Tendsto (fun n => powersetProb (U n) (t n) (fun F =>
      ((F.card : ℝ) - μ n) / Real.sqrt (μ n * (1-t n)) ≤ y)) l (𝓝 (stdNormalCDF y))) (x : ℝ) :
    Tendsto (fun n => powersetProb (U n) (t n) (fun F =>
      (μ n - (F.card : ℝ)) / Real.sqrt (μ n) ≤ x)) l (𝓝 (stdNormalCDF x)) := by
  have hroot := (ht.const_sub 1).sqrt
  rw [sub_zero, Real.sqrt_one] at hroot
  have hlim := tendsto_const_nhds (x := -x) |>.div hroot one_ne_zero
  rw [div_one] at hlim
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let w := ε/3
  have hw : 0 < w := by unfold w; positivity
  let y := -x-w
  let z := -x+w
  have hy := stdNormalCDF_sub_le_abs y (-x)
  have hz := stdNormalCDF_sub_le_abs z (-x)
  rw [show y - -x = -w by unfold y; ring, abs_neg, abs_of_pos hw, abs_le] at hy
  rw [show z - -x = w by unfold z; ring, abs_of_pos hw, abs_le] at hz
  filter_upwards [hp, hm.eventually_gt_atTop 0, Metric.tendsto_nhds.mp hlim w hw,
    Metric.tendsto_nhds.mp (hc y) w hw, Metric.tendsto_nhds.mp (hc z) w hw]
    with n hp' hm' hx hlo hhi
  rw [Real.dist_eq, abs_lt] at hlo hhi hx ⊢
  have ht' := sub_pos.mpr hp'.2
  simp only [Pi.div_apply] at hx
  have hq := Real.sqrt_pos.mpr ht'
  let X := fun F : Finset (β n) => ((F.card : ℝ)-μ n)/Real.sqrt (μ n*(1-t n))
  let Y := fun F : Finset (β n) => (μ n-(F.card : ℝ))/Real.sqrt (μ n)
  have he (F : Finset (β n)) : X F = -Y F / Real.sqrt (1-t n) := by
    unfold X Y
    rw [Real.sqrt_mul hm'.le]
    field_simp
    ring
  have hl' : powersetProb (U n) (t n) (fun F => ¬ X F ≤ z) ≤
      powersetProb (U n) (t n) (fun F => Y F ≤ x) := by
    refine powersetProb_mono hp'.1.le hp'.2.le fun F _ h => ?_
    rw [he, not_le] at h
    have h' : -x / Real.sqrt (1-t n) < z := by unfold z; linarith only [hx.2]
    exact le_of_lt (neg_lt_neg_iff.mp ((div_lt_div_iff_of_pos_right hq).mp (h'.trans h)))
  have hu' : powersetProb (U n) (t n) (fun F => Y F ≤ x) ≤
      powersetProb (U n) (t n) (fun F => ¬ X F ≤ y) := by
    refine powersetProb_mono hp'.1.le hp'.2.le fun F _ h => ?_
    rw [he, not_le]
    exact lt_of_lt_of_le (by unfold y; linarith only [hx.1] : y < -x / Real.sqrt (1-t n))
      (div_le_div_of_nonneg_right (neg_le_neg h) hq.le)
  rw [powersetProb_compl] at hl' hu'
  have hε' : ε = 3*w := by unfold w; ring
  unfold X Y at hl' hu'
  constructor <;> linarith only [hε', hw, hlo.1, hhi.2, hy.1, hz.2, hl', hu', stdNormalCDF_symm x]
open MeasureTheory in
/-- De Moivre–Laplace for a varying finite universe. This generalizes
`binomial_clt_gnp` from edge counts to Bernoulli subfamilies. -/
theorem v3_subfamily_clt {β : ℕ → Type} [∀ n, DecidableEq (β n)]
    (U : ∀ n, Finset (β n)) {l : Filter ℕ} (hN : ∀ᶠ n in l, 100 ≤ (U n).card) (p : ℕ → ℝ)
    (hp0 : ∀ᶠ n : ℕ in l, 0 < p n)
    (hp1 : ∀ᶠ n : ℕ in l, p n < 1)
    (hvar_top : Tendsto (fun n : ℕ => p n * (1 - p n) * ((U n).card : ℝ)) l atTop)
    (t : ℝ) :
    Tendsto
      (fun n : ℕ =>
        powersetProb (U n) (p n) (fun G =>
          ((G.card : ℝ) - p n * ((U n).card : ℝ))
            / Real.sqrt (p n * (1 - p n) * ((U n).card : ℝ)) ≤ t))
      l (nhds (stdNormalCDF t)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  -- Choose `R ≥ max (max (|t| + 2) (10 / η)) η`:
  set R : ℝ := max (max (|t| + 2) (10 / η)) η
  have hR_ge2 : 2 ≤ R := le_trans (by linarith [abs_nonneg t]) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hR_gt_t : -R + 2 ≤ t ∧ t ≤ R - 2 := by
    have h1 : |t| + 2 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 := abs_le.mp (show |t| ≤ R - 2 by linarith)
    exact ⟨by linarith [h2.1], h2.2⟩
  have hR_ge_η : η ≤ R := le_max_right _ _
  have hR_tail : 1 / R ≤ η / 10 := by
    have h1 : 10 / η ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
    rw [div_le_div_iff₀ (by linarith only [hR_ge2]) (by norm_num)]
    have h2 := (div_le_iff₀ hη).mp h1
    linarith only [h2]
  have hR2_tail : 1 / R ^ 2 ≤ η / 10 := by
    have h1 : 1 / R ^ 2 ≤ 1 / R := one_div_le_one_div_of_le (by linarith only [hR_ge2]) (by nlinarith only [hR_ge2])
    linarith only [h1, hR_tail]
  -- Wait for `σ = √(p(1-p)N)` huge enough that `20 R^3 / σ ≤ min (1/2) (η / (100 * R))` and `4 R ≤ σ`:
  set σ_req : ℝ := max (max (100 * R) (4000 * R ^ 4 / η)) (100 * R / η)
  have hσ_ev : ∀ᶠ n : ℕ in l, σ_req ≤ Real.sqrt (p n * (1 - p n) * ((U n).card : ℝ)) := by
    have h1 := hvar_top.eventually_ge_atTop (σ_req ^ 2)
    filter_upwards [h1] with n hn
    exact Real.le_sqrt_of_sq_le hn
  have hfin : ∀ᶠ n : ℕ in l,
      dist (powersetProb (U n) (p n) (fun G =>
        ((G.card : ℝ) - p n * ((U n).card : ℝ))
          / Real.sqrt (p n * (1 - p n) * ((U n).card : ℝ)) ≤ t)) (stdNormalCDF t) < η := by
    filter_upwards [hN, hp0, hp1, hσ_ev] with n hn hp_pos hp_lt1 hσ_ge
    set N := (U n).card
    set μ : ℝ := p n * (N : ℝ)
    set σ : ℝ := Real.sqrt (p n * (1 - p n) * (N : ℝ))
    have h1p : 0 < 1 - p n := by linarith
    have hN100 : 100 ≤ N := hn
    have hσ_100R : 100 * R ≤ σ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hσ_ge
    have hσ_R4 : 4000 * R ^ 4 / η ≤ σ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hσ_ge
    have hσ_Rη : 100 * R / η ≤ σ := le_trans (le_max_right _ _) hσ_ge
    have hσ_pos : 0 < σ := by linarith only [hσ_100R, hR_ge2]
    have hσ_sq : σ ^ 2 = p n * (1 - p n) * (N : ℝ) := Real.sq_sqrt (by positivity)
    have hR_sm1 : R * σ ≤ (1 / 4 : ℝ) * (p n * (N : ℝ)) := by
      have h1 : σ ^ 2 ≤ p n * (N : ℝ) := by rw [hσ_sq]; nlinarith [hp_pos, h1p, Nat.cast_nonneg (α := ℝ) N]
      nlinarith only [h1, hσ_100R, hR_ge2]
    have hR_sm2 : R * σ ≤ (1 / 4 : ℝ) * ((1 - p n) * (N : ℝ)) := by
      have h1 : σ ^ 2 ≤ (1 - p n) * (N : ℝ) := by rw [hσ_sq]; nlinarith [hp_pos, h1p, Nat.cast_nonneg (α := ℝ) N]
      nlinarith only [h1, hσ_100R, hR_ge2]
    -- Split `powersetProb (X ≤ t)` into `X < -R` (mass `≤ 1/R²` by Chebyshev) and `-R ≤ X ≤ t` (sum over `M ∈ Icc M_lo M_hi`):
    set M_lo : ℕ := Nat.ceil (μ - R * σ)
    set M_hi : ℕ := Nat.floor (μ + t * σ)
    have hμ_ge : R * σ + 1 ≤ μ := by nlinarith only [hR_sm1, hσ_100R, hR_ge2]
    have hμ_sub_pos : 0 ≤ μ - R * σ := by linarith only [hμ_ge]
    have hμ_add_pos : 0 ≤ μ + t * σ := by nlinarith only [hμ_ge, hR_gt_t.1, hσ_pos]
    have hMlo_le_hi : M_lo ≤ M_hi := by
      have h1 : (M_lo : ℝ) < μ - R * σ + 1 := Nat.ceil_lt_add_one hμ_sub_pos
      have h2 : μ + t * σ - 1 < (M_hi : ℝ) := Nat.sub_one_lt_floor _
      have h3 : (M_lo : ℝ) ≤ (M_hi : ℝ) := by nlinarith only [h1, h2, hR_gt_t.1, hR_gt_t.2, hσ_100R, hR_ge2]
      exact_mod_cast h3
    have hMhi_le_N : M_hi ≤ N := by
      have h1 : (M_hi : ℝ) ≤ μ + R * σ := le_trans (Nat.floor_le hμ_add_pos) (by nlinarith only [hR_gt_t.2, hσ_pos])
      have h2 : μ + R * σ ≤ (N : ℝ) := by
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have : μ + (1 - p n) * (N : ℝ) = (N : ℝ) := by dsimp only [μ]; ring
        nlinarith only [this, hR_sm2, h1p, hN_nn]
      exact_mod_cast le_trans h1 h2
    -- Relate `powersetProb (X ≤ t)` and `∑ M ∈ Icc M_lo M_hi, Bin(N, p, M)`:
    set S_bin : ℝ := ∑ M ∈ Finset.Icc M_lo M_hi, ((N.choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ (N - M)
    have hprob_S : |powersetProb (U n) (p n) (fun G => ((G.card : ℝ) - μ) / σ ≤ t) - S_bin| ≤ 1 / R ^ 2 := by
      have h1 : powersetProb (U n) (p n) (fun G => ((G.card : ℝ) - μ) / σ ≤ t)
          = ∑ M ∈ (Finset.range ((U n).card + 1)).filter (fun M : ℕ => ((M : ℝ) - μ) / σ ≤ t),
              ((((U n).card).choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ ((U n).card - M) := by
        exact v3_card_law (U n) (p n) (fun M => ((M : ℝ) - μ) / σ ≤ t)
      have hIcc_sub : Finset.Icc M_lo M_hi ⊆ (Finset.range ((U n).card + 1)).filter (fun M : ℕ => ((M : ℝ) - μ) / σ ≤ t) := by
        intro M hM
        rw [Finset.mem_Icc] at hM
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [div_le_iff₀ hσ_pos]
        have : (M : ℝ) ≤ (M_hi : ℝ) := by exact_mod_cast hM.2
        linarith only [this, Nat.floor_le hμ_add_pos]
      have hS_bin_eq : S_bin = ∑ M ∈ Finset.Icc M_lo M_hi,
          ((((U n).card).choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ ((U n).card - M) := rfl
      have hdiff_ge0 : 0 ≤ powersetProb (U n) (p n) (fun G => ((G.card : ℝ) - μ) / σ ≤ t) - S_bin := by
        rw [h1, hS_bin_eq]; exact sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub fun _ _ _ => by positivity)
      rw [abs_of_nonneg hdiff_ge0]
      -- The difference is a sum over `M < M_lo`, where `|M - μ| ≥ R * σ`, bounded by `v3_card_cheb`!
      have hdiff_eq : powersetProb (U n) (p n) (fun G => ((G.card : ℝ) - μ) / σ ≤ t) - S_bin
          = ∑ M ∈ ((Finset.range ((U n).card + 1)).filter (fun M : ℕ => ((M : ℝ) - μ) / σ ≤ t)) \ Finset.Icc M_lo M_hi,
              ((((U n).card).choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ ((U n).card - M) := by
        rw [h1, hS_bin_eq]; exact (Finset.sum_sdiff_eq_sub hIcc_sub).symm
      rw [hdiff_eq]
      have hcheb := v3_card_cheb (U n) hp_pos.le hp_lt1.le (show 0 < R * σ by positivity)
      have hcheb_rhs : p n * (1 - p n) * ((U n).card : ℝ) / (R * σ) ^ 2 = 1 / R ^ 2 := by
        rw [mul_pow, show σ ^ 2 = p n * (1 - p n) * ((U n).card : ℝ) from hσ_sq]
        field_simp [hp_pos.ne', h1p.ne', (Nat.cast_pos.mpr (show 0 < (U n).card by omega)).ne', (show R ≠ 0 by linarith only [hR_ge2])]
      rw [hcheb_rhs] at hcheb
      refine le_trans ?_ hcheb
      rw [v3_card_law (U n) (p n) (fun M => R * σ ≤ |(M : ℝ) - μ|)]
      have hsub_ch : ((Finset.range ((U n).card + 1)).filter (fun M : ℕ => ((M : ℝ) - μ) / σ ≤ t)) \ Finset.Icc M_lo M_hi
          ⊆ (Finset.range ((U n).card + 1)).filter (fun M : ℕ => R * σ ≤ |(M : ℝ) - μ|) := by
        intro M hM
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hM
        rw [Finset.mem_filter]; refine ⟨hM.1.1, ?_⟩
        have hM_le_hi : M ≤ M_hi := Nat.le_floor (by linarith [(div_le_iff₀ hσ_pos).mp hM.1.2])
        have hM_lt_lo : M < M_lo := by omega
        have hM_lt_real : (M : ℝ) < μ - R * σ := by
          by_contra hge; push Not at hge
          have : M_lo ≤ M := Nat.ceil_le.mpr hge
          omega
        rw [abs_of_neg (by nlinarith only [hM_lt_real, hR_ge2, hσ_pos])]
        linarith only [hM_lt_real]
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub_ch (f := fun M => ((((U n).card).choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ ((U n).card - M))
        fun _ _ _ => by positivity
      exact h2
    -- Compare `S_bin` with the Riemann sum `S_riem := ∑ M ∈ Icc M_lo M_hi, (1/σ) * stdNormalPDF ((M - μ)/σ)`:
    set S_riem : ℝ := ∑ M ∈ Finset.Icc M_lo M_hi, (1 / σ) * stdNormalPDF (((M : ℝ) - μ) / σ)
    have hbin_riem : |S_bin - S_riem| ≤ η / 10 := by
      have herr_pt : ∀ M ∈ Finset.Icc M_lo M_hi,
          |((N.choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ (N - M) - (1 / σ) * stdNormalPDF (((M : ℝ) - μ) / σ)|
            ≤ (40 * R ^ 3 / σ) * ((1 / σ) * stdNormalPDF (((M : ℝ) - μ) / σ)) := by
        intro M hM
        rw [Finset.mem_Icc] at hM
        have hM_dev : |(M : ℝ) - μ| ≤ R * σ := by
          rw [abs_le]; constructor
          · have : (M_lo : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM.1
            linarith only [this, Nat.le_ceil (μ - R * σ)]
          · have : (M : ℝ) ≤ (M_hi : ℝ) := by exact_mod_cast hM.2
            have hfl := Nat.floor_le hμ_add_pos
            nlinarith only [this, hfl, hR_gt_t.2, hσ_pos]
        have hclt := binomial_local_clt_bounds hN100 hp_pos hp_lt1 (by linarith only [hR_ge2])
          (by linarith only [hσ_100R, hR_ge2]) hM_dev hR_sm1 hR_sm2
        dsimp only at hclt
        set P_M := ((N.choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ (N - M)
        set Q_M := (1 / σ) * stdNormalPDF (((M : ℝ) - μ) / σ)
        have hQ_eq : Q_M = Real.exp (-Real.log (σ * Real.sqrt (2 * Real.pi)) - (((M : ℝ) - μ) / σ) ^ 2 / 2) := by
          dsimp only [Q_M, stdNormalPDF]
          rw [Real.exp_sub, Real.exp_neg, Real.exp_log (by positivity),
            show -((((M : ℝ) - μ) / σ) ^ 2) / 2 = -((((M : ℝ) - μ) / σ) ^ 2 / 2) by ring, Real.exp_neg]
          field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne', (Real.exp_pos _).ne']
        have hQ_pos : 0 < Q_M := by rw [hQ_eq]; exact Real.exp_pos _
        set e := Real.log P_M - (-Real.log (σ * Real.sqrt (2 * Real.pi)) - (((M : ℝ) - μ) / σ) ^ 2 / 2)
        have he_abs : |e| ≤ 20 * R ^ 3 / σ := hclt.2
        have hP_eq : P_M = Real.exp e * Q_M := by
          rw [hQ_eq, ← Real.exp_add]; dsimp only [e]; rw [sub_add_cancel, Real.exp_log hclt.1]
        rw [hP_eq, show Real.exp e * Q_M - Q_M = (Real.exp e - 1) * Q_M by ring, abs_mul, abs_of_pos hQ_pos]
        refine mul_le_mul_of_nonneg_right ?_ hQ_pos.le
        have he_half : |e| ≤ 1 / 2 := by
          have h1 : 20 * R ^ 3 / σ ≤ 1 / 2 := by
            rw [div_le_iff₀ hσ_pos]
            have hR3 : 40 * R ^ 3 ≤ σ := by
              have h1' : 40 * R ^ 3 ≤ 4000 * R ^ 4 / η := by
                have hRη : 1 ≤ R / η := (one_le_div hη).mpr hR_ge_η
                have h2' : 40 * R ^ 3 * 1 ≤ 40 * R ^ 3 * (R / η) := mul_le_mul_of_nonneg_left hRη (by positivity)
                have hrw : 40 * R ^ 3 * (R / η) = 40 * R ^ 4 / η := by ring
                have h3' : 40 * R ^ 4 / η ≤ 4000 * R ^ 4 / η := div_le_div_of_nonneg_right (by nlinarith [pow_pos (by linarith only [hR_ge2] : 0 < R) 4]) hη.le
                linarith only [h2', hrw, h3']
              linarith only [h1', hσ_R4]
            linarith only [hR3]
          exact le_trans he_abs h1
        have hexp_abs : |Real.exp e - 1| ≤ 2 * |e| := by
          rw [abs_le]; constructor
          · linarith [Real.add_one_le_exp e, neg_abs_le e, abs_nonneg e]
          · have h1 := Real.add_one_le_exp (-e)
            have h2 : 1 - e ≤ Real.exp (-e) := by linarith
            have h3 : 1 / 2 ≤ 1 - e := by linarith [(abs_le.mp he_half).2]
            have h4 : Real.exp e ≤ 1 / (1 - e) := by
              rw [le_div_iff₀ (by linarith only [h3])]
              have hm := mul_le_mul_of_nonneg_left h2 (Real.exp_pos e).le
              rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
            have h5 : 1 / (1 - e) - 1 ≤ 2 * |e| := by
              rw [show 1 / (1 - e) - 1 = e / (1 - e) by field_simp [show 1 - e ≠ 0 by linarith only [h3]]; ring]
              rw [div_le_iff₀ (by linarith only [h3])]
              nlinarith [le_abs_self e, abs_nonneg e, h3]
            linarith only [h4, h5]
        linarith only [hexp_abs, he_abs, show 2 * (20 * R ^ 3 / σ) = 40 * R ^ 3 / σ by ring]
      have htri : |S_bin - S_riem| ≤ ∑ M ∈ Finset.Icc M_lo M_hi,
          |((N.choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ (N - M) - (1 / σ) * stdNormalPDF (((M : ℝ) - μ) / σ)| := by
        dsimp only [S_bin, S_riem]; rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
      have hsum1 : ∑ M ∈ Finset.Icc M_lo M_hi,
            |((N.choose M : ℕ) : ℝ) * p n ^ M * (1 - p n) ^ (N - M) - (1 / σ) * stdNormalPDF (((M : ℝ) - μ) / σ)|
          ≤ (40 * R ^ 3 / σ) * S_riem := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum herr_pt
      have hSriem_le : S_riem ≤ 3 * R := by
        have h1 : S_riem ≤ ∑ _M ∈ Finset.Icc M_lo M_hi, (1 / σ) * 1 :=
          Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (stdNormalPDF_le_one _) (by positivity)
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at h1
        have hcard : ((M_hi + 1 - M_lo : ℕ) : ℝ) ≤ 3 * R * σ := by
          have h1' : (M_hi : ℝ) ≤ μ + R * σ := le_trans (Nat.floor_le hμ_add_pos) (by nlinarith only [hR_gt_t.2, hσ_pos])
          have h2' : μ - R * σ ≤ (M_lo : ℝ) := Nat.le_ceil _
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          nlinarith only [h1', h2', hσ_100R, hR_ge2]
        have hm := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 1 / σ by positivity)
        have hrw : 3 * R * σ * (1 / σ) = 3 * R := by field_simp [hσ_pos.ne']
        linarith only [h1, hm, hrw]
      have hprod : (40 * R ^ 3 / σ) * (3 * R) ≤ η / 10 := by
        rw [show (40 * R ^ 3 / σ) * (3 * R) = 120 * R ^ 4 / σ by ring, div_le_div_iff₀ hσ_pos (by norm_num)]
        have := (div_le_iff₀ hη).mp hσ_R4
        nlinarith only [this, hη, pow_pos (by linarith only [hR_ge2] : 0 < R) 4]
      exact le_trans htri (le_trans hsum1 (le_trans (mul_le_mul_of_nonneg_left hSriem_le (by positivity)) hprod))
    -- Compare `S_riem` with `∫ x in (-R)..t, stdNormalPDF x`:
    have hriem_int : |S_riem - ∫ x in (-R)..t, stdNormalPDF x| ≤ η / 10 := by
      -- For each `M ∈ Icc M_lo M_hi`, let `x_M := (M - μ) / σ`; then `x_{M+1} = x_M + 1/σ`.
      -- By `stdNormalPDF_lipschitz`, `|(1/σ) φ(x_M) - ∫_{x_M}^{x_{M+1}} φ(x) dx| ≤ 1 / σ²`!
      set x : ℕ → ℝ := fun M => ((M : ℝ) - μ) / σ
      have hcell : ∀ M : ℕ, |(1 / σ) * stdNormalPDF (x M) - ∫ u in (x M)..(x (M + 1)), stdNormalPDF u| ≤ 1 / σ ^ 2 := by
        intro M
        have hx_step : x (M + 1) = x M + 1 / σ := by dsimp only [x]; push_cast; field_simp [hσ_pos.ne']; ring
        have hconst : (1 / σ) * stdNormalPDF (x M) = ∫ _u in (x M)..(x (M + 1)), stdNormalPDF (x M) := by
          rw [intervalIntegral.integral_const, hx_step, add_sub_cancel_left, smul_eq_mul]
        have hcont : Continuous stdNormalPDF := by unfold stdNormalPDF; fun_prop
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := x M) (b := x (M + 1)) (C := 1 / σ)
          (f := fun u => stdNormalPDF (x M) - stdNormalPDF u) (fun u hu => by
            rw [Real.norm_eq_abs]
            have h1 := stdNormalPDF_lipschitz (x M) u
            rw [Set.uIoc_of_le (by rw [hx_step]; linarith [one_div_pos.mpr hσ_pos])] at hu
            have h2 : |x M - u| ≤ 1 / σ := by rw [abs_le, hx_step] at *; constructor <;> linarith [hu.1, hu.2]
            exact le_trans h1 h2)
        have hdist : |x (M + 1) - x M| = 1 / σ := by
          rw [hx_step, add_sub_cancel_left, abs_of_pos (one_div_pos.mpr hσ_pos)]
        rw [Real.norm_eq_abs, hdist] at hnorm
        have hsq' : (1 / σ) * (1 / σ) = 1 / σ ^ 2 := by ring
        linarith only [hnorm, hsq']
      -- Telescope `∑_{M=M_lo}^{M_hi} ∫_{x_M}^{x_{M+1}} φ = ∫_{x_{M_lo}}^{x_{M_hi + 1}} φ`:
      have hcont : Continuous stdNormalPDF := by unfold stdNormalPDF; fun_prop
      have htel : ∑ M ∈ Finset.Icc M_lo M_hi, ∫ u in (x M)..(x (M + 1)), stdNormalPDF u
          = ∫ u in (x M_lo)..(x (M_hi + 1)), stdNormalPDF u := by
        have haux : ∀ k : ℕ, M_lo ≤ k →
            ∑ M ∈ Finset.Icc M_lo k, ∫ u in (x M)..(x (M + 1)), stdNormalPDF u
              = ∫ u in (x M_lo)..(x (k + 1)), stdNormalPDF u := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => simp
          | succ k hk' ih =>
            rw [show Finset.Icc M_lo (k + 1) = insert (k + 1) (Finset.Icc M_lo k) by
                ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, add_comm]
            exact intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
        exact haux M_hi hMlo_le_hi
      have hsum_err : |S_riem - ∫ u in (x M_lo)..(x (M_hi + 1)), stdNormalPDF u| ≤ 3 * R / σ := by
        rw [← htel]; dsimp only [S_riem]
        rw [← Finset.sum_sub_distrib]
        have h1 := Finset.abs_sum_le_sum_abs (f := fun M => (1 / σ) * stdNormalPDF (x M) - ∫ u in (x M)..(x (M + 1)), stdNormalPDF u) (Finset.Icc M_lo M_hi)
        have h2 := Finset.sum_le_sum (s := Finset.Icc M_lo M_hi) fun M _ => hcell M
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at h2
        have hcard : ((M_hi + 1 - M_lo : ℕ) : ℝ) ≤ 3 * R * σ := by
          have h1' : (M_hi : ℝ) ≤ μ + R * σ := le_trans (Nat.floor_le hμ_add_pos) (by nlinarith only [hR_gt_t.2, hσ_pos])
          have h2' : μ - R * σ ≤ (M_lo : ℝ) := Nat.le_ceil _
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          nlinarith only [h1', h2', hσ_100R, hR_ge2]
        have hm := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 1 / σ ^ 2 by positivity)
        have hrw : 3 * R * σ * (1 / σ ^ 2) = 3 * R / σ := by field_simp [hσ_pos.ne']
        linarith only [h1, h2, hm, hrw]
      -- Boundary adjustment: `|x M_lo - (-R)| ≤ 1 / σ` and `|x (M_hi + 1) - t| ≤ 1 / σ`:
      have hbd_lo : |x M_lo - (-R)| ≤ 1 / σ := by
        dsimp only [x]
        have h1 : μ - R * σ ≤ (M_lo : ℝ) := Nat.le_ceil _
        have h2 : (M_lo : ℝ) < μ - R * σ + 1 := Nat.ceil_lt_add_one hμ_sub_pos
        rw [abs_le]; constructor
        · rw [le_sub_iff_add_le, show -(1 / σ) + -R = -(R * σ + 1) / σ by field_simp [hσ_pos.ne']; ring,
            div_le_div_iff_of_pos_right hσ_pos]; linarith only [h1]
        · rw [sub_le_iff_le_add, show 1 / σ + -R = (1 - R * σ) / σ by field_simp [hσ_pos.ne']; ring,
            div_le_div_iff_of_pos_right hσ_pos]; linarith only [h2]
      have hbd_hi : |x (M_hi + 1) - t| ≤ 1 / σ := by
        dsimp only [x]; push_cast
        have h1 : μ + t * σ < (M_hi : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (M_hi : ℝ) ≤ μ + t * σ := Nat.floor_le hμ_add_pos
        rw [abs_le]; constructor
        · rw [le_sub_iff_add_le, show -(1 / σ) + t = (t * σ - 1) / σ by field_simp [hσ_pos.ne']; ring,
            div_le_div_iff_of_pos_right hσ_pos]; linarith only [h1]
        · rw [sub_le_iff_le_add, show 1 / σ + t = (t * σ + 1) / σ by field_simp [hσ_pos.ne']; ring,
            div_le_div_iff_of_pos_right hσ_pos]; linarith only [h2]
      have hint_bd : |(∫ u in (x M_lo)..(x (M_hi + 1)), stdNormalPDF u) - ∫ u in (-R)..t, stdNormalPDF u| ≤ 2 / σ := by
        have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (a := -R) (b := x M_lo) (c := x (M_hi + 1)) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (a := -R) (b := t) (c := x (M_hi + 1)) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
        have hdiff : (∫ u in (x M_lo)..(x (M_hi + 1)), stdNormalPDF u) - ∫ u in (-R)..t, stdNormalPDF u
            = (∫ u in t..(x (M_hi + 1)), stdNormalPDF u) - ∫ u in (-R)..(x M_lo), stdNormalPDF u := by linarith only [hsplit1, hsplit2]
        rw [hdiff]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := x (M_hi + 1)) (C := 1)
          (f := stdNormalPDF) (fun u _ => by rw [Real.norm_eq_abs, abs_of_nonneg (stdNormalPDF_nonneg u)]; exact stdNormalPDF_le_one u)
        have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := x M_lo) (C := 1)
          (f := stdNormalPDF) (fun u _ => by rw [Real.norm_eq_abs, abs_of_nonneg (stdNormalPDF_nonneg u)]; exact stdNormalPDF_le_one u)
        rw [Real.norm_eq_abs, one_mul] at h1 h2
        have htri := abs_sub (∫ u in t..(x (M_hi + 1)), stdNormalPDF u) (∫ u in (-R)..(x M_lo), stdNormalPDF u)
        linarith only [htri, h1, h2, hbd_lo, hbd_hi, show 1 / σ + 1 / σ = 2 / σ by ring]
      have h5R : 3 * R / σ + 2 / σ ≤ η / 10 := by
        have h1 : 3 * R / σ + 2 / σ ≤ 5 * R / σ := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only [hR_ge2]) hσ_pos.le
        have h2 : 5 * R / σ ≤ η / 10 := by
          rw [div_le_div_iff₀ hσ_pos (by norm_num)]
          have := (div_le_iff₀ hη).mp hσ_Rη
          nlinarith only [this, hR_ge2, hη]
        exact le_trans h1 h2
      calc |S_riem - ∫ u in (-R)..t, stdNormalPDF u|
          = |(S_riem - ∫ u in (x M_lo)..(x (M_hi + 1)), stdNormalPDF u)
              + ((∫ u in (x M_lo)..(x (M_hi + 1)), stdNormalPDF u) - ∫ u in (-R)..t, stdNormalPDF u)| := by ring_nf
        _ ≤ |S_riem - ∫ u in (x M_lo)..(x (M_hi + 1)), stdNormalPDF u|
              + |(∫ u in (x M_lo)..(x (M_hi + 1)), stdNormalPDF u) - ∫ u in (-R)..t, stdNormalPDF u| := abs_add_le _ _
        _ ≤ 3 * R / σ + 2 / σ := add_le_add hsum_err hint_bd
        _ ≤ η / 10 := h5R
    have hcdf_int := stdNormalCDF_sub_intervalIntegral_le (R := R) (t := t) (by linarith only [hR_ge2]) (by linarith only [hR_gt_t.1])
    rw [Real.dist_eq]
    have h1 := abs_sub ((powersetProb (U n) (p n) (fun G => ((G.card : ℝ) - μ) / σ ≤ t) - S_bin)
          + (S_bin - S_riem) + (S_riem - ∫ x in (-R)..t, stdNormalPDF x))
          (stdNormalCDF t - ∫ x in (-R)..t, stdNormalPDF x)
    have h2 := abs_add_le ((powersetProb (U n) (p n) (fun G => ((G.card : ℝ) - μ) / σ ≤ t) - S_bin)
          + (S_bin - S_riem)) (S_riem - ∫ x in (-R)..t, stdNormalPDF x)
    have h3 := abs_add_le (powersetProb (U n) (p n) (fun G => ((G.card : ℝ) - μ) / σ ≤ t) - S_bin)
          (S_bin - S_riem)
    have h4 : |powersetProb (U n) (p n) (fun G => ((G.card : ℝ) - μ) / σ ≤ t) - stdNormalCDF t|
        ≤ 1 / R ^ 2 + η / 10 + η / 10 + 1 / R := by
      have hid : powersetProb (U n) (p n) (fun G => ((G.card : ℝ) - μ) / σ ≤ t) - stdNormalCDF t
          = (powersetProb (U n) (p n) (fun G => ((G.card : ℝ) - μ) / σ ≤ t) - S_bin)
            + (S_bin - S_riem)
            + (S_riem - ∫ x in (-R)..t, stdNormalPDF x)
            - (stdNormalCDF t - ∫ x in (-R)..t, stdNormalPDF x) := by ring
      rw [hid]
      linarith only [h1, h2, h3, hprob_S, hbin_riem, hriem_int, hcdf_int]
    linarith only [h4, hR2_tail, hR_tail, hη]
  exact hfin

/-- CLT for the observed number of independent top sets, with the sign
used in the chromatic predictor and the binomial μ in both models. -/
theorem v3_supply_clt {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4)
    (hm : Tendsto (fun n => v3Mu n (p n) (v3ACut n (p n))) l atTop)
    (fixed : Bool) (x : ℝ) :
    Tendsto (fun n => v3GraphLaw fixed n (p n)
      (fun G => v3SupplyNoise (p n) G ≤ x)) l (𝓝 (stdNormalCDF x)) := by
  let U := fun n => (univ : Finset (Fin n)).powersetCard (v3ACut n (p n))
  let μ := fun n => v3Mu n (p n) (v3ACut n (p n))
  let t := fun n => v3Trial n (p n)
  have ht : Tendsto t l (𝓝 0) := (v3_trial_zero hr).mono_left hl
  have hp : ∀ᶠ n in l, 0 < t n ∧ t n < 1 :=
    ((v3_trials_ev hr).filter_mono hl).mono fun _ h => ⟨h.2.1, h.2.2.2.trans_lt (by norm_num)⟩
  have he (n : ℕ) : t n * (U n).card = μ n := by
    unfold U μ t v3Trial v3Mu
    rw [card_powersetCard, card_univ, Fintype.card_fin, mul_comm]
  have hN : ∀ᶠ n in l, 100 ≤ (U n).card := by
    filter_upwards [hp, hm.eventually_ge_atTop 100] with n h hn
    change 100 ≤ μ n at hn
    rw [← he] at hn
    exact_mod_cast hn.trans (mul_le_of_le_one_left (by positivity) h.2.le)
  have h1 := ht.const_sub 1
  rw [sub_zero] at h1
  have hv : Tendsto (fun n => t n * (1-t n) * (U n).card) l atTop :=
    (h1.pos_mul_atTop one_pos hm).congr fun n => by
      change (1-t n)*μ n = _
      rw [← he]
      ring
  have hc := v3_subfamily_clt U hN t (hp.mono fun _ h => h.1) (hp.mono fun _ h => h.2) hv
  have href := v3_reflect U t μ ht hp hm (fun y => (hc y).congr fun n => by
    rw [show t n * (1-t n) * (U n).card = μ n * (1-t n) by rw [← he]; ring, he]) x
  have h := (v3_family_comparison hr hl hμ fixed (fun n F =>
    (μ n - (F.card : ℝ)) / Real.sqrt (μ n) ≤ x)).add href
  rw [zero_add] at h
  exact h.congr fun _ => sub_add_cancel _ _



/-! ### Uniform relative scale of the matching remainder -/

private theorem v3_relative_scale {L N μ I B C ε : ℝ} (hl : 1 ≤ L) (hn : 0 < N)
    (hn' : L^8 ≤ N) (hm : 1/L ≤ μ) (hm' : μ ≤ Real.sqrt N / L^4)
    (hi : 0 ≤ I) (hi' : |(μ-I)/Real.sqrt μ| ≤ B)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (he : 0 < ε) (he' : ε ≤ 1)
    (hε : 8*C*(1+B)^2 ≤ ε*L^3) :
    C*L^4/N * (I+I^2) ≤ 1 ∧
    ∀ x : ℝ, 0 < x → let t := x/(1+x)
      2*(C*L^4/N)*(2*I*t + (I*t)^2) ≤ ε*Real.sqrt μ*Real.log (1+x) := by
  have hl0 := zero_lt_one.trans_le hl
  have hm0 := (by positivity : 0 < 1/L).trans_le hm
  let R := Real.sqrt N / L^4
  have hr : 1 ≤ R := (one_le_div (by positivity)).mpr
    (Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact hn'))
  have hr' : Real.sqrt μ ≤ R := Real.sqrt_le_iff.mpr ⟨by linarith, hm'.trans (by nlinarith)⟩
  have hm1 : 1/L ≤ Real.sqrt μ := Real.le_sqrt_of_sq_le
    ((by rw [div_pow, one_pow]; exact one_div_le_one_div_of_le hl0 (by nlinarith) :
      (1/L)^2 ≤ 1/L).trans hm)
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hm0), div_le_iff₀ (Real.sqrt_pos.mpr hm0),
    abs_le] at hi'
  have hi1 : I ≤ (1+B)*R := by linarith only [hi'.1, hm', mul_le_mul_of_nonneg_left hr' hb]
  have hi2 : I+I^2 ≤ 2*((1+B)*R)^2 := by
    have h1 : 1 ≤ (1+B)*R := one_le_mul_of_one_le_of_one_le (by linarith) hr
    nlinarith only [hi1, pow_le_pow_left₀ hi hi1 2, h1]
  have hsmall : 4 * (C*L^4/N) * (I+I^2) ≤ ε/L := by
    refine (mul_le_mul_of_nonneg_left hi2 (by positivity : 0 ≤ 4*(C*L^4/N))).trans ?_
    unfold R
    rw [mul_pow (1+B), div_pow, Real.sq_sqrt hn.le]
    field_simp
    linarith only [hε]
  constructor
  · have : ε/L ≤ 1 := (div_le_self he.le hl).trans he'
    linarith only [this, hsmall]
  · intro x hx t
    have ht : 0 ≤ t := by unfold t; positivity
    have ht1 : t ≤ 1 := (div_le_one (by positivity : 0 < 1+x)).mpr (by linarith)
    have hlog : t ≤ Real.log (1+x) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+x)⁻¹)
      rw [Real.log_inv] at h
      unfold t
      linarith only [h, show x/(1+x) + (1+x)⁻¹ = 1 by field_simp; ring]
    have hsq : 2*I*t + (I*t)^2 ≤ 2*(I+I^2)*t := by
      nlinarith only [mul_le_mul_of_nonneg_left (show t^2 ≤ t by nlinarith) (sq_nonneg I),
        mul_nonneg (sq_nonneg I) ht]
    refine (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2*(C*L^4/N))).trans ?_
    rw [show 2*(C*L^4/N)*(2*(I+I^2)*t) = 4*(C*L^4/N)*(I+I^2)*t by ring]
    exact mul_le_mul (hsmall.trans (by rw [← mul_one_div]; gcongr)) hlog ht (by positivity)

/-- Equation (79) at relative fluctuation scale. Uniform in every k for
which the indicated discrete removal bound holds, even if Dσ tends to zero.
The logarithm is taken at the exact tilted odds throughout. -/
theorem v3_relative_remainder_whp {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {l : Filter ℕ} (hl : l ≤ atTop)
    (hμ : ∀ᶠ n in l, v3Mu n (p n) (v3ACut n (p n)) ≤ Real.sqrt n / v3L n ^ 4)
    (fixed : Bool) {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    Tendsto (fun n =>
      let a := v3ACut n (p n)
      let μ := v3Mu n (p n) a
      v3GraphLaw fixed n (p n) (fun G =>
        ∃ k : ℕ, let x := v3TildeRhoInt n (p n) k
          0 < x ∧ (∀ r < indepSetCount G a,
            |v3Residual n (p n) k (r+1) - v3Residual n (p n) k r - Real.log x| ≤
              2*(C*v3L n ^ 4/n)*(r+1 : ℝ)) ∧
          ε*Real.sqrt μ*Real.log (1+x) <
            |v3MatchingPot G (p n) k - v3TiltedPot n (p n) k -
              ((indepSetCount G a : ℝ) - μ) * Real.log (1+x)|)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  obtain ⟨B, hb, ht⟩ := v3_supply_tight hr hl hμ fixed (δ/2) (by positivity)
  have h8 : Tendsto (fun n : ℕ => v3L n ^ 8 / n) l (𝓝 0) := by
    simpa [v3L] using (tendsto_log_pow_div_rpow_zero 8 (by norm_num : (0 : ℝ) < 1)).mono_left hl
  have hL : Tendsto v3L l atTop := tendsto_log_nat_atTop.mono_left hl
  have he' : 0 < min ε 1 := by positivity
  have h3 := ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hL).const_mul_atTop he'
  filter_upwards [ht, hμ, hL.eventually_gt_atTop 1, h3.eventually_ge_atTop (8*C*(1+B)^2),
    h8.eventually (Iio_mem_nhds zero_lt_one), (v3ACut_bounds hr).filter_mono hl,
    (v3_regime_prob hr).filter_mono hl, (eventually_ge_atTop 1).filter_mono hl,
    (v3_disjoint_whp hr hl hμ fixed).eventually (Iio_mem_nhds (half_pos hd))]
    with n ht' hm hl' h3' hn ha hp hn' hbad
  have hn0 : 0 < (n : ℝ) := by positivity
  have hL0 := zero_lt_one.trans hl'
  let a := v3ACut n (p n)
  let μ := v3Mu n (p n) a
  have hm' : 1/v3L n ≤ μ := (one_div_le_one_div_of_le (Real.log_pos hl')
    (by linarith [Real.log_le_sub_one_of_pos hL0])).trans ha.1
  rw [Real.dist_eq, sub_zero]
  have hupper : ∀ E : SimpleGraph (Fin n) → Prop, (∀ G, E G →
      ¬ V3Disjoint G a ∨ B < |v3SupplyNoise (p n) G|) →
      |v3GraphLaw fixed n (p n) E| < δ := by
    intro E h
    have hh : 0 ≤ v3GraphLaw fixed n (p n) E ∧
        v3GraphLaw fixed n (p n) E ≤ v3GraphLaw fixed n (p n) (fun G => ¬ V3Disjoint G a) +
          v3GraphLaw fixed n (p n) (fun G => B < |v3SupplyNoise (p n) G|) := by
      cases fixed
      · exact ⟨gnpProb_nonneg hp.1 hp.2 _, (gnpProb_mono hp.1 hp.2 h).trans
          (gnpProb_union_le hp.1 hp.2 _ _)⟩
      · exact ⟨gnmProb_nonneg _ _ _, (gnmProb_mono _ _ h).trans (gnmProb_union_le _ _ _ _)⟩
    rw [abs_of_nonneg hh.1]
    exact hh.2.trans_lt ((add_lt_add_of_lt_of_le hbad ht').trans_eq (add_halves δ))
  apply hupper
  rintro G ⟨k, hx, hs, hgt⟩
  by_contra! h
  have hrel := v3_relative_scale hl'.le hn0 ((div_lt_one hn0).mp hn).le hm' hm
    (Nat.cast_nonneg (α := ℝ) (indepSetCount G a)) h.2 hb.le hc he' (min_le_right _ _) h3'
  have hw := v3_disjoint_linearization k h.1 hx (by positivity) hrel.1 hs
  exact not_le_of_gt hgt ((hw.trans (hrel.2 _ hx)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
      (Real.log_nonneg (by linarith))))



private theorem v3_log_relative {x y ε : ℝ} (hx : 0 < x) (he : 0 < ε) (he' : ε ≤ 1/4)
    (h : |y/x - 1| ≤ ε) :
    0 < y ∧ |Real.log (1+y) - Real.log (1+x)| ≤ 2*ε*Real.log (1+x) := by
  have h' := abs_le.mp h
  have h1 : (1-ε)*x ≤ y := (le_div_iff₀ hx).mp (by linarith [h'.1])
  have h2 : y ≤ (1+ε)*x := (div_le_iff₀ hx).mp (by linarith [h'.2])
  have hy : 0 < y := lt_of_lt_of_le (mul_pos (by linarith) hx) h1
  have hhalf : (1+x)/2 ≤ 1+y := by nlinarith
  have hx' : 0 < 1+x := by positivity
  have hy' : 0 < 1+y := by positivity
  have hlog : x/(1+x) ≤ Real.log (1+x) := by
    have h₀ := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+x)⁻¹)
    rw [Real.log_inv] at h₀
    linarith only [h₀, show x/(1+x) + (1+x)⁻¹ = 1 by field_simp; ring]
  refine ⟨hy, le_trans ?_ (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*ε))⟩
  rw [abs_le]
  constructor
  · rw [neg_le, neg_sub, ← Real.log_div hx'.ne' hy'.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [← mul_div_assoc, sub_le_iff_le_add, div_le_iff₀ hy', add_mul, one_mul,
      div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hx']
    nlinarith only [mul_le_mul_of_nonneg_right h1 hx'.le,
      mul_le_mul_of_nonneg_left hhalf (show 0 ≤ ε*x by positivity)]
  · rw [← Real.log_div hy'.ne' hx'.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [← mul_div_assoc, sub_le_iff_le_add, div_le_iff₀ hx', add_mul, div_mul_cancel₀ _ hx'.ne']
    nlinarith

/-- In the centred fluctuation term only, the exact log weight can
be replaced by its proxy with vanishing relative error. -/
theorem v3_log_tilt_uniform {p : ℕ → ℝ} {c : ℝ} (hr : V3Regime p c)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k : ℕ, v3BandLo n (p n) ≤ k → k ≤ v3BandHi n (p n) →
      |(n : ℝ)/k - v3S0 n (p n)| ≤ 4 * Real.log (v3L n) / v3L n →
      0 < v3TildeRhoInt n (p n) k ∧
      |Real.log (1+v3TildeRhoInt n (p n) k) - Real.log (1+v3RhoProxy n (p n))| ≤
        ε * Real.log (1+v3RhoProxy n (p n)) := by
  let δ := min (ε/2) (1/4)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/4 := min_le_right _ _
  have hL : Tendsto v3L atTop atTop := tendsto_log_nat_atTop
  filter_upwards [v3Regime_saddle_band_asymp hr δ hd hd', v3ACut_bounds hr,
    (v3Regime_basic_asymp hr).2.1.eventually_ge_atTop 4, hL.eventually_gt_atTop 1,
    v3_cut_geometry hr, eventually_ge_atTop 2] with n hs ha hh hl hg hn
  intro k hk hk' hnear
  have hh0 : 0 < v3H (p n) := by linarith
  have hs0 := (v3S0_spec hn hg.2.2.1 (hg.2.2.2.1.trans_lt (by norm_num))).1
  have hm := (one_div_pos.mpr (Real.log_pos hl)).trans_le ha.1
  have hT : 0 < v3TProxy n (p n) (v3ACut n (p n)) := by unfold v3TProxy; positivity
  have hx : 0 < v3RhoProxy n (p n) := div_pos hT hm
  have hgap : |(v3ACut n (p n) : ℝ) - v3S0 n (p n)| ≤ 4*v3H (p n) := by
    have hdiv := div_le_self (show 0 ≤ 2*v3H (p n) by positivity) hl.le
    rw [abs_le]
    constructor <;> linarith only [ha.2.2.1, ha.2.2.2.1, hh, hdiv]
  have hh' := hs.2.2.2.2.2 _ (Or.inr rfl) k hk hk' hnear _ hgap
  have hr' : |v3TildeRhoInt n (p n) k / v3RhoProxy n (p n) - 1| ≤ δ := by
    rw [v3TildeRhoInt, v3RhoProxy, div_div_div_cancel_right₀ hm.ne']
    exact hh'
  obtain ⟨hy, hle⟩ := v3_log_relative hx hd hd' hr'
  exact ⟨hy, hle.trans (mul_le_mul_of_nonneg_right (by linarith [show δ ≤ ε/2 from min_le_left _ _])
    (Real.log_nonneg (by linarith)))⟩


end ChiGnpE2E
