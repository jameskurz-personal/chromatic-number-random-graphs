module

public import ChiGnpE2E.V3Narrow
import Mathlib.Tactic

/-!
# Conditional probability that no unlisted top set is independent

For `μ ≤ √n` the event that every `a`-set outside a family `F` spans an edge
has probability `(1 + o(1)) exp (-μ)` after deleting up to `n (ln n)³` pairs.
The upper bound is Janson's inequality and holds without further
assumptions. The lower bound is Harris' inequality; it needs only that the
sum of the individual probabilities is `μ + o(1)`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset Filter Topology
open scoped BigOperators Classical

/-- Every set outside `F` is hit by the edge set. -/
def v3Hit (n a : ℕ) (F : Finset (Finset (Fin n))) (T : Finset (Sym2 (Fin n))) : Prop :=
  ∀ C ∈ extraIndepEdgeFamily n a F, ¬ Disjoint T C

theorem v3Hit_mono {n a : ℕ} {F : Finset (Finset (Fin n))} {T W : Finset (Sym2 (Fin n))}
    (h : T ⊆ W) (hT : v3Hit n a F T) : v3Hit n a F W :=
  fun C hC hd => hT C hC (hd.mono_left h)

theorem v3_choose_two_bounds {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 / 4 ≤ n.choose 2 ∧ (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [choose_two_cast]
  constructor <;> nlinarith

/-- Shape of the remaining pair set. -/
theorem v3_rest_card {n : ℕ} {B : Finset (Sym2 (Fin n))} (hB : B ⊆ edgePairs n) :
    ((edgePairs n \ B).card : ℝ) = n.choose 2 - B.card := by
  rw [card_sdiff_of_subset hB, card_edgePairs, Nat.cast_sub (by simpa [card_edgePairs] using card_le_card hB)]

/-- Comparing powers of `1 - p` for nearby densities. -/
theorem v3_pow_compare {p p' δ : ℝ} (hp : p ≤ 1 / 2) (hp' : p' ≤ 1) (hd0 : 0 ≤ δ) (hd : δ ≤ 1 / 4)
    (h : |p' - p| ≤ δ) (m : ℕ) :
    (1 - p) ^ m * (1 - 2 * m * δ) ≤ (1 - p') ^ m ∧
      (1 - p') ^ m ≤ (1 - p) ^ m * Real.exp (2 * m * δ) := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hq : 1 / 2 ≤ 1 - p := by linarith
  constructor
  · have h3 : (1 - p) * (1 + -(2 * δ)) ≤ 1 - p' := by nlinarith
    refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h3 m)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring))
      (one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(2 * δ)) m)) (pow_nonneg (by linarith) _)
  · have h3 : 1 - p' ≤ (1 - p) * Real.exp (2 * δ) := by
      have := Real.add_one_le_exp (2 * δ)
      nlinarith
    refine (pow_le_pow_left₀ (by linarith) h3 m).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
    ring_nf

theorem v3_extra_sum {n a : ℕ} (ha : 2 ≤ a) {F : Finset (Finset (Fin n))}
    (hF : F ⊆ univ.powersetCard a) (x : ℝ) :
    ∑ B ∈ extraIndepEdgeFamily n a F, x ^ B.card = ((n.choose a : ℝ) - F.card) * x ^ (a.choose 2) := by
  unfold extraIndepEdgeFamily
  rw [sum_image ((indepEdges_injOn_powersetCard ha).mono
    (show (↑((univ.powersetCard a : Finset (Finset (Fin n))) \ F) : Set (Finset (Fin n))) ⊆
      ↑(univ.powersetCard a : Finset (Finset (Fin n))) from fun _ h => (Finset.mem_sdiff.mp h).1))]
  rw [sum_congr rfl (show ∀ S ∈ (univ.powersetCard a : Finset (Finset (Fin n))) \ F,
    x ^ (indepEdges S).card = x ^ (a.choose 2) from fun S h => by
      rw [card_indepEdges, (mem_powersetCard.mp (mem_sdiff.mp h).1).2])]
  have hc := card_le_card hF
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hF, Nat.cast_sub hc, card_powersetCard, card_univ,
    Fintype.card_fin]

namespace V3Loc

variable {Λ : ℝ} {n : ℕ} {p : ℝ}

theorem choose2_le (h : V3Loc Λ n p) :
    ((v3ACut n p).choose 2 : ℝ) ≤ 25 * v3L n ^ 4 := by
  have h1 : ((v3ACut n p).choose 2 : ℝ) ≤ (v3ACut n p : ℝ) ^ 2 := by
    rw [choose_two_cast]; nlinarith [h.a0]
  refine h1.trans ((pow_le_pow_left₀ h.a0.le h.a3 2).trans_eq (by ring))

/-- The probability of one top set. -/
theorem trial_le (h : V3Loc Λ n p) :
    (1 - p) ^ ((v3ACut n p).choose 2) ≤ Real.exp (-(3 * v3L n)) := by
  have hp1 : 0 < 1 - p := by linarith [h.ph]
  rw [← Real.exp_log hp1, ← Real.exp_natCast_mul, Real.exp_le_exp, choose_two_cast]
  have h1 : Real.log (1 - p) = -v3q p := by unfold v3q; ring
  have ha : (100 : ℝ) ≤ v3ACut n p := by exact_mod_cast h.a100
  rw [h1]
  nlinarith [h.qa1, h.L0, mul_le_mul_of_nonneg_right h.qa1 (show 0 ≤ (v3ACut n p : ℝ) - 1 by linarith)]

theorem trial_pos (h : V3Loc Λ n p) : 0 < (1 - p) ^ ((v3ACut n p).choose 2) :=
  pow_pos (by linarith [h.ph]) _

theorem mu_eq : v3Mu n p (v3ACut n p) = (n.choose (v3ACut n p) : ℝ) * (1 - p) ^ ((v3ACut n p).choose 2) :=
  rfl

/-- The sum of overlapping pair terms is negligible. -/
theorem pair_sum_le (h : V3Loc Λ n p) (hμ : v3Mu n p (v3ACut n p) ≤ Real.sqrt n) :
    ∑ r ∈ Icc 2 (v3ACut n p - 1), v3PairTerm n (v3ACut n p) p r ≤
      10 * v3L n ^ 2 * Real.exp (-(v3L n) / 10) := by
  have hL := h.L4
  have ha := h.a100
  have h2a : 2 * v3ACut n p ≤ n := by
    have h1 := h.asq
    rw [div_le_iff₀ h.n0] at h1
    have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h3 : (100 : ℝ) ≤ v3ACut n p := by exact_mod_cast ha
    exact_mod_cast (show 2 * (v3ACut n p : ℝ) ≤ n by nlinarith [h.n0])
  refine (sum_le_card_nsmul _ _ _ fun r hr => v3_pair_nontrivial (by have := h.n2; omega) (by omega) h2a h.p0 h.ph
    (mem_Icc.mp hr).1 (by have := (mem_Icc.mp hr).2; omega) (by linarith) h.asq h.aL h.qa1 h.qa2 hμ).trans ?_
  rw [nsmul_eq_mul, Nat.card_Icc]
  have h4 : ((v3ACut n p - 1 + 1 - 2 : ℕ) : ℝ) ≤ v3ACut n p := by exact_mod_cast (by omega)
  have h5 := h4.trans h.a3
  nlinarith [Real.exp_pos (-(v3L n) / 10), mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-(v3L n) / 10)).le]

end V3Loc

/-- Arithmetic behind `v3_window_geometry`, first part. -/
private theorem v3_geom_aux1 {L E n N b p : ℝ} (hL4 : 10000 ≤ L) (hpoly : 1000 * L ^ 3 ≤ E)
    (e2 : n = E ^ 3) (hN1 : n ^ 2 / 4 ≤ N) (hN2 : N ≤ n ^ 2 / 2) (h1 : 1 ≤ p * L) (h4 : p * L ≤ 4)
    (hp0 : 0 < p) (hb : b ≤ n * L ^ 3) :
    0 < n ∧ 0 < E ∧ 10 ^ 7 ≤ E ∧ n * L ≤ n * E / 1000 ∧ b ≤ n * E / 1000 ∧ n * E ≤ n ^ 2 / 10 ^ 14 ∧
      100 * (n * E) ≤ p * N ∧ p * N ≤ n ^ 2 / 200 ∧ p ≤ 1 / 100 := by
  have hL : 0 < L := by linarith
  have hL3 : L ≤ L ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hEbig : 10 ^ 7 ≤ E := by linarith
  have hE : 0 < E := by linarith
  have hn : 0 < n := by rw [e2]; positivity
  have hE2 : 10 ^ 14 ≤ E ^ 2 := by nlinarith only [hEbig]
  have hnE : 10 ^ 14 * E ≤ n := by rw [e2]; nlinarith only [mul_le_mul_of_nonneg_right hE2 hE.le]
  have hBE : b ≤ n * E / 1000 := by nlinarith only [hb, mul_le_mul_of_nonneg_left hpoly hn.le]
  have hnL : n * L ≤ n * E / 1000 := by
    nlinarith only [mul_le_mul_of_nonneg_left hpoly hn.le, mul_le_mul_of_nonneg_left hL3 hn.le]
  have hnn : n * E ≤ n ^ 2 / 10 ^ 14 := by nlinarith only [mul_le_mul_of_nonneg_left hnE hn.le]
  have hp100 : p ≤ 1 / 100 := by nlinarith only [h4, hL4, hp0]
  have hN0 : 0 ≤ N := le_trans (by positivity) hN1
  have hpn : n ^ 2 / 4 ≤ L * (p * N) := by
    nlinarith only [mul_le_mul_of_nonneg_right h1 hN0, hN1]
  have hpn' : 100 * (n * E) ≤ p * N := by
    have h3 : L * 400 * E ≤ n := by
      have h5 : L * 400 ≤ E ^ 2 := by nlinarith only [hE2, hL3, hpoly, hEbig]
      rw [e2]; nlinarith only [mul_le_mul_of_nonneg_right h5 hE.le]
    have h2 : L * (100 * (n * E)) ≤ n ^ 2 / 4 := by nlinarith only [mul_le_mul_of_nonneg_left h3 hn.le]
    exact le_of_mul_le_mul_left (h2.trans hpn) hL
  exact ⟨hn, hE, hEbig, hnL, hBE, hnn, hpn', by nlinarith only [hp100, hN2, hN0, hp0], hp100⟩

private theorem v3_geom_aux2 {L E n N b M p u t : ℝ} (hn : 0 < n) (hE : 0 < E)
    (hnL : n * L ≤ n * E / 1000) (hBE : b ≤ n * E / 1000) (hnn : n * E ≤ n ^ 2 / 10 ^ 14)
    (hN1 : n ^ 2 / 4 ≤ N) (hp0 : 0 < p) (hp1 : p ≤ 1 / 100)
    (hb0 : 0 ≤ b) (hM1 : -(n * E) ≤ M - p * N) (hM2 : M - p * N ≤ n * E) (hu : u = N - b)
    (ht1 : -(n * L) ≤ t) (ht2 : t ≤ n * L) : |(M + t) / u - p| ≤ 15 * (E / n) := by
  have hu1 : n ^ 2 / 5 ≤ u := by rw [hu]; nlinarith only [hBE, hnn, hN1, sq_nonneg n]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu1
  have h5 : 3 * (n * E) ≤ 15 * (E / n) * u := by
    have : 15 * (E / n) * (n ^ 2 / 5) = 3 * (n * E) := by field_simp; ring
    rw [← this]; exact mul_le_mul_of_nonneg_left hu1 (by positivity)
  rw [div_sub' hu0.ne', abs_div, abs_of_pos hu0, div_le_iff₀ hu0]
  refine le_trans ?_ h5
  have hpB0 : 0 ≤ p * b := mul_nonneg hp0.le hb0
  have hpB : p * b ≤ b := mul_le_of_le_one_left hb0 (by linarith)
  have hnE0 : 0 < n * E := by positivity
  have hid : M + t - u * p = (M - p * N) + t + p * b := by rw [hu]; ring
  rw [hid, abs_le]
  constructor <;> linarith

/-- Size bookkeeping shared by both bounds. -/
theorem v3_window_geometry : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p → ∀ M : ℕ,
    |(M : ℝ) - p * n.choose 2| ≤ Real.exp (4 / 3 * v3L n) →
    ∀ B ⊆ edgePairs n, (B.card : ℝ) ≤ n * v3L n ^ 3 →
    let u : ℝ := (edgePairs n \ B).card
    (n : ℝ) ^ 2 / 5 ≤ u ∧ u ≤ (n : ℝ) ^ 2 / 2 ∧ n * v3L n ≤ M / 2 ∧ (M : ℝ) + n * v3L n ≤ u ∧
      Real.exp (4 / 3 * v3L n) ≤ M / 4 ∧ (M : ℝ) + n * v3L n ≤ (n : ℝ) ^ 2 / 2 ∧ 2 * M ≤ (edgePairs n \ B).card ∧
      (∀ t : ℝ, |t| ≤ n * v3L n → |(M + t) / u - p| ≤ 15 * Real.exp (-(2 / 3 * v3L n))) ∧
      15 * Real.exp (-(2 / 3 * v3L n)) ≤ 1 / 4 := by
  obtain ⟨Λ₁, h1, hΛ₁⟩ := v3_poly_exp 3 1000 (show (0 : ℝ) < 1 / 3 by norm_num)
  refine ⟨Λ₁, h1, fun n p h M hM B hB hBc => ?_⟩
  intro u
  have hexp := h.nexp
  have hn := h.n0
  have hL := h.L0
  obtain ⟨hN1, hN2⟩ := v3_choose_two_bounds h.n2
  have hu : u = n.choose 2 - B.card := v3_rest_card hB
  have hpoly := hΛ₁ _ h.big
  have e1 : Real.exp (4 / 3 * v3L n) = n * Real.exp (1 / 3 * v3L n) := by
    conv_rhs => rw [hexp, ← Real.exp_add]
    congr 1; ring
  have e2 : (n : ℝ) = Real.exp (1 / 3 * v3L n) ^ 3 := by
    conv_lhs => rw [hexp]
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have e3 : Real.exp (-(2 / 3 * v3L n)) = Real.exp (1 / 3 * v3L n) / n := by
    rw [eq_div_iff hn.ne']
    conv_lhs => rw [hexp, ← Real.exp_add]
    congr 1; ring
  obtain ⟨hM1, hM2⟩ := abs_le.mp hM
  rw [e1] at hM1 hM2 ⊢
  rw [e3]
  obtain ⟨_, hE, hEbig, hnL, hBE, hnn, hpn, hpN, hp100⟩ := v3_geom_aux1 h.L4 hpoly e2 hN1 hN2 h.p1 h.p4 h.p0 hBc
  set E := Real.exp (1 / 3 * v3L n)
  have hb0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hnE : 0 < n * E := by positivity
  have hsq : 0 < (n : ℝ) ^ 2 := by positivity
  have hu1 : (n : ℝ) ^ 2 / 5 ≤ u := by rw [hu]; linarith only [hBE, hnn, hN1, hsq]
  refine ⟨hu1, by rw [hu]; linarith only [hb0, hN2], by linarith only [hnL, hpn, hM1, hnE],
    by linarith only [hnL, hpN, hM2, hnn, hu1, hsq], by linarith only [hpn, hM1, hnE],
    by linarith only [hnL, hpN, hM2, hnn, hsq], ?_, ?_, ?_⟩
  · have : 2 * (M : ℝ) ≤ u := by linarith only [hpN, hM2, hnn, hu1, hsq]
    have h3 : ((2 * M : ℕ) : ℝ) ≤ ((edgePairs n \ B).card : ℝ) := by push_cast; exact this
    exact Nat.cast_le.mp h3
  · intro t ht
    obtain ⟨ht1, ht2⟩ := abs_le.mp ht
    exact v3_geom_aux2 hn hE hnL hBE hnn hN1 h.p0 hp100 hb0 hM1 hM2 hu ht1 ht2
  · rw [mul_div_assoc', div_le_iff₀ hn]
    have : n * E ≤ n * (n / 10 ^ 14) := by linarith only [hnn, show (n : ℝ) * (n / 10 ^ 14) = n ^ 2 / 10 ^ 14 by ring]
    linarith only [le_of_mul_le_mul_left this hn, hn]

set_option maxHeartbeats 1600000 in
/-- Janson's upper bound, uniform in the deleted pairs and in a wide window of edge counts. -/
theorem v3_hit_upper {η : ℝ} (hη : 0 < η) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n p, V3Loc Λ n p →
    v3Mu n p (v3ACut n p) ≤ Real.sqrt n → ∀ M : ℕ,
    |(M : ℝ) - p * n.choose 2| ≤ Real.exp (4 / 3 * v3L n) →
    ∀ F : Finset (Finset (Fin n)), F ⊆ univ.powersetCard (v3ACut n p) → (F.card : ℝ) ≤ Real.sqrt n →
    ∀ B ⊆ edgePairs n, (B.card : ℝ) ≤ n * v3L n ^ 3 →
    fixedCardProb (edgePairs n \ B) M (v3Hit n (v3ACut n p) F) ≤
      (1 + η) * Real.exp (-v3Mu n p (v3ACut n p)) := by
  let η' := min (η / 8) (1 / 8)
  have hη' : 0 < η' := by unfold η'; positivity
  obtain ⟨Λ₀, h0, hgeom⟩ := v3_window_geometry
  obtain ⟨Λ₁, _, hΛ₁⟩ := v3_poly_exp 4 (750 / η') (show (0 : ℝ) < 1 / 6 by norm_num)
  obtain ⟨Λ₂, _, hΛ₂⟩ := v3_poly_exp 2 (20 / η') (show (0 : ℝ) < 1 / 10 by norm_num)
  obtain ⟨Λ₃, _, hΛ₃⟩ := v3_poly_exp 0 (2 / η') (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max Λ₀ (max Λ₁ (max Λ₂ Λ₃)), h0.trans (le_max_left _ _), fun n p h hμ M hM F hF hFc B hB hBc => ?_⟩
  have hgeo := hgeom n p (h.mono (le_max_left _ _)) M hM B hB hBc
  have hp1 := hΛ₁ _ (((le_max_left _ _).trans (le_max_right _ _)).trans h.big)
  have hp2 := hΛ₂ _ ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h.big)
  have hp3 := hΛ₃ _ ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h.big)
  obtain ⟨hu1, hu2, hM0, hMu, _, hMn, _, hδ, hδ4⟩ := hgeo
  set u : ℝ := ((edgePairs n \ B).card : ℝ)
  set a := v3ACut n p
  set m := a.choose 2
  set δ := 15 * Real.exp (-(2 / 3 * v3L n))
  set μ := v3Mu n p a
  have hL := h.L0
  have hn := h.n0
  have hu0 : 0 < u := by nlinarith
  have hnL : 0 < n * v3L n := by positivity
  let p' := (M + n * v3L n) / u
  have hpd : |p' - p| ≤ δ := hδ _ (by rw [abs_of_pos hnL])
  have hp'0 : 0 < p' := by unfold p'; positivity
  have hp'1 : p' ≤ 1 := (div_le_one hu0).mpr hMu
  have hδ0 : 0 ≤ δ := by unfold δ; positivity
  have hm : (m : ℝ) ≤ 25 * v3L n ^ 4 := h.choose2_le
  -- error terms
  have hsqrt : Real.sqrt n = Real.exp (1 / 2 * v3L n) := by
    conv_lhs => rw [h.nexp, ← Real.exp_half]
    congr 1; ring
  have e1 : μ * (2 * m * δ) ≤ η' := by
    have h1 : 2 * m * δ ≤ 750 * v3L n ^ 4 * Real.exp (-(2 / 3 * v3L n)) := by
      unfold δ; nlinarith [Real.exp_pos (-(2 / 3 * v3L n))]
    refine (mul_le_mul hμ h1 (by positivity) (Real.sqrt_nonneg _)).trans ?_
    rw [hsqrt, show Real.exp (1 / 2 * v3L n) * (750 * v3L n ^ 4 * Real.exp (-(2 / 3 * v3L n))) =
      750 * v3L n ^ 4 * Real.exp (-(1 / 6 * v3L n)) by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hη'] at hp1; linarith
  have e2 : (F.card : ℝ) * ((1 - p) ^ m * 2) ≤ η' := by
    refine (mul_le_mul hFc (mul_le_mul_of_nonneg_right h.trial_le (by norm_num)) (by have := h.trial_pos; positivity)
      (Real.sqrt_nonneg _)).trans ?_
    rw [hsqrt, show Real.exp (1 / 2 * v3L n) * (Real.exp (-(3 * v3L n)) * 2) =
      2 * Real.exp (-(5 / 2 * v3L n)) by rw [← mul_assoc, ← Real.exp_add, mul_comm]; congr 2; ring]
    rw [pow_zero, mul_one, div_le_iff₀ hη', one_mul] at hp3
    have h2 : Real.exp (-(5 / 2 * v3L n)) ≤ (Real.exp (v3L n))⁻¹ := by
      rw [← Real.exp_neg, Real.exp_le_exp]; linarith
    refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
  have e3 : 10 * v3L n ^ 2 * Real.exp (-(v3L n) / 10) ≤ η' / 2 := by
    rw [show -(v3L n) / 10 = -(1 / 10 * v3L n) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hη'] at hp2; linarith
  have hmδ : 2 * m * δ ≤ 1 / 8 := by
    have hμ1 := h.muL
    have h1 : v3L n * (μ * (2 * m * δ)) ≤ v3L n * η' := mul_le_mul_of_nonneg_left e1 hL.le
    -- direct bound from the polynomial estimate
    have h2 : 2 * m * δ ≤ 750 * v3L n ^ 4 * Real.exp (-(2 / 3 * v3L n)) := by
      unfold δ; nlinarith [Real.exp_pos (-(2 / 3 * v3L n))]
    refine h2.trans ?_
    have h3 : Real.exp (-(2 / 3 * v3L n)) ≤ Real.exp (-(1 / 6 * v3L n)) := Real.exp_le_exp.mpr (by linarith)
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hη'] at hp1
    have h4 : η' ≤ 1 / 8 := min_le_right _ _
    nlinarith [Real.exp_pos (1 / 6 * v3L n)]
  -- the product-measure estimate
  have ha2 : 2 ≤ a := by have := h.a100; omega
  have hph := h.ph
  have hprod : powersetProb (edgePairs n \ B) p' (v3Hit n a F) ≤ Real.exp (-μ + 3 * η') := by
    refine (janson_upper_sdiff_exp _ _ hB hp'0.le hp'1 (extraIndepEdgeFamily n a F) ?_).trans
      (Real.exp_le_exp.mpr ?_)
    · intro C hC
      obtain ⟨S, _, rfl⟩ := mem_image.mp hC
      exact indepEdges_subset_edgePairs _
    · rw [v3_extra_sum ha2 hF]
      obtain ⟨hlo, hhi⟩ := v3_pow_compare h.ph hp'1 hδ0 hδ4 hpd m
      have hhi2 : (1 - p') ^ m ≤ (1 - p) ^ m * 2 := by
        refine hhi.trans (mul_le_mul_of_nonneg_left ?_ h.trial_pos.le)
        refine (Real.exp_le_exp.mpr (hmδ.trans (by norm_num : (1 : ℝ) / 8 ≤ 1 / 2))).trans ?_
        nlinarith [Real.exp_one_lt_d9, Real.exp_half (1 : ℝ), Real.sqrt_nonneg (Real.exp 1),
          Real.sq_sqrt (Real.exp_pos 1).le]
      have hJ : jansonDelta (extraIndepEdgeFamily n a F) p' ≤ 2 * (η' / 2) := by
        refine (jansonDelta_extraIndepEdgeFamily_le ha2 hp'0.le hp'1 F).trans ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ((h.pair_sum_le hμ).trans e3) (by norm_num))
        rw [mul_sum]
        refine sum_le_sum fun r _ => ?_
        unfold v3PairTerm
        have h5 := (v3_pow_compare h.ph hp'1 hδ0 hδ4 hpd (2 * a.choose 2 - r.choose 2)).2
        have h6 : Real.exp (2 * ((2 * a.choose 2 - r.choose 2 : ℕ) : ℝ) * δ) ≤ 2 := by
          have h7 : ((2 * a.choose 2 - r.choose 2 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast Nat.sub_le _ _
          have h8 : 2 * ((2 * a.choose 2 - r.choose 2 : ℕ) : ℝ) * δ ≤ 1 / 2 := by nlinarith
          refine (Real.exp_le_exp.mpr h8).trans ?_
          nlinarith [Real.exp_one_lt_d9, Real.exp_half (1 : ℝ), Real.sqrt_nonneg (Real.exp 1),
            Real.sq_sqrt (Real.exp_pos 1).le]
        have h9 : (1 - p') ^ (2 * a.choose 2 - r.choose 2) ≤ 2 * (1 - p) ^ (2 * a.choose 2 - r.choose 2) :=
          h5.trans ((mul_le_mul_of_nonneg_left h6 (pow_nonneg (by linarith) _)).trans_eq (mul_comm _ _))
        refine (mul_le_mul_of_nonneg_left h9 (by positivity)).trans_eq (by ring)
      have h10 : (n.choose a : ℝ) * ((1 - p) ^ m * (1 - 2 * m * δ)) = μ - μ * (2 * m * δ) := by
        change _ = (n.choose a : ℝ) * (1 - p) ^ m - (n.choose a : ℝ) * (1 - p) ^ m * (2 * m * δ); ring
      have h11 := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) (n.choose a))
      have h12 := mul_le_mul_of_nonneg_left hhi2 (Nat.cast_nonneg (α := ℝ) F.card)
      rw [h10] at h11
      linarith
  -- passage to a fixed number of edges
  have hUp : ((edgePairs n \ B).card : ℝ) * p' = M + n * v3L n := mul_div_cancel₀ _ hu0.ne'
  have htail : 1 - η' ≤ powersetProb (edgePairs n \ B) p' (fun T => M ≤ T.card) := by
    have hc := powersetProb_compl (edgePairs n \ B) p' (fun T => M ≤ T.card)
    have hlow : powersetProb (edgePairs n \ B) p' (fun T => ¬ M ≤ T.card) ≤ η' := by
      refine (powersetProb_mono hp'0.le hp'1 (E₂ := fun T => (T.card : ℝ) ≤
        ((edgePairs n \ B).card : ℝ) * p' - n * v3L n) ?_).trans ?_
      · intro T _ hT
        rw [hUp, add_sub_cancel_right]
        exact_mod_cast (not_le.mp hT).le
      · refine (powersetProb_card_lower_subgaussian _ hp'0 hp'1 hnL.le (Nat.cast_pos.mp hu0)).trans ?_
        rw [mul_assoc 2, hUp]
        have h13 : -(n * v3L n) ^ 2 / (2 * (M + n * v3L n)) ≤ -v3L n := by
          rw [div_le_iff₀ (by positivity)]
          have hL1 : 1 ≤ v3L n := by linarith [h.L4]
          nlinarith [mul_le_mul_of_nonneg_left hMn hL.le, mul_le_mul_of_nonneg_left hL1 (show 0 ≤ (n : ℝ) ^ 2 * v3L n by positivity)]
        refine (Real.exp_le_exp.mpr h13).trans ?_
        rw [pow_zero, mul_one, div_le_iff₀ hη', one_mul] at hp3
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith
    linarith
  have hη8 : η' ≤ 1 / 8 := min_le_right _ _
  have hmono := fixedCardProb_mul_tail_le_powersetProb (edgePairs n \ B) (M := M)
    (Nat.cast_le.mp (show ((M : ℕ) : ℝ) ≤ ((edgePairs n \ B).card : ℝ) by change _ ≤ u; linarith)) hp'0.le hp'1 (E := v3Hit n a F) (fun _ _ _ _ hs hT => v3Hit_mono hs hT)
  have hf0 := fixedCardProb_nonneg (edgePairs n \ B) M (v3Hit n a F)
  have h14 : fixedCardProb (edgePairs n \ B) M (v3Hit n a F) * (1 - η') ≤ Real.exp (-μ) * Real.exp (3 * η') := by
    rw [← Real.exp_add]; exact ((mul_le_mul_of_nonneg_left htail hf0).trans hmono).trans hprod
  have h15 : Real.exp (3 * η') ≤ (1 + η) * (1 - η') := by
    have h16 := v3_abs_exp_sub_one_sub_le (3 * η')
    have h17 : Real.exp |3 * η'| ≤ 2 := by
      rw [abs_of_pos (by positivity)]
      refine (Real.exp_le_exp.mpr (by linarith : 3 * η' ≤ 1 / 2)).trans ?_
      nlinarith [Real.exp_one_lt_d9, Real.exp_half (1 : ℝ), Real.sqrt_nonneg (Real.exp 1),
        Real.sq_sqrt (Real.exp_pos 1).le]
    have h18 := (le_abs_self _).trans (h16.trans (mul_le_mul_of_nonneg_left h17 (sq_nonneg _)))
    have h19 : η' ≤ η / 8 := min_le_left _ _
    nlinarith
  have h20 : 0 < 1 - η' := by linarith
  refine le_of_mul_le_mul_right (h14.trans ?_) h20
  calc Real.exp (-μ) * Real.exp (3 * η') ≤ Real.exp (-μ) * ((1 + η) * (1 - η')) :=
        mul_le_mul_of_nonneg_left h15 (Real.exp_pos _).le
    _ = _ := by ring

end ChiGnpE2E
