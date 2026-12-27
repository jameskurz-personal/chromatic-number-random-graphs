module

public import ChiGnpE2E.V3CorrGen
public import ChiGnpE2E.V3CorrRound
import Mathlib.Tactic

/-!
# Typical Matchings for Bounded `H` (`V3CorrTyp`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

The core of Proposition 16.5 of Paper 13 v4. A matching is *typical* if its numbers of labels of the sizes
`α₊ - 1` and `α₊ - 2` are within `δ k` of `k π̂` and it has at most `δ k` labels of size `α₊`.
* `typ_mean`: the residual mean of a typical matching is within `40 H δ` of `ŝ_d`;
* `typ_insert`: for a typical matching, `Q w_{M ∪ W} / w_M = ρ̂ e^{± 1000 H δ}`;
* `annJ_ge`: a lower bound for the annealed dense mass, from the matchings with `δ = L^{-4}`;
* `Mid.typ`: the random matching is typical with `δ = 1/L`, except with quenched probability of mean
  at most `3 e^{-L²}`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset Filter Topology
open scoped BigOperators Classical

namespace SZ

variable {n k : ℕ} {p : ℝ}

/-! ### Part 1: The residual mean -/

/-- Not typical. -/
def BadT (n k : ℕ) (p δ : ℝ) (M : Finset (Finset (Fin n))) : Prop :=
  BadM n k p δ M ∨ δ * k < (cnu (v3ACut n p) M : ℝ)

/-- Sums over a matching by the size of the labels. -/
theorem sum_by_size (S : SZ n k p) {M : Finset (Finset (Fin n))} (hM : M ⊆ labels n (v3ACut n p)) (f : ℕ → ℝ) :
    ∑ W ∈ M, f W.card = f (v3ACut n p) * cnu (v3ACut n p) M + (f (v3ACut n p - 1) * cnu (v3ACut n p - 1) M
      + f (v3ACut n p - 2) * cnu (v3ACut n p - 2) M) := by
  rw [← S.sz_sum (fun u => f u * cnu u M)]
  rw [← Finset.sum_fiberwise_of_maps_to (t := sz n p) (g := Finset.card) (fun W hW => card_mem_sz (hM hW))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f u) fun W hW => by rw [(Finset.mem_filter.mp hW).2], Finset.sum_const,
    nsmul_eq_mul]
  unfold cnu; ring

/-- The data of a typical matching. -/
theorem typ_mean (S : SZ n k p) {δ : ℝ} (hδ0 : 0 < δ)
    {M : Finset (Finset (Fin n))} (hM : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)))
    (hT : ¬ BadT n k p δ M) :
    |((k - M.card : ℕ) : ℝ) - k * hth n k p| ≤ 3 * δ * k ∧
      |((n - (matchingVerts M).card : ℕ) : ℝ) / ((k - M.card : ℕ) : ℝ) - hsd n k p| ≤ 28 * v3H p * δ := by
  have hM' : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) := by
    rw [mem_matchingsIn_iff] at hM ⊢; exact ⟨hM.1, hM.2.1, by omega⟩
  have F := S.mfacts hM'
  obtain ⟨hMΛ, hMd, -⟩ := mem_matchingsIn_iff.mp hM
  unfold BadT BadM at hT
  push Not at hT
  obtain ⟨⟨h1, h2⟩, h3⟩ := hT
  have hk := S.k_pos
  have hH0 := S.H_pos
  have hθ := S.hth_facts
  have hθe : hth n k p = 1 - hpi n k p (v3ACut n p - 1) - hpi n k p (v3ACut n p - 2) := rfl
  have p1 := hpi_pos n k p (v3ACut n p - 1)
  have p2 := hpi_pos n k p (v3ACut n p - 2)
  have c1 : (M.card : ℝ) = cnu (v3ACut n p) M + (cnu (v3ACut n p - 1) M + cnu (v3ACut n p - 2) M) := by
    have := S.sum_by_size hMΛ (fun _ => 1)
    simpa using this
  have c2 : ((matchingVerts M).card : ℝ) = (v3ACut n p : ℝ) * cnu (v3ACut n p) M
      + (((v3ACut n p - 1 : ℕ) : ℝ) * cnu (v3ACut n p - 1) M + ((v3ACut n p - 2 : ℕ) : ℝ) * cnu (v3ACut n p - 2) M) := by
    have := S.sum_by_size hMΛ (fun u => (u : ℝ))
    rw [← this, card_verts hMd]; push_cast; rfl
  have hj : ((k - M.card : ℕ) : ℝ) = k - M.card := by
    rw [Nat.cast_sub (by have := F.tle; omega)]
  have hv : ((n - (matchingVerts M).card : ℕ) : ℝ) = n - (matchingVerts M).card := by
    rw [Nat.cast_sub F.vle]
  have hjge := F.jge
  set j := ((k - M.card : ℕ) : ℝ) with hjd
  set ja : ℝ := (cnu (v3ACut n p) M : ℝ)
  set jb : ℝ := (cnu (v3ACut n p - 1) M : ℝ)
  set jc : ℝ := (cnu (v3ACut n p - 2) M : ℝ)
  have hja0 : 0 ≤ ja := Nat.cast_nonneg _
  obtain ⟨b1, b2⟩ := abs_le.mp h1
  obtain ⟨b3, b4⟩ := abs_le.mp h2
  have g1 : |j - k * hth n k p| ≤ 3 * δ * k := by
    rw [hj, c1, hθe, abs_le]; constructor <;> nlinarith
  refine ⟨g1, ?_⟩
  obtain ⟨-, a1, a2⟩ := S.size_dist (u := v3ACut n p) (by simp [sz])
  obtain ⟨-, a3, a4⟩ := S.size_dist (u := v3ACut n p - 1) (by simp [sz])
  obtain ⟨-, a5, a6⟩ := S.size_dist (u := v3ACut n p - 2) (by simp [sz])
  have hs := S.hZ_split.2.2
  set s := (n : ℝ) / k with hsd'
  have hns : (n : ℝ) = s * k := by rw [hsd']; field_simp
  have hj0 : 0 < j := by linarith
  have hθ0 : 0 < hth n k p := by linarith [hθ.1]
  rw [abs_of_nonneg a2] at a1
  rw [abs_of_nonneg a4] at a3
  rw [abs_of_nonneg a6] at a5
  set ya := (v3ACut n p : ℝ) - s
  set yb := ((v3ACut n p - 1 : ℕ) : ℝ) - s
  set yc := ((v3ACut n p - 2 : ℕ) : ℝ) - s
  set πb := hpi n k p (v3ACut n p - 1)
  set πc := hpi n k p (v3ACut n p - 2)
  set θ := hth n k p
  have e1 : (hsd n k p - s) * θ = -(yb * πb + yc * πc) := by rw [hs]; field_simp
  have e2 : ((n - (matchingVerts M).card : ℕ) : ℝ) = s * j - (ya * ja + yb * jb + yc * jc) := by
    rw [hv, c2, hj, c1, hns]; simp only [ya, yb, yc]; ring
  have e3 : (((n - (matchingVerts M).card : ℕ) : ℝ) / j - hsd n k p) * (j * θ)
      = -(θ * ya * ja) - yb * (θ * (jb - k * πb) - πb * (j - k * θ))
        - yc * (θ * (jc - k * πc) - πc * (j - k * θ)) := by
    have : (((n - (matchingVerts M).card : ℕ) : ℝ) / j - hsd n k p) * (j * θ)
        = ((n - (matchingVerts M).card : ℕ) : ℝ) * θ - j * (hsd n k p * θ) := by field_simp
    rw [this, e2]
    have e4 : hsd n k p * θ = s * θ - (yb * πb + yc * πc) := by linarith
    rw [e4]; ring
  -- each bracket is at most `4 δ k`
  have hπ1 : πb ≤ 1 := by linarith
  have hπ2 : πc ≤ 1 := by linarith
  have hδk : 0 ≤ δ * k := by positivity
  have key : ∀ (π J : ℝ), 0 < π → π ≤ 1 → |J - k * π| ≤ δ * k → |θ * (J - k * π) - π * (j - k * θ)| ≤ 4 * (δ * k) := by
    intro π J hπ0 hπ1 hJ
    calc _ ≤ |θ * (J - k * π)| + |π * (j - k * θ)| := abs_sub _ _
      _ = θ * |J - k * π| + π * |j - k * θ| := by rw [abs_mul, abs_mul, abs_of_pos hθ0, abs_of_pos hπ0]
      _ ≤ 1 * (δ * k) + 1 * (3 * δ * k) := by
          refine add_le_add (mul_le_mul hθ.2 hJ (abs_nonneg _) zero_le_one) (mul_le_mul hπ1 g1 (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have k1 := key πb jb p1 hπ1 h1
  have k2 := key πc jc p2 hπ2 h2
  have k3 : |(((n - (matchingVerts M).card : ℕ) : ℝ) / j - hsd n k p) * (j * θ)| ≤ 27 * v3H p * (δ * k) := by
    rw [e3]
    have t1 : |θ * ya * ja| ≤ 1 * (3 * v3H p) * (δ * k) := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_mul hθ.2 a1 a2 zero_le_one) h3 hja0 (by positivity)
    have t2 : |yb * (θ * (jb - k * πb) - πb * (j - k * θ))| ≤ 3 * v3H p * (4 * (δ * k)) := by
      rw [abs_mul, abs_of_nonneg a4]; exact mul_le_mul a3 k1 (abs_nonneg _) (by positivity)
    have t3 : |yc * (θ * (jc - k * πc) - πc * (j - k * θ))| ≤ 3 * v3H p * (4 * (δ * k)) := by
      rw [abs_mul, abs_of_nonneg a6]; exact mul_le_mul a5 k2 (abs_nonneg _) (by positivity)
    obtain ⟨t1a, t1b⟩ := abs_le.mp t1
    obtain ⟨t2a, t2b⟩ := abs_le.mp t2
    obtain ⟨t3a, t3b⟩ := abs_le.mp t3
    rw [abs_le]; constructor <;> linarith
  have hjθ : 98 / 100 * (k : ℝ) ≤ j * θ := by
    calc 98 / 100 * (k : ℝ) ≤ 998 / 1000 * k * (99 / 100) := by nlinarith
      _ ≤ _ := mul_le_mul hjge hθ.1 (by norm_num) hj0.le
  rw [abs_mul, abs_of_pos (mul_pos hj0 hθ0)] at k3
  have hx0 := abs_nonneg (((n - (matchingVerts M).card : ℕ) : ℝ) / j - hsd n k p)
  have h5 := (mul_le_mul_of_nonneg_left hjθ hx0).trans k3
  have h6 : |((n - (matchingVerts M).card : ℕ) : ℝ) / j - hsd n k p| * (98 / 100) * k ≤ 27 * v3H p * δ * k := by
    linarith
  have h7 := le_of_mul_le_mul_right h6 hk
  have : 0 < v3H p * δ := by positivity
  linarith

/-- The coefficient `j π_u^{[d]}` near a typical matching. -/
theorem typ_coef (S : SZ n k p) {δ j s' : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (hj : |j - k * hth n k p| ≤ 3 * δ * k) (h1 : v3S0 n p - 1 / 50 ≤ s') (h2 : s' ≤ v3S0 n p + 1 / 10 ^ 30)
    (hs : |s' - hsd n k p| ≤ 40 * v3H p * δ) {u : ℕ} (hu : u ∈ sz n p) :
    Real.exp (-(1000 * v3H p * δ)) * (k * hpi n k p u) ≤ j * v3PiExtrap (cap n p) (v3q p) s' u ∧
      j * v3PiExtrap (cap n p) (v3q p) s' u ≤ Real.exp (1000 * v3H p * δ) * (k * hpi n k p u) := by
  have hk := S.k_pos
  have hH := S.hH
  have hH0 := S.H_pos
  obtain ⟨t1, t2⟩ := S.hth_facts
  have hθ0 : 0 < hth n k p := by linarith
  obtain ⟨d1, d2, d3⟩ := S.hsd_facts
  have hs2 := S.s_bounds.2
  have hdist := (S.size_dist hu).1
  have ha := S.a_nat
  have hpu := hpi_pos n k p u
  obtain ⟨j1, j2⟩ := abs_le.mp hj
  have hkθ : 0 < k * hth n k p := by positivity
  have hj0 : 0 < j := by nlinarith
  -- `log (j / (k θ))`
  have l1 : |Real.log j - Real.log (k * hth n k p)| ≤ 7 * δ := by
    have a1 := Real.log_le_sub_one_of_pos (div_pos hj0 hkθ)
    have a2 := Real.log_le_sub_one_of_pos (div_pos hkθ hj0)
    rw [Real.log_div hj0.ne' hkθ.ne'] at a1
    rw [Real.log_div hkθ.ne' hj0.ne'] at a2
    have a3 : j / (k * hth n k p) ≤ 1 + 7 * δ := by
      rw [div_le_iff₀ hkθ]; nlinarith [mul_pos hδ0 hk]
    have a4 : k * hth n k p / j ≤ 1 + 7 * δ := by
      rw [div_le_iff₀ hj0]; nlinarith [mul_pos hδ0 hk]
    rw [abs_le]; constructor <;> linarith
  -- the change of the mean
  have l2 : |Real.log (v3PiExtrap (cap n p) (v3q p) s' u)
      - Real.log (v3PiExtrap (cap n p) (v3q p) (hsd n k p) u)| ≤ 24 * (40 * v3H p * δ) := by
    rcases le_total s' (hsd n k p) with h | h
    · have := S.pi_lip h1 h (d2.trans hs2) hdist
      rw [abs_sub_comm] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      linarith [(abs_le.mp hs).1]
    · have := S.pi_lip (by linarith) h h2 hdist
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      linarith [(abs_le.mp hs).2]
  rw [d3 u] at l2
  have hπ' := pi_pos (cap n p) (v3q p) s' u
  have e1 : Real.log (k * hpi n k p u) = Real.log (k * hth n k p) + Real.log (hpi n k p u / hth n k p) := by
    rw [← Real.log_mul hkθ.ne' (by positivity)]; congr 1; field_simp
  have e2 : Real.log (j * v3PiExtrap (cap n p) (v3q p) s' u)
      = Real.log j + Real.log (v3PiExtrap (cap n p) (v3q p) s' u) := Real.log_mul hj0.ne' hπ'.ne'
  obtain ⟨b1, b2⟩ := abs_le.mp l1
  obtain ⟨b3, b4⟩ := abs_le.mp l2
  have hδH : 6 * δ ≤ v3H p * δ := mul_le_mul_of_nonneg_right hH hδ0.le
  have hkp : 0 < k * hpi n k p u := by positivity
  have hjp : 0 < j * v3PiExtrap (cap n p) (v3q p) s' u := by positivity
  constructor
  · rw [← Real.log_le_log_iff (by positivity) hjp, Real.log_mul (Real.exp_pos _).ne' hkp.ne', Real.log_exp,
      e1, e2]
    linarith
  · rw [← Real.log_le_log_iff hjp (by positivity), Real.log_mul (Real.exp_pos _).ne' hkp.ne', Real.log_exp,
      e1, e2]
    linarith

/-- **Insertion into a typical matching.** -/
theorem typ_insert (S : SZ n k p) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hδk : 8 ≤ δ * k)
    {M : Finset (Finset (Fin n))} {W : Finset (Fin n)}
    (hM : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p))) (hT : ¬ BadT n k p δ M)
    (hW : W ∈ labels n (v3ACut n p)) (hdis : ∀ U ∈ M, Disjoint U W) (hc : M.card + 1 ≤ mStar n p) :
    Real.exp (-(1000 * v3H p * δ)) * hrho n k p W.card * wt n k p M
        ≤ Qfit n (n - (matchingVerts M).card) W.card * wt n k p (insert W M) ∧
    Qfit n (n - (matchingVerts M).card) W.card * wt n k p (insert W M)
        ≤ Real.exp (1000 * v3H p * δ) * hrho n k p W.card * wt n k p M := by
  have hu := card_mem_sz hW
  have hk := S.k_pos
  have hH := S.hH
  have hH0 := S.H_pos
  obtain ⟨hMΛ, hMd, hMc⟩ := mem_matchingsIn_iff.mp hM
  have hWpos : 1 ≤ W.card := by
    have h3 := hu; have := S.a_nat
    unfold sz at h3; simp only [Finset.mem_insert, Finset.mem_singleton] at h3; omega
  have hWM : W ∉ M := fun h => by
    have := hdis W h
    rw [Finset.disjoint_self_iff_empty] at this
    rw [this] at hWpos; simp at hWpos
  have hM1 : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) :=
    mem_matchingsIn_iff.mpr ⟨hMΛ, hMd, by omega⟩
  have hdM : ((insert W M : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id := by
    rw [Finset.coe_insert]; exact hMd.insert fun V hV _ => (hdis V hV).symm
  have hM2 : insert W M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) :=
    mem_matchingsIn_iff.mpr ⟨Finset.insert_subset hW hMΛ, hdM, by rw [Finset.card_insert_of_notMem hWM]; omega⟩
  have F1 := S.mfacts hM1
  have F2 := S.mfacts hM2
  obtain ⟨m1, m2⟩ := S.typ_mean hδ0 hM hT
  have hex := S.insert_exact hM hW hdis
  simp only at hex
  have hs1 := S.s_bounds
  have hm := S.mu_pos ((sz_le hu).trans S.aCut_loc.2.2.2)
  have hw := wt_pos n k p M
  -- the residual means before and after the insertion
  have hcard : (matchingVerts (insert W M)).card = (matchingVerts M).card + W.card := by
    rw [card_verts hdM, card_verts hMd, Finset.sum_insert hWM, add_comm]
  have hj0 : 0 < ((k - M.card : ℕ) : ℝ) := by have := F1.jge; nlinarith
  have hv' : ((n - (matchingVerts (insert W M)).card : ℕ) : ℝ) = ((n - (matchingVerts M).card : ℕ) : ℝ) - W.card := by
    have h1 := F2.vle
    rw [hcard] at h1 ⊢
    rw [Nat.cast_sub h1, Nat.cast_sub F1.vle]; push_cast; ring
  have hj' : ((k - (insert W M).card : ℕ) : ℝ) = ((k - M.card : ℕ) : ℝ) - 1 := by
    have h1 := F1.tle
    rw [Finset.card_insert_of_notMem hWM, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hd2 : |((n - (matchingVerts (insert W M)).card : ℕ) : ℝ) / ((k - (insert W M).card : ℕ) : ℝ)
      - hsd n k p| ≤ 40 * v3H p * δ := by
    set v : ℝ := ((n - (matchingVerts M).card : ℕ) : ℝ)
    set j : ℝ := ((k - M.card : ℕ) : ℝ)
    have hj9 : 9 / 10 * (k : ℝ) ≤ j - 1 := by
      have h3 : 998 / 1000 * (k : ℝ) ≤ j := F1.jge
      have : 100 * 8 ≤ (k : ℝ) := by nlinarith
      linarith
    have hj1 : 0 < j - 1 := by linarith
    have e : (v - W.card) / (j - 1) - v / j = (v / j - W.card) / (j - 1) := by field_simp; ring
    have h4 : |v / j - W.card| ≤ 4 * v3H p := by
      have b1 := S.size_dist hu
      have b2 : v / j ≤ (n : ℝ) / k := F1.hi
      have b3 : (n : ℝ) / k - 11 / 1000 ≤ v / j := F1.lo
      obtain ⟨b4, b5⟩ := abs_le.mp b1.2.1
      rw [abs_le]; constructor <;> linarith
    have h5 : |(v / j - W.card) / (j - 1)| ≤ v3H p * δ := by
      rw [abs_div, abs_of_pos hj1, div_le_iff₀ hj1]
      calc _ ≤ 4 * v3H p := h4
        _ ≤ v3H p * (δ * (9 / 10 * k)) := by nlinarith
        _ ≤ _ := by rw [mul_assoc]; gcongr
    rw [hv', hj']
    have h6 : (v - W.card) / (j - 1) - hsd n k p = (v / j - W.card) / (j - 1) + (v / j - hsd n k p) := by
      rw [← e]; ring
    rw [h6]
    refine (abs_add_le _ _).trans ?_
    have : 0 < v3H p * δ := by positivity
    linarith
  have hd1 : |((n - (matchingVerts M).card : ℕ) : ℝ) / ((k - M.card : ℕ) : ℝ) - hsd n k p| ≤ 40 * v3H p * δ :=
    m2.trans (by have : 0 < v3H p * δ := by positivity
                 linarith)
  have r1 := (S.typ_coef hδ0 hδ1 m1 (by linarith [F2.lo, hs1.1]) (F2.hi.trans hs1.2) hd2 hu).1
  have r2 := (S.typ_coef hδ0 hδ1 m1 (by linarith [F1.lo, hs1.1]) (F1.hi.trans hs1.2) hd1 hu).2
  constructor
  · refine le_trans ?_ hex.1
    refine mul_le_mul_of_nonneg_right ?_ hw.le
    unfold hrho
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right r1 hm.le
  · refine hex.2.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hw.le
    unfold hrho
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right r2 hm.le

/-! ### Part 2: The annealed dense mass -/

/-- Not minimising over the tilt costs little at a typical matching. -/
theorem typ_loss (S : SZ n k p) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    {M : Finset (Finset (Fin n))} (hM : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)))
    (hT : ¬ BadT n k p δ M) :
    annT n p (hnu n k p) (n - (matchingVerts M).card) (k - M.card) ≤ wt n k p M * Real.exp (28 * v3H p * δ * k) := by
  have hM' : M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)) := by
    rw [mem_matchingsIn_iff] at hM ⊢; exact ⟨hM.1, hM.2.1, by omega⟩
  have F := S.mfacts hM'
  obtain ⟨-, m2⟩ := S.typ_mean hδ0 hM hT
  have hs1 := S.s_bounds
  have ha := S.a_nat
  have hlo := F.lo
  have hhi := F.hi
  have hjk : ((k - M.card : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
  set v := n - (matchingVerts M).card
  set j := k - M.card
  have hj0 : 0 < j := by have := F.tle; change 0 < k - _; omega
  have hv0 : 0 < v := by have := F.hv; change 0 < n - _; omega
  have hj : (0 : ℝ) < j := by exact_mod_cast hj0
  have hv : (0 : ℝ) < v := by exact_mod_cast hv0
  obtain ⟨hν', hmean⟩ := v3SaddleNu_spec S.cap_pos (v3q p) (div_pos hv hj) (S.mean_lt_cap hhi)
  have hν := S.hnu_spec.1
  -- the tilt `ν̂` is the saddle at `ŝ_d`
  have h1 := tilted_legendre_min S.cap_pos (v3q p) (v := hsd n k p) (l := 1) one_pos hν hν'
    (by rw [div_one]; rfl)
  have h2 : |Real.log (hnu n k p) - Real.log (v3SaddleNu (cap n p) (v3q p) ((v : ℝ) / j))| ≤ 1 :=
    S.nu_caps S.capb.1 S.capb.2.1 (by unfold cap; omega) (by unfold cap; omega) (by linarith) hs1.2
      (by linarith) (hhi.trans hs1.2)
  have hZ := tiltedZ_pos (cap n p) hν (v3q p)
  have hvf : (0 : ℝ) < (v.factorial : ℝ) := by positivity
  have hjf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  unfold wt
  rw [← Real.log_le_log_iff (annT_pos hν _ _) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  unfold annT v3SInt v3Legendre
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div hvf.ne' hjf.ne',
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  simp only
  set lν := Real.log (hnu n k p)
  set lν' := Real.log (v3SaddleNu (cap n p) (v3q p) ((v : ℝ) / j))
  set A := Real.log (tiltedZ (cap n p) (hnu n k p) (v3q p))
  set A' := Real.log (tiltedZ (cap n p) (v3SaddleNu (cap n p) (v3q p) ((v : ℝ) / j)) (v3q p))
  set s' := (v : ℝ) / j with hs'
  have hvj : (v : ℝ) = s' * j := by rw [hs']; field_simp
  have h3 : (hsd n k p - s') * (lν - lν') ≤ 28 * v3H p * δ := by
    have h4 : |(hsd n k p - s') * (lν - lν')| ≤ 28 * v3H p * δ * 1 := by
      rw [abs_mul]
      refine mul_le_mul ?_ h2 (abs_nonneg _) (by have := S.H_pos; positivity)
      rw [abs_sub_comm]; exact m2
    linarith [le_abs_self ((hsd n k p - s') * (lν - lν'))]
  have h5 : A - A' - s' * (lν - lν') ≤ 28 * v3H p * δ := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hj.le
  have h7 : (j : ℝ) * (28 * v3H p * δ) ≤ 28 * v3H p * δ * k := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hjk (by have := S.H_pos; positivity)
  rw [hvj]
  linarith

theorem annJ_dense (S : SZ n k p) :
    annJ n k p 0 = ∑ M ∈ matchingsIn (m0 n p) (setsOf n (szD n p)), wt n k p M * prM p M := by
  have hr : Prob01 (setsOf n (szD n p)) (lr p) := fun W hW => S.prob01 W (setsOf_sub (szD_sub n p) hW)
  rw [S.annJ_zero]
  unfold flZ
  have h1 : ∀ Y ⊆ setsOf n (szD n p), ∑ M ∈ matchingsIn (m0 n p) Y, wt n k p M
      = ∑ M ∈ matchingsIn (m0 n p) (setsOf n (szD n p)), wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0) := by
    intro Y hY
    have e : matchingsIn (m0 n p) Y = (matchingsIn (m0 n p) (setsOf n (szD n p))).filter (fun M => M ⊆ Y) := by
      ext M
      rw [Finset.mem_filter, mem_matchingsIn_iff, mem_matchingsIn_iff]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨⟨a.trans hY, b, c⟩, a⟩
      · rintro ⟨⟨-, b, c⟩, a⟩; exact ⟨a, b, c⟩
    rw [e, Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ => ?_
    split_ifs <;> simp
  rw [pe_congr h1, pe_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [pe_mul, pe_superset (mem_matchingsIn_iff.mp hM).1]; rfl

/-- **Lower bound for the annealed dense mass.** -/
theorem annJ_ge (S : SZ n k p) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hδk : 100 ≤ k * δ ^ 2) :
    Stot n k p / 2 ≤ annJ n k p 0 * Real.exp (28 * v3H p * δ * k) := by
  have hν := S.hnu_spec.1
  have h1 := S.dense_mass
  have h2 := S.bad_mass (δ := δ) (J := 0) hδ0 (by linarith)
  have hSt := S.Stot_pos
  have hsub : matchingsIn (m0 n p) (setsOf n (szD n p)) ⊆ matchingsIn (m0 n p) (labels n (v3ACut n p)) :=
    matchingsIn_mono_fl (setsOf_sub (szD_sub n p))
  have hzero : ∀ M ∈ matchingsIn (m0 n p) (setsOf n (szD n p)), cnu (v3ACut n p) M = 0 := by
    intro M hM
    unfold cnu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro W hW h
    have h3 := mem_setsOf.mp ((mem_matchingsIn_iff.mp hM).1 hW)
    have := S.a_nat
    simp only [szD, Finset.mem_insert, Finset.mem_singleton] at h3
    omega
  set f : Finset (Finset (Fin n)) → ℝ := fun M =>
    annT n p (hnu n k p) (n - (matchingVerts M).card) (k - M.card) * prM p M with hf
  have hf0 : ∀ M, 0 ≤ f M := fun M => mul_nonneg (annT_pos hν _ _).le (S.prM_pos M).le
  have h3 : ∑ M ∈ matchingsIn (m0 n p) (setsOf n (szD n p)), f M
      ≤ annJ n k p 0 * Real.exp (28 * v3H p * δ * k)
        + ∑ M ∈ (matchingsIn (m0 n p) (labels n (v3ACut n p))).filter
          (fun M => BadM n k p δ M ∧ (cnu (v3ACut n p) M : ℝ) ≤ 0), f M := by
    rw [S.annJ_dense, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
      (matchingsIn (m0 n p) (setsOf n (szD n p))) (fun M => BadM n k p δ M) f, add_comm]
    refine add_le_add ?_ ?_
    · refine (Finset.sum_le_sum fun M hM => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun M _ _ => ?_)
      · obtain ⟨h4, h5⟩ := Finset.mem_filter.mp hM
        have h6 : M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)) := by
          have := mem_matchingsIn_iff.mp (hsub h4)
          exact mem_matchingsIn_iff.mpr ⟨this.1, this.2.1, this.2.2.trans S.m0_le_mStar'⟩
        have h7 : ¬ BadT n k p δ M := by
          unfold BadT
          rw [not_or, not_lt, hzero M h4]
          exact ⟨h5, by push_cast; have := S.k_pos; positivity⟩
        have := mul_le_mul_of_nonneg_right (S.typ_loss hδ0 hδ1 h6 h7) (S.prM_pos M).le
        simp only [hf]; linarith
      · have := wt_pos n k p M; have := S.prM_pos M; positivity
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun M hM => ?_) fun M _ _ => hf0 M
      obtain ⟨h4, h5⟩ := Finset.mem_filter.mp hM
      refine Finset.mem_filter.mpr ⟨hsub h4, h5, ?_⟩
      rw [hzero M h4]; simp
  have e1 : Real.exp (-(4 / 10 * (m0 n p : ℝ))) ≤ 1 / 4 := by
    have h4 : (1000 : ℝ) ≤ m0 n p := by exact_mod_cast S.demand_le.2
    have h5 := Real.add_one_le_exp (4 / 10 * (m0 n p : ℝ))
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e2 : 4 * Real.exp (10 * v3L n * 0 + 1 - k * δ ^ 2 / 4) ≤ 1 / 4 := by
    have h5 := Real.add_one_le_exp (k * δ ^ 2 / 4 - 1)
    have : Real.exp (10 * v3L n * 0 + 1 - k * δ ^ 2 / 4) = (Real.exp (k * δ ^ 2 / 4 - 1))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [this, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
  have e3 := mul_le_mul_of_nonneg_left e1 hSt.le
  have e4 := mul_le_mul_of_nonneg_left e2 hSt.le
  have h1' : Stot n k p * (1 - Real.exp (-(4 / 10 * (m0 n p : ℝ))))
      ≤ ∑ M ∈ matchingsIn (m0 n p) (setsOf n (szD n p)), f M := h1
  linarith

/-! ### Part 3: The random matching is typical -/

/-- The quenched probability that the random matching is not typical. -/
noncomputable def qbad (n k : ℕ) (p δ : ℝ) (Y : Finset (Finset (Fin n))) : ℝ :=
  (∑ M ∈ (matchingsIn (m0 n p) Y).filter (BadT n k p δ), wt n k p M) / ZZ n k p Y

theorem qbad_mem (n k : ℕ) (p δ : ℝ) (Y : Finset (Finset (Fin n))) : 0 ≤ qbad n k p δ Y ∧ qbad n k p δ Y ≤ 1 := by
  have hZ := ZZ_pos n k p Y
  unfold qbad
  refine ⟨div_nonneg (Finset.sum_nonneg fun M _ => (wt_pos n k p M).le) hZ.le, ?_⟩
  rw [div_le_one hZ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun M _ _ => (wt_pos n k p M).le

/-- The balance of exponents. -/
theorem typ_expo {κ c : ℝ} (S : SZ n k p) (D : Mid n k p κ c) :
    (bA n p : ℝ) ≤ 1 / v3L n * k ∧
      sD n c + 28 * v3H p * (1 / v3L n ^ 4) * k + (10 * v3L n * bA n p + 1 - k * (1 / v3L n) ^ 2 / 4) + 3
        ≤ -(v3L n ^ 2) := by
  have hL := S.L_pos
  have hL1 := S.hL
  have hH := S.HL
  have hk := S.k_pos
  have hE := Mid.expo S D
  have hc1 := D.hc1
  have hn := S.n_pos
  have hs := S.s0_pos
  have ha : v3S0 n p ≤ v3ACut n p := by have := S.aCut_loc.1; have := S.hH; linarith
  have hsb := S.s0_big
  have hbA : (0 : ℝ) ≤ bA n p := Nat.cast_nonneg _
  have hsD : 0 ≤ sD n c := by unfold sD etaD; positivity
  have h0 : 0 ≤ (n : ℝ) * (64 * lam n p ^ 2 * (v3ACut n p : ℝ) ^ 2
          + 3 * n * Real.exp (κ * v3L n) / Real.exp ((1 + κ + 9 / 10 * c) * v3L n)) := by positivity
  -- the main budget
  have hbud : lam n p * sgm n p ≤ k / (100 * v3L n ^ 2) := by
    unfold lam sgm
    have ha0 : (0 : ℝ) < v3ACut n p := by linarith
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := S.k_bounds.1
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : v3S0 n p * 1 ≤ (v3ACut n p : ℝ) ^ 4 := by
      have h3 : (1 : ℝ) ≤ v3ACut n p := by linarith
      calc v3S0 n p * 1 ≤ (v3ACut n p : ℝ) * (v3ACut n p : ℝ) ^ 3 := by
            gcongr; exact one_le_pow₀ h3
        _ = _ := by ring
    calc (n : ℝ) * (100 * v3L n ^ 2) ≤ k * (2 * v3S0 n p) * (100 * v3L n ^ 2) := by gcongr
      _ = k * (200 * (v3S0 n p * 1) * v3L n ^ 2) := by ring
      _ ≤ k * (512 * (v3ACut n p : ℝ) ^ 4 * v3L n ^ 2) := by gcongr; norm_num
      _ = _ := by ring
  have hkL : v3L n ^ 10 ≤ k := S.k_big
  have h5 : v3L n ^ 2 ≤ k / (100 * v3L n ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc v3L n ^ 2 * (100 * v3L n ^ 2) = 100 * v3L n ^ 4 := by ring
      _ ≤ v3L n ^ 6 * v3L n ^ 4 := by
          gcongr
          calc (100 : ℝ) ≤ v3L n := by linarith
            _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)
      _ = v3L n ^ 10 := by ring
      _ ≤ _ := hkL
  have h6 : 28 * v3H p * (1 / v3L n ^ 4) * k ≤ k / (100 * v3L n ^ 2) := by
    rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h7 : 2800 * v3H p ≤ v3L n ^ 2 := by nlinarith [S.H_pos]
    calc 28 * v3H p * k * (100 * v3L n ^ 2) = k * (2800 * v3H p) * v3L n ^ 2 := by ring
      _ ≤ k * v3L n ^ 2 * v3L n ^ 2 := by gcongr
      _ = _ := by ring
  have h8 : (k : ℝ) * (1 / v3L n) ^ 2 / 4 = 25 * (k / (100 * v3L n ^ 2)) := by field_simp; norm_num
  have h9 : (1 : ℝ) ≤ v3L n ^ 2 := one_le_pow₀ (by linarith)
  have h10 : v3L n * bA n p ≤ k / (100 * v3L n ^ 2) := by nlinarith [mul_nonneg hL.le hbA]
  constructor
  · have h11 : k / (100 * v3L n ^ 2) ≤ k * 1 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hL]
    linarith
  · rw [h8]
    nlinarith [mul_nonneg hL.le hbA]

/-- **The random matching is typical**, `δ = 1 / L`, except with mean quenched probability `3 e^{-L²}`. -/
theorem Mid.typ {κ c : ℝ} (S : SZ n k p) (D : Mid n k p κ c) :
    EI n p (qbad n k p (1 / v3L n)) ≤ 3 * Real.exp (-(v3L n ^ 2)) := by
  have hr := S.prob01
  have hL := S.L_pos
  have hL1 := S.hL
  have hk := S.k_pos
  have hν := S.hnu_spec.1
  have hJ0 : 0 < annJ n k p 0 := by
    rw [S.annJ_zero]
    exact pe_pos (fun W hW => hr W (setsOf_sub (szD_sub n p) hW)) fun Y => flZ_pos (wt_pos n k p) Y
  obtain ⟨hbA, hexpo⟩ := typ_expo S D
  set Δ := 1 / v3L n with hΔ
  set Λ := labels n (v3ACut n p) with hΛ
  set Λd := setsOf n (szD n p) with hΛd
  set 𝓑 := (matchingsIn (m0 n p) Λ).filter
    (fun M => BadM n k p Δ M ∧ (cnu (v3ACut n p) M : ℝ) ≤ bA n p) with h𝓑
  set D0 := Real.exp (-sD n c) * annJ n k p 0 with hD0
  have hD00 : 0 < D0 := by positivity
  let g1 : Finset (Finset (Fin n)) → ℝ := fun Y => if Real.log (annJ n k p 0) - sD n c
        ≤ Real.log (flZ (m0 n p) (wt n k p) (Y ∩ Λd)) then (0 : ℝ) else 1
  let g2 : Finset (Finset (Fin n)) → ℝ := fun Y => if cntA n p Y ≤ bA n p then (0 : ℝ) else 1
  have hpt : ∀ Y ⊆ Λ, qbad n k p Δ Y ≤ g1 Y + g2 Y
      + D0⁻¹ * ∑ M ∈ 𝓑, wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0) := by
    intro Y hY
    have hnn : ∀ M : Finset (Finset (Fin n)), 0 ≤ wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0) := fun M =>
      mul_nonneg (wt_pos n k p M).le (by split_ifs <;> norm_num)
    have hq := qbad_mem n k p Δ Y
    have hrest : 0 ≤ D0⁻¹ * ∑ M ∈ 𝓑, wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0) :=
      mul_nonneg (inv_pos.mpr hD00).le (Finset.sum_nonneg fun M _ => hnn M)
    have g1n : 0 ≤ g1 Y := by simp only [g1]; split_ifs <;> norm_num
    have g2n : 0 ≤ g2 Y := by simp only [g2]; split_ifs <;> norm_num
    by_cases h1 : Real.log (annJ n k p 0) - sD n c ≤ Real.log (flZ (m0 n p) (wt n k p) (Y ∩ Λd))
    swap
    · have : g1 Y = 1 := ite_eq_right h1
      linarith [hq.2]
    by_cases h2 : cntA n p Y ≤ bA n p
    swap
    · have : g2 Y = 1 := ite_eq_right h2
      linarith [hq.2]
    have hZd : D0 ≤ ZZ n k p Y := by
      have h3 : D0 ≤ flZ (m0 n p) (wt n k p) (Y ∩ Λd) := by
        have hf := flZ_pos (m := m0 n p) (wt_pos n k p) (Y ∩ Λd)
        rw [← Real.log_le_log_iff hD00 hf, hD0, Real.log_mul (Real.exp_pos _).ne' hJ0.ne', Real.log_exp]
        linarith
      refine h3.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (matchingsIn_mono_fl Finset.inter_subset_left) fun M _ _ => (wt_pos n k p M).le)
    refine le_trans ?_ (show D0⁻¹ * ∑ M ∈ 𝓑, wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0) ≤ _ by linarith)
    unfold qbad
    rw [div_eq_inv_mul]
    refine mul_le_mul (inv_anti₀ hD00 hZd) ?_ (Finset.sum_nonneg fun M _ => (wt_pos n k p M).le)
      (inv_pos.mpr hD00).le
    have hsub : (matchingsIn (m0 n p) Y).filter (BadT n k p Δ) ⊆ 𝓑 := by
      intro M hM
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hM
      have h5 : cnu (v3ACut n p) M ≤ bA n p := by
        refine le_trans ?_ h2
        exact Finset.card_le_card (Finset.filter_subset_filter _ (mem_matchingsIn_iff.mp h3).1)
      have h5' : (cnu (v3ACut n p) M : ℝ) ≤ bA n p := by exact_mod_cast h5
      refine Finset.mem_filter.mpr ⟨matchingsIn_mono_fl hY h3, ?_, h5'⟩
      rcases h4 with h4 | h4
      · exact h4
      · exact absurd h4 (not_lt.mpr (h5'.trans hbA))
    calc _ = ∑ M ∈ (matchingsIn (m0 n p) Y).filter (BadT n k p Δ), wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun M hM => ?_
          rw [ite_eq_left (mem_matchingsIn_iff.mp (Finset.mem_filter.mp hM).1).1, mul_one]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun M _ _ => hnn M
  have e1 : EI n p g1 ≤ Real.exp (-(v3L n ^ 2)) := by
    refine le_trans (le_of_eq ?_) (Mid.densD S D)
    unfold EI
    have hdis : Disjoint ((Finset.univ : Finset (Fin n)).powersetCard (v3ACut n p)) Λd := by
      rw [Finset.disjoint_left]
      intro W h3 h4
      have h5 := (Finset.mem_powersetCard.mp h3).2
      have h6 := mem_setsOf.mp h4
      simp only [szD, Finset.mem_insert, Finset.mem_singleton] at h6
      have := S.a_nat; omega
    rw [S.labels_union, pe_union hdis]
    rw [← pe_const ((Finset.univ : Finset (Fin n)).powersetCard (v3ACut n p)) (lr p)
      (prodExp (setsOf n (szD n p)) (lr p) (fun Y => if Real.log (annJ n k p 0) - sD n c
        ≤ Real.log (flZ (m0 n p) (wt n k p) Y) then (0 : ℝ) else 1))]
    refine pe_congr fun X hX => pe_congr fun Y hY => ?_
    have h3 : (X ∪ Y) ∩ Λd = Y := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hY]
      have : X ∩ Λd = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hX hdis)
      rw [this, Finset.empty_union]
    simp only [g1, h3]
  have e2 : EI n p g2 ≤ Real.exp (-(v3L n ^ 2)) := S.cntA_tail
  have e3 : EI n p (fun Y => ∑ M ∈ 𝓑, wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0))
      ≤ 4 * (Stot n k p * Real.exp (10 * v3L n * bA n p + 1 - k * Δ ^ 2 / 4)) := by
    unfold EI
    rw [pe_sum]
    refine le_trans (Finset.sum_le_sum fun M hM => ?_) (S.bad_mass (δ := Δ) (J := bA n p) (by positivity) ?_)
    · have hM' := (Finset.mem_filter.mp hM).1
      rw [pe_mul, pe_superset (mem_matchingsIn_iff.mp hM').1]
      refine mul_le_mul_of_nonneg_right (S.wt_le_annT hν ?_) (S.prM_pos M).le
      have := mem_matchingsIn_iff.mp hM'
      exact mem_matchingsIn_iff.mpr ⟨this.1, this.2.1, (this.2.2.trans S.m0_le_mStar').trans (Nat.le_succ _)⟩
    · rw [hΔ, div_le_iff₀ hL]; linarith
  -- the dense mass
  set δ := 1 / v3L n ^ 4 with hδ
  have hL4 : (100 : ℝ) ≤ v3L n ^ 4 := by
    calc (100 : ℝ) ≤ v3L n := by linarith
      _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)
  have hJ := S.annJ_ge (δ := δ) (by positivity) (one_div_le_one_div_of_le (by norm_num) hL4) (by
    rw [hδ, one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
    calc 100 * (v3L n ^ 4) ^ 2 ≤ v3L n * (v3L n ^ 4) ^ 2 := by gcongr; linarith
      _ = v3L n ^ 9 := by ring
      _ ≤ v3L n ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ k := S.k_big)
  have e4 : D0⁻¹ * (4 * (Stot n k p * Real.exp (10 * v3L n * bA n p + 1 - k * Δ ^ 2 / 4)))
      ≤ Real.exp (-(v3L n ^ 2)) := by
    rw [inv_mul_le_iff₀ hD00, hD0]
    have h8 : (8 : ℝ) ≤ Real.exp 3 := by
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h3 _
        _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
    calc 4 * (Stot n k p * Real.exp (10 * v3L n * bA n p + 1 - k * Δ ^ 2 / 4))
        ≤ 4 * (2 * (annJ n k p 0 * Real.exp (28 * v3H p * δ * k))
          * Real.exp (10 * v3L n * bA n p + 1 - k * Δ ^ 2 / 4)) := by gcongr; linarith
      _ = annJ n k p 0 * (8 * (Real.exp (28 * v3H p * δ * k)
          * Real.exp (10 * v3L n * bA n p + 1 - k * Δ ^ 2 / 4))) := by ring
      _ ≤ annJ n k p 0 * (Real.exp 3 * (Real.exp (28 * v3H p * δ * k)
          * Real.exp (10 * v3L n * bA n p + 1 - k * Δ ^ 2 / 4))) := by gcongr
      _ ≤ annJ n k p 0 * (Real.exp (-sD n c) * Real.exp (-(v3L n ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ hJ0.le
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
      _ = _ := by ring
  calc EI n p (qbad n k p Δ) ≤ EI n p (fun Y => g1 Y + g2 Y
        + D0⁻¹ * ∑ M ∈ 𝓑, wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0)) := pe_mono hr hpt
    _ = EI n p g1 + EI n p g2 + D0⁻¹ * EI n p (fun Y => ∑ M ∈ 𝓑, wt n k p M * (if M ⊆ Y then (1 : ℝ) else 0)) := by
        unfold EI; rw [pe_add, pe_add, pe_mul]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left e3 (inv_pos.mpr hD00).le
        linarith

end SZ

end ChiGnpE2E.Corr
