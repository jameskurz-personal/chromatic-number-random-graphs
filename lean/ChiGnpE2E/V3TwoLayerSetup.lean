module

public import ChiGnpE2E.V3TwoLayerHist
import Mathlib.Tactic

/-!
# Two-Layer Setup: Standing Hypotheses and Canonical Rounded Histograms (`V3TwoLayerSetup`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Packages the standing hypotheses of Section 12 of Paper 13 v3 (`V3Reg`), the rounded-histogram
specification of `exists_twoLayerHist_all` (`V3RoundHist`), and one canonical choice of rounded
histogram `v3Hist n k p 𝒮` for every matching `𝒮`, with its ordered colorings `v3HC` and pair
count `v3HF`.
-/

@[expose] public section

namespace ChiGnpE2E

open Finset
open scoped BigOperators Classical

/-- Standing hypotheses of Section 12 on `(n, k, p)`: `n` is large, `H = 1 / q` satisfies
`max(10^100, 100 log L) ≤ H ≤ L / 2`, and `k` lies in the central band. -/
structure V3Reg (n k : ℕ) (p : ℝ) : Prop where
  hL : (10 : ℝ) ^ 110 ≤ v3L n
  hp0 : 0 < p
  hp1 : p ≤ 1 / 2
  hH_lo : max (10 ^ 100 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p
  hH_hi : v3H p ≤ v3L n / 2
  hL_n : 100 * (v3L n) ^ 4 ≤ (n : ℝ)
  hk1 : 1 ≤ k
  hk_band : |(n : ℝ) / (k : ℝ) - v3S0 n p| ≤ (v3L n) ^ (-(1 / 3 : ℝ)) / 2

theorem V3Reg.hL36 {n k : ℕ} {p : ℝ} (h : V3Reg n k p) : (10 : ℝ) ^ 36 ≤ v3L n :=
  le_trans (by norm_num) h.hL

theorem V3Reg.hL6 {n k : ℕ} {p : ℝ} (h : V3Reg n k p) : (10 : ℝ) ^ 6 ≤ v3L n :=
  le_trans (by norm_num) h.hL

theorem V3Reg.hH_lo24 {n k : ℕ} {p : ℝ} (h : V3Reg n k p) :
    max (10 ^ 24 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p :=
  max_le (le_trans (by norm_num) ((le_max_left _ _).trans h.hH_lo)) ((le_max_right _ _).trans h.hH_lo)

theorem V3Reg.hH_lo8 {n k : ℕ} {p : ℝ} (h : V3Reg n k p) :
    max (10 ^ 8 : ℝ) (100 * Real.log (v3L n)) ≤ v3H p :=
  max_le (le_trans (by norm_num) ((le_max_left _ _).trans h.hH_lo)) ((le_max_right _ _).trans h.hH_lo)

/-- Rounded-histogram specification (the conclusion of `exists_twoLayerHist_all`). -/
structure V3RoundHist (n k : ℕ) (p : ℝ) (𝒮 : Finset (Finset (Fin n))) (m : ℕ → ℕ) : Prop where
  supp : ∀ i, m i ≠ 0 → v3TwoLayerILo n k p ≤ i ∧ i ≤ v3ACut n p - 2
  sum_l : ∑ i ∈ Finset.Icc (v3TwoLayerILo n k p) (v3ACut n p - 2), m i = k - 𝒮.card
  sum_v : ∑ i ∈ Finset.Icc (v3TwoLayerILo n k p) (v3ACut n p - 2), i * m i
    = n - (matchingVerts 𝒮).card
  floor : ∀ i ∈ Finset.Icc (v3TwoLayerILo n k p) (v3ACut n p - 2),
    i ≠ Nat.floor ((n : ℝ) / (k : ℝ)) → i ≠ Nat.floor ((n : ℝ) / (k : ℝ)) + 1 →
    m i = Nat.floor (((k - 𝒮.card : ℕ) : ℝ) * v3PiExtrap (v3ACut n p - 2) (v3q p)
      (((n - (matchingVerts 𝒮).card : ℕ) : ℝ) / ((k - 𝒮.card : ℕ) : ℝ)) i)
  c0 : |(m (Nat.floor ((n : ℝ) / (k : ℝ))) : ℝ) - ((k - 𝒮.card : ℕ) : ℝ)
      * v3PiExtrap (v3ACut n p - 2) (v3q p)
        (((n - (matchingVerts 𝒮).card : ℕ) : ℝ) / ((k - 𝒮.card : ℕ) : ℝ))
        (Nat.floor ((n : ℝ) / (k : ℝ)))| ≤ (v3L n) ^ 5
  c1 : |(m (Nat.floor ((n : ℝ) / (k : ℝ)) + 1) : ℝ) - ((k - 𝒮.card : ℕ) : ℝ)
      * v3PiExtrap (v3ACut n p - 2) (v3q p)
        (((n - (matchingVerts 𝒮).card : ℕ) : ℝ) / ((k - 𝒮.card : ℕ) : ℝ))
        (Nat.floor ((n : ℝ) / (k : ℝ)) + 1)| ≤ (v3L n) ^ 5
  env : ∀ i, (m i : ℝ) ≤ upperEnvelopeHist n k p i
  reg : isRegularHist n k p ((v3L n) ^ 3) (fun i => (m i : ℝ))

/-- Canonical rounded histogram `m_𝒮`. -/
noncomputable def v3Hist (n k : ℕ) (p : ℝ) (𝒮 : Finset (Finset (Fin n))) : ℕ → ℕ :=
  if h : ∃ m, V3RoundHist n k p 𝒮 m then h.choose else fun _ => 0

theorem v3Hist_spec {n k : ℕ} {p : ℝ} (hR : V3Reg n k p) {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p)) :
    V3RoundHist n k p 𝒮 (v3Hist n k p 𝒮) := by
  have hex : ∃ m, V3RoundHist n k p 𝒮 m := by
    obtain ⟨m, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      (exists_twoLayerHist_all hR.hL36 hR.hp0 hR.hp1 hR.hH_lo24 hR.hH_hi hR.hL_n hR.hk1
        hR.hk_band).2.2.2.2 𝒮 h𝒮
    exact ⟨m, h1, h2, h3, h4, h5, h6, h7, h8⟩
  unfold v3Hist
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- Ordered colorings of the residual vertex set `[n] \ ⋃ 𝒮` with histogram `v3Hist n k p 𝒮`. -/
noncomputable def v3HC (n k : ℕ) (p : ℝ) (𝒮 : Finset (Finset (Fin n))) :
    Finset (Fin (k - 𝒮.card) → Finset (Fin n)) :=
  histColorings (Finset.univ \ matchingVerts 𝒮) (k - 𝒮.card)
    (Finset.Icc (v3TwoLayerILo n k p) (v3ACut n p - 2)) (v3Hist n k p 𝒮)

/-- Number `F_𝒮` of internal pairs of the residual partition with histogram `v3Hist n k p 𝒮`. -/
noncomputable def v3HF (n k : ℕ) (p : ℝ) (𝒮 : Finset (Finset (Fin n))) : ℕ :=
  histPairCount (v3ACut n p) (v3Hist n k p 𝒮)

theorem v3HF_bounds {n k : ℕ} {p : ℝ} (hR : V3Reg n k p) {𝒮₁ 𝒮₂ : Finset (Finset (Fin n))}
    (h₁ : 𝒮₁ ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p))
    (h₂ : 𝒮₂ ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p)) :
    ((n : ℝ) * v3S0 n p / 4 ≤ (v3HF n k p 𝒮₁ : ℝ) ∧ (v3HF n k p 𝒮₁ : ℝ) ≤ (n : ℝ) * v3S0 n p) ∧
    |(v3HF n k p 𝒮₁ : ℝ) - (v3HF n k p 𝒮₂ : ℝ)|
      ≤ 2 * (v3L n) ^ 16 * (v3TwoLayerMCap n p : ℝ) + 2 * (v3L n) ^ 10 := by
  have s₁ := v3Hist_spec hR h₁
  have s₂ := v3Hist_spec hR h₂
  exact twoLayerHist_pairCount_bounds hR.hL36 hR.hp0 hR.hp1 hR.hH_lo24 hR.hH_hi hR.hL_n hR.hk1
    hR.hk_band h₁ h₂ ⟨s₁.supp, s₁.sum_l, s₁.sum_v, s₁.floor, s₁.c0, s₁.c1⟩
    ⟨s₂.supp, s₂.sum_l, s₂.sum_v, s₂.floor, s₂.c0, s₂.c1⟩

theorem v3HF_eq_sum {n k : ℕ} {p : ℝ} (hR : V3Reg n k p) {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p)) :
    v3HF n k p 𝒮 = ∑ t ∈ Finset.Icc (v3TwoLayerILo n k p) (v3ACut n p - 2),
      v3Hist n k p 𝒮 t * t.choose 2 := by
  have s := v3Hist_spec hR h𝒮
  unfold v3HF histPairCount
  symm
  have hb := (exists_twoLayerHist_all hR.hL36 hR.hp0 hR.hp1 hR.hH_lo24 hR.hH_hi hR.hL_n hR.hk1
        hR.hk_band).2.1
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    have := (Finset.mem_Icc.mp hi).2
    exact Finset.mem_range.mpr (by omega)
  · intro i _ hi
    have h0 : v3Hist n k p 𝒮 i = 0 := by
      by_contra hne
      exact hi (Finset.mem_Icc.mpr (s.supp i hne))
    rw [h0, zero_mul]

/-- Weight ratio `c_𝒮 = w_𝒮 / φ_𝒮` in product form:
`w_𝒮 ≤ exp(60 L √(H L)) · |HC_𝒮| / l_𝒮! · exp(-q F_𝒮)`, with `HC_𝒮` nonempty. -/
theorem v3HC_weight_le {n k : ℕ} {p : ℝ} (hR : V3Reg n k p) {𝒮 : Finset (Finset (Fin n))}
    (h𝒮 : 𝒮 ∈ allTwoLayerMatchings n (v3ACut n p) (v3TwoLayerMCap n p)) :
    0 < (v3HC n k p 𝒮).card ∧
    matchingWeight n k (v3ACut n p) (v3q p) 𝒮
      ≤ Real.exp (60 * v3L n * Real.sqrt (v3H p * v3L n))
        * (((v3HC n k p 𝒮).card : ℝ) / ((k - 𝒮.card).factorial : ℝ)
          * Real.exp (-v3q p * (v3HF n k p 𝒮 : ℝ))) := by
  have s := v3Hist_spec hR h𝒮
  have h := twoLayerC_le hR.hL36 hR.hp0 hR.hp1 hR.hH_lo24 hR.hH_hi hR.hL_n hR.hk1 hR.hk_band h𝒮
    ⟨s.supp, s.sum_l, s.sum_v, s.floor, s.c0, s.c1⟩
  have hphi : twoLayerPhi p (Finset.univ \ matchingVerts 𝒮) (k - 𝒮.card)
      (Finset.Icc (v3TwoLayerILo n k p) (v3ACut n p - 2)) (v3Hist n k p 𝒮)
      = ((v3HC n k p 𝒮).card : ℝ) / ((k - 𝒮.card).factorial : ℝ)
          * Real.exp (-v3q p * (v3HF n k p 𝒮 : ℝ)) := by
    rw [v3HF_eq_sum hR h𝒮]; rfl
  have hpos : 0 < twoLayerPhi p (Finset.univ \ matchingVerts 𝒮) (k - 𝒮.card)
      (Finset.Icc (v3TwoLayerILo n k p) (v3ACut n p - 2)) (v3Hist n k p 𝒮) := h.1
  have hle := (div_le_iff₀ hpos).mp h.2
  rw [hphi] at hpos hle
  refine ⟨?_, hle⟩
  by_contra h0
  have h0' : (v3HC n k p 𝒮).card = 0 := by omega
  rw [h0'] at hpos
  simp at hpos

/-- `log ℜ_k(G)` at the canonical two-layer parameters. -/
noncomputable def v3LogR (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  Real.log (v3Rk n k (v3ACut n p) (v3TwoLayerMCap n p) (v3q p) G)

/-- `E_{G(n, p)}[log ℜ_k]`. -/
noncomputable def v3MeanLogR (n k : ℕ) (p : ℝ) : ℝ :=
  gnpExp n p (v3LogR n k p)

end ChiGnpE2E
