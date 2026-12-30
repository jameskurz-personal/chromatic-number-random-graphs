module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Gaussian Fluctuations, Width Exponents, and Crowding of `χ(G(n, p))` and `χ(G(n, m))` (Theorems 1.7--1.12 and Corollaries 1.17--1.18): Palomar Challenge

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Standalone Mathlib-only challenge specification for the 29 intermediate-to-dense and corollary
declarations of `ChiGnpE2E` on native `SimpleGraph (Fin n)`, `SimpleGraph.chromaticNumber`, and
`equitableChromaticNumber`: Theorem 1.7(a)--(c) (including attainment of both width exponents and
the natural-density-one Gaussian law at `A' = 52`), Theorem 1.8 (`χ_eq` two-point concentration
for `p ≤ C / ln n`), Theorems 1.9--1.12 for `G(n, p)` and `G(n, ⌊p N⌋)` on the strip
`4 + A' ln ln n / ln n ≤ p ln n`, `p ≤ 1 - e^{-1/6}`, `A' > 52` (Theorem 1.9 for `G(n, p)`, as
in the paper), and Corollaries 1.17--1.18 (declared under their earlier names
`main_cor_1_13_all_sequences_up_to_4` and `main_cor_1_14_ordinary_vs_equitable`).

Companion sparse-to-first-window declarations (Theorems 1.1--1.6(c), including the `A = 17`
cutoff) are specified in `PalomarChallengeSparse.lean` / `PalomarSolutionSparse.lean`.
-/

@[expose] public section

namespace PalomarChiGnpE2E

open scoped BigOperators Classical
open Filter Topology MeasureTheory

noncomputable def gnpWeight (n : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ := p ^ G.edgeFinset.card * (1 - p) ^ (n.choose 2 - G.edgeFinset.card)
noncomputable def gnpProb (n : ℕ) (p : ℝ) (E : SimpleGraph (Fin n) → Prop) : ℝ := ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter E, gnpWeight n p G
noncomputable def gnpExp (n : ℕ) (p : ℝ) (f : SimpleGraph (Fin n) → ℝ) : ℝ := ∑ G : SimpleGraph (Fin n), gnpWeight n p G * f G
noncomputable def graphsWithEdges (n m : ℕ) : Finset (SimpleGraph (Fin n)) := (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => G.edgeFinset.card = m)
noncomputable def gnmExp (n m : ℕ) (f : SimpleGraph (Fin n) → ℝ) : ℝ := (∑ G ∈ graphsWithEdges n m, f G) / ((n.choose 2).choose m : ℝ)
noncomputable def gnmProb (n m : ℕ) (E : SimpleGraph (Fin n) → Prop) : ℝ := (((graphsWithEdges n m).filter E).card : ℝ) / ((n.choose 2).choose m : ℝ)
def isIndepSet {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
def colorClassFinset {n k : ℕ} (σ : Fin n → Fin k) (c : Fin k) : Finset (Fin n) := Finset.univ.filter (fun v => σ v = c)
def isProperMap {n k : ℕ} (G : SimpleGraph (Fin n)) (σ : Fin n → Fin k) : Prop := ∀ u v, G.Adj u v → σ u ≠ σ v
noncomputable def coloringSubsetCount {n k : ℕ} (A : Finset (Fin n → Fin k)) (G : SimpleGraph (Fin n)) : ℕ := (A.filter (isProperMap G)).card
noncomputable def M_ceil (n : ℕ) (p ω : ℝ) : ℕ := Nat.ceil (max 0 (p * (n.choose 2 : ℝ) - ω * Real.sqrt (p * (1 - p) * (n.choose 2 : ℝ))))
def isEquitableProfile {n k : ℕ} (σ : Fin n → Fin k) : Prop := ∀ c : Fin k, (colorClassFinset σ c).card = n / k ∨ (colorClassFinset σ c).card = n / k + 1
noncomputable def equitableColorings (n k : ℕ) : Finset (Fin n → Fin k) := (Finset.univ : Finset _).filter isEquitableProfile
def isEquitablyColorable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop := ∃ σ : Fin n → Fin k, isProperMap G σ ∧ isEquitableProfile σ
noncomputable def equitableChromaticNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ∞ := ⨅ (k : ℕ) (_ : 1 ≤ k) (_ : isEquitablyColorable G k), (k : ℕ∞)
noncomputable def equitableColoringCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ := coloringSubsetCount (equitableColorings n k) G
noncomputable def Z_eq_gnm (n m k : ℕ) : ℝ := gnmExp n m (fun G => (equitableColoringCount G k : ℝ) / k.factorial)
noncomputable def K_eq_gnm (n m : ℕ) (η : ℝ) : ℕ := if h : ∃ k : ℕ, 1 ≤ k ∧ η ≤ Z_eq_gnm n m k then Nat.find h else n
noncomputable def stdNormalPDF (x : ℝ) : ℝ := (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2) / 2)
noncomputable def stdNormalCDF (t : ℝ) : ℝ := ∫ x in Set.Iic t, stdNormalPDF x

/-! ### Parameters of Theorems 1.7--1.8 and Corollaries 1.17--1.18 -/

/-- `H = 1 / (-ln (1 - p))`. -/
noncomputable def invLogH (p : ℝ) : ℝ := 1 / (-Real.log (1 - p))
/-- `μ_j`: the expected number of independent sets of size `j` in `G(n, p)`. -/
noncomputable def muIndep (n : ℕ) (p : ℝ) (j : ℕ) : ℝ := (n.choose j : ℝ) * (1 - p) ^ (j.choose 2)
/-- `α₊ = max {j : μ_j ≥ 1 / ln ln n}`. -/
noncomputable def alphaCut (n : ℕ) (p : ℝ) : ℕ := ((Finset.range (n + 1)).filter (fun j => 1 / Real.log (Real.log (n : ℝ)) ≤ muIndep n p j)).sup id
/-- The saddle class size `s₀`: the root in `(0, n)` of `s = 2 H ln (n / s)`. -/
noncomputable def saddleS (n : ℕ) (p : ℝ) : ℝ :=
  if h : 2 ≤ n ∧ 0 < invLogH p ∧ ∃ s : ℝ, 0 < s ∧ s < (n : ℝ) ∧ s = 2 * invLogH p * Real.log ((n : ℝ) / s) then h.2.2.choose else 1
/-- `D = s₀ ln (n / s₀)`: the first-order gain in `ln E[Z]` from one extra colour. -/
noncomputable def gainD (n : ℕ) (p : ℝ) : ℝ := saddleS n p * Real.log ((n : ℝ) / saddleS n p)
/-- `T_j`: the number of classes of size `j` in a typical first-moment colouring. -/
noncomputable def demandT (n : ℕ) (p : ℝ) (j : ℕ) : ℝ := (n : ℝ) / (saddleS n p * Real.sqrt (2 * Real.pi * invLogH p)) * Real.exp (-((j : ℝ) - saddleS n p) ^ 2 / 2 * (1 / invLogH p + 1 / saddleS n p))
/-- `ρ = T_{α₊} / μ_{α₊}`. -/
noncomputable def rhoRatio (n : ℕ) (p : ℝ) : ℝ := demandT n p (alphaCut n p) / muIndep n p (alphaCut n p)
/-- The width `σ_n = √μ ln (1 + ρ) / D` of Theorem 1.6. -/
noncomputable def sigmaOne (n : ℕ) (p : ℝ) : ℝ := Real.sqrt (muIndep n p (alphaCut n p)) * Real.log (1 + rhoRatio n p) / gainD n p
/-- The two-layer width `σ_tot` of Theorem 1.7. -/
noncomputable def sigmaTot (n : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt (muIndep n p (alphaCut n p) * (Real.log (1 + demandT n p (alphaCut n p) / muIndep n p (alphaCut n p))) ^ 2
    + muIndep n p (alphaCut n p - 1) * (Real.log (1 + demandT n p (alphaCut n p - 1) / muIndep n p (alphaCut n p - 1))) ^ 2) / gainD n p
/-- The first window `p = (2 + A ln ln n / ln n) / ln n`. -/
noncomputable def critP (A : ℝ) (n : ℕ) : ℝ := (2 + A * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) / Real.log (n : ℝ)
/-- The second window `p = (4 + A' ln ln n / ln n) / ln n`, with varying and with fixed `A'`. -/
noncomputable def critFourSeq (A' : ℕ → ℝ) (n : ℕ) : ℝ := (4 + A' n * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) / Real.log (n : ℝ)
noncomputable def critFour (A' : ℝ) (n : ℕ) : ℝ := critFourSeq (fun _ => A') n
/-- Extended width `σ_ext`: `0` when `p n * ln n < 1` and `sigmaOne n (p n)` otherwise. -/
noncomputable def sigmaExt (p : ℕ → ℝ) (n : ℕ) : ℝ := if p n * Real.log (n : ℝ) < 1 then 0 else sigmaOne n (p n)

/-! #### Theorem 1.7(a): the Gaussian law, for every `n` above the window at `4 / ln n` -/

theorem main_thm_1_7a_gaussian_law (p : ℕ → ℝ) (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ)) (hp_hi : Tendsto (fun n : ℕ => p n * Real.log (Real.log (n : ℝ))) atTop (nhds 0)) :
   ∃ z : ℕ → ℝ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → Tendsto (fun j => sigmaTot (φ j) (p (φ j))) atTop atTop → ∀ x : ℝ, Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
     (G.chromaticNumber.toNat : ℝ) ≤ z (φ j) + x * sigmaTot (φ j) (p (φ j)))) atTop (nhds (stdNormalCDF x)) ∧
    Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G => (G.chromaticNumber.toNat : ℝ) ≤ z (φ j) + x * sigmaTot (φ j) (p (φ j))))
     atTop (nhds (stdNormalCDF x)) := by sorry

theorem main_thm_1_7a_width_bounds (p : ℕ → ℝ) (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ)) (hp_hi : Tendsto (fun n : ℕ => p n * Real.log (Real.log (n : ℝ))) atTop (nhds 0)) :
   ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ᶠ n : ℕ in atTop, sigmaTot n (p n) ≤ C₀ * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-invLogH (p n))
     / (invLogH (p n) ^ (7 / 4 : ℝ) * Real.log (n : ℝ) ^ (5 / 2 : ℝ)) ∧ (invLogH (p n) * Real.log (n : ℝ) ^ (1 / 2 : ℝ)
      ≤ (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-2 * invLogH (p n)) → c₀ * (n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-invLogH (p n))
      / (invLogH (p n) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) ^ (9 / 4 : ℝ)) ≤ sigmaTot n (p n)) := by sorry

theorem main_thm_1_7a_every_n {A' : ℝ} (hA : 52 < A') (p : ℕ → ℝ) (hp_strip : ∀ᶠ n : ℕ in atTop, 4 + A' * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ p n * Real.log (n : ℝ))
   (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ)) (hp_hi : Tendsto (fun n : ℕ => p n * Real.log (Real.log (n : ℝ))) atTop (nhds 0)) :
   Tendsto (fun n : ℕ => sigmaTot n (p n)) atTop atTop ∧ ∃ z : ℕ → ℝ, (∀ x : ℝ, Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
     (G.chromaticNumber.toNat : ℝ) ≤ z n + x * sigmaTot n (p n))) atTop (nhds (stdNormalCDF x))) ∧
    (∀ x : ℝ, Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G => (G.chromaticNumber.toNat : ℝ) ≤ z n + x * sigmaTot n (p n)))
     atTop (nhds (stdNormalCDF x))) ∧ (∀ ℓ : ℕ → ℝ, Tendsto (fun n : ℕ => ℓ n / sigmaTot n (p n)) atTop (nhds 0) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
      gnpProb n (p n) (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧ (G.chromaticNumber.toNat : ℝ) ≤ y + ℓ n) ≤ ε ∧ gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
       y ≤ (G.chromaticNumber.toNat : ℝ) ∧ (G.chromaticNumber.toNat : ℝ) ≤ y + ℓ n) ≤ ε) := by sorry

/-! #### Theorem 1.7(b): the second critical window, exact cutoff `A' = 52` -/

theorem main_thm_1_7b_limit_laws (A' : ℕ → ℝ) (hA' : ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, |A' n| ≤ B) : ∃ z : ℕ → ℝ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
    (Tendsto (fun j => sigmaTot (φ j) (critFourSeq A' (φ j))) atTop (nhds 0) → Tendsto (fun j => gnpProb (φ j) (critFourSeq A' (φ j)) (fun G =>
      G.chromaticNumber = ((Nat.floor (z (φ j) + 1 / 2) : ℕ) : ℕ∞) ∨ G.chromaticNumber = ((Nat.floor (z (φ j) + 1 / 2) + 1 : ℕ) : ℕ∞))) atTop (nhds 1) ∧
     Tendsto (fun j => gnmProb (φ j) (Nat.floor (critFourSeq A' (φ j) * ((φ j).choose 2 : ℝ))) (fun G => G.chromaticNumber = ((Nat.floor (z (φ j) + 1 / 2) : ℕ) : ℕ∞) ∨
      G.chromaticNumber = ((Nat.floor (z (φ j) + 1 / 2) + 1 : ℕ) : ℕ∞))) atTop (nhds 1)) ∧ (∀ t u : ℝ, 0 < t →
     Tendsto (fun j => sigmaTot (φ j) (critFourSeq A' (φ j))) atTop (nhds t) → Tendsto (fun j => Int.fract (z (φ j))) atTop (nhds u) → ∀ i : ℤ,
     Tendsto (fun j => gnpProb (φ j) (critFourSeq A' (φ j)) (fun G => (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
      (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x)) ∧ Tendsto (fun j => gnmProb (φ j) (Nat.floor (critFourSeq A' (φ j) * ((φ j).choose 2 : ℝ)))
      (fun G => (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x))) ∧
    (Tendsto (fun j => sigmaTot (φ j) (critFourSeq A' (φ j))) atTop atTop → ∀ x : ℝ, Tendsto (fun j => gnpProb (φ j) (critFourSeq A' (φ j)) (fun G =>
      (G.chromaticNumber.toNat : ℝ) ≤ z (φ j) + x * sigmaTot (φ j) (critFourSeq A' (φ j)))) atTop (nhds (stdNormalCDF x)) ∧
     Tendsto (fun j => gnmProb (φ j) (Nat.floor (critFourSeq A' (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
      (G.chromaticNumber.toNat : ℝ) ≤ z (φ j) + x * sigmaTot (φ j) (critFourSeq A' (φ j)))) atTop (nhds (stdNormalCDF x))) := by sorry

theorem main_thm_1_7b_width_at_52 :
   let r : ℝ := Real.sqrt (16 * Real.exp (3 / 2 : ℝ) / Real.pi)
   let t : ℝ := Real.sqrt (2 * r)
   (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, t - ε ≤ sigmaTot n (critFour 52 n)) ∧ (∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun j => muIndep (φ j) (critFour 52 (φ j)) (alphaCut (φ j) (critFour 52 (φ j))) / Real.log (φ j : ℝ) ^ (4 : ℝ)) atTop (nhds r) ∧
    Tendsto (fun j => sigmaTot (φ j) (critFour 52 (φ j))) atTop (nhds t)) ∧ ((3.0911 : ℝ) < t ∧ t < 3.0912) ∧ ((4.7775 : ℝ) < r ∧ r < 4.7776) := by sorry

theorem main_thm_1_7b_width_above_52 {A' : ℝ} (hA : 52 < A') : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * Real.log (n : ℝ) ^ ((A' - 52) / 16 : ℝ) ≤ sigmaTot n (critFour A' n) := by sorry

theorem main_thm_1_7b_cutoff_52 (A' : ℝ) : (A' < 52 → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ k : ℕ → ℕ, Tendsto (fun j => gnpProb (φ j) (critFour A' (φ j)) (fun G =>
     G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞))) atTop (nhds 1) ∧
    Tendsto (fun j => gnmProb (φ j) (Nat.floor (critFour A' (φ j) * ((φ j).choose 2 : ℝ)))
     (fun G => G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞))) atTop (nhds 1)) ∧
   (A' = 52 → ∀ ℓ : ℕ, ∃ c : ℝ, c < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, gnpProb n (critFour A' n) (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧
     (G.chromaticNumber.toNat : ℝ) ≤ y + (ℓ : ℝ)) ≤ c ∧ gnmProb n (Nat.floor (critFour A' n * (n.choose 2 : ℝ))) (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧
     (G.chromaticNumber.toNat : ℝ) ≤ y + (ℓ : ℝ)) ≤ c) ∧ (52 < A' → ∃ z : ℕ → ℝ, ∀ x : ℝ, Tendsto (fun n : ℕ => gnpProb n (critFour A' n) (fun G =>
     (G.chromaticNumber.toNat : ℝ) ≤ z n + x * sigmaTot n (critFour A' n))) atTop (nhds (stdNormalCDF x)) ∧
    Tendsto (fun n : ℕ => gnmProb n (Nat.floor (critFour A' n * (n.choose 2 : ℝ))) (fun G => (G.chromaticNumber.toNat : ℝ) ≤ z n + x * sigmaTot n (critFour A' n)))
     atTop (nhds (stdNormalCDF x))) := by sorry

/-! #### Theorem 1.7(c): anti-concentration on `[(4 + ε) / ln N, 1 / 2]` without a second moment -/

theorem main_thm_1_7c_anticonc_gnp {ε β : ℝ} (hε : 0 < ε) (hβ0 : 0 < β) (_hβ_half : β < 1 / 2) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ p : ℝ, (4 + ε) / Real.log (N : ℝ) ≤ p → p ≤ 1 / 2 → ∃ n : ℕ,
      (N : ℝ) / (Real.log (N : ℝ)) ^ 7 ≤ (n : ℝ) ∧ n ≤ N ∧ ∀ s : ℕ, gnpProb n p (fun G => (s : ℕ∞) ≤ G.chromaticNumber ∧
       G.chromaticNumber ≤ ((s + ⌊(n : ℝ) ^ (1 / 4 - 1 / ((-Real.log (1 - p)) * Real.log (N : ℝ)) - ε)⌋₊ : ℕ) : ℕ∞)) < 1 / 2 + β := by sorry

theorem main_thm_1_7c_anticonc_gnm {ε β : ℝ} (hε : 0 < ε) (hβ0 : 0 < β) (_hβ_half : β < 1 / 2) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ p : ℝ, (4 + ε) / Real.log (N : ℝ) ≤ p → p ≤ 1 / 2 → ∃ n : ℕ,
      (N : ℝ) / (Real.log (N : ℝ)) ^ 7 ≤ (n : ℝ) ∧ n ≤ N ∧ ∀ s : ℕ, gnmProb n ⌊p * (n.choose 2 : ℝ)⌋₊ (fun G => (s : ℕ∞) ≤ G.chromaticNumber ∧
       G.chromaticNumber ≤ ((s + ⌊(n : ℝ) ^ (1 / 4 - 1 / ((-Real.log (1 - p)) * Real.log (N : ℝ)) - ε)⌋₊ : ℕ) : ℕ∞)) < 1 / 2 + β := by sorry

/-! #### Theorem 1.8: `χ_eq` keeps two-point concentration for `p ≤ C / ln n`, any fixed `C` -/

theorem main_thm_1_8_equitable_common_center {C : ℝ} (hC0 : 0 < C) (p ω : ℕ → ℝ) (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
   (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ C / Real.log (n : ℝ)) (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
   (hω_sqrtp : ∀ᶠ n : ℕ in atTop, ω n * Real.sqrt (p n) ≤ 1 / 100) : Tendsto (fun n : ℕ =>
     let K_eq := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
     gnpProb n (p n) (fun G => equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞))) atTop (nhds 1) ∧ Tendsto (fun n : ℕ =>
     let K_eq := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
     let m := Nat.floor (p n * (n.choose 2 : ℝ))
     gnmProb n m (fun G => equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞))) atTop (nhds 1) := by sorry

theorem main_thm_1_8_equitable_gnm {C : ℝ} (hC0 : 0 < C) (m : ℕ → ℕ) (ω : ℕ → ℝ) (hm_le : ∀ᶠ n : ℕ in atTop, m n ≤ n.choose 2)
   (hm_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ (m n : ℝ) / (n.choose 2 : ℝ))
   (hm_hi : ∀ᶠ n : ℕ in atTop, (m n : ℝ) / (n.choose 2 : ℝ) ≤ C / Real.log (n : ℝ)) (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
   (hω_sqrtp : ∀ᶠ n : ℕ in atTop, ω n * Real.sqrt ((m n : ℝ) / (n.choose 2 : ℝ)) ≤ 1 / 100) : Tendsto (fun n : ℕ =>
     let K_eq := K_eq_gnm n (m n) (1 / ω n)
     gnmProb n (m n) (fun G => equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞))) atTop (nhds 1) := by sorry

/-! ### Parameters of Theorems 1.9-1.12 -/

/-- `q = -ln (1 - p)`. -/
noncomputable def rateQ (p : ℝ) : ℝ := -Real.log (1 - p)
/-- The weight `ν^i e^{-q C(i,2)} / i!` of a class of size `i`. -/
noncomputable def classWeight (ν q : ℝ) (i : ℕ) : ℝ := ν ^ i / (i.factorial : ℝ) * Real.exp (-q * ((i.choose 2 : ℕ) : ℝ))
/-- The normaliser over the nonempty sizes `1, …, A`. -/
noncomputable def classZ (A : ℕ) (ν q : ℝ) : ℝ := ∑ i ∈ Finset.Icc 1 A, classWeight ν q i
/-- `S(v, j)` for real `j`: the saddle-point upper bound for the logarithm of the expected number of proper partitions of
`v` vertices into `j` nonempty classes of size at most `A`. The infimum over the tilt `ν = e^τ` is the saddle point. -/
noncomputable def saddlePot (A : ℕ) (q : ℝ) (v : ℕ) (j : ℝ) : ℝ :=
  Real.log (v.factorial : ℝ) - Real.log (Real.Gamma (j + 1)) + ⨅ ν : Set.Ioi (0 : ℝ), (j * Real.log (classZ A ν q) - v * Real.log ν)
/-- The candidate labels: all vertex sets of size `a`, `a - 1` or `a - 2`. -/
noncomputable def labelSets (n a : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powersetCard a ∪ Finset.univ.powersetCard (a - 1) ∪ Finset.univ.powersetCard (a - 2)
/-- Sets of at most `m` pairwise disjoint members of `F`. -/
noncomputable def matchings {n : ℕ} (m : ℕ) (F : Finset (Finset (Fin n))) : Finset (Finset (Finset (Fin n))) :=
  F.powerset.filter (fun M => (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧ M.card ≤ m)
/-- The vertices covered by a matching. -/
noncomputable def covered {n : ℕ} (M : Finset (Finset (Fin n))) : Finset (Fin n) := M.biUnion id
/-- `𝔉_z(G)` for real `z`: the logarithm of the sum of `exp S(n - |⋃ M|, z - |M|)` (sizes at most `α₊ - 3`) over all matchings
`M` of at most `n / (s₀ H⁴)` disjoint independent sets of `G` of the sizes `α₊`, `α₊ - 1`, `α₊ - 2`. -/
noncomputable def matchingSum (n : ℕ) (p z : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  Real.log (∑ M ∈ matchings ⌊(n : ℝ) / (saddleS n p * invLogH p ^ 4)⌋₊ ((labelSets n (alphaCut n p)).filter (isIndepSet G)),
    Real.exp (saddlePot (alphaCut n p - 3) (rateQ p) (n - (covered M).card) (z - M.card)))
/-- The phase `x_n = ln μ_{α₊} / ln n`. -/
noncomputable def phase (n : ℕ) (p : ℝ) : ℝ := Real.log (muIndep n p (alphaCut n p)) / Real.log (n : ℝ)
/-- `ϖ_n = ½ max(min(x_n, 2 - 2 h_n - x_n), 1 - 2 h_n - x_n)` with `h_n = 2 H / ln n`. -/
noncomputable def widthExp (n : ℕ) (p : ℝ) : ℝ :=
  max (min (Real.log (muIndep n p (alphaCut n p)) / Real.log (n : ℝ))
      (2 - 2 * (2 * invLogH p / Real.log (n : ℝ)) - Real.log (muIndep n p (alphaCut n p)) / Real.log (n : ℝ)))
    (1 - 2 * (2 * invLogH p / Real.log (n : ℝ)) - Real.log (muIndep n p (alphaCut n p)) / Real.log (n : ℝ)) / 2
/-- The tilt with mean `s` on the sizes `1, …, A`. -/
noncomputable def meanTilt (A : ℕ) (q s : ℝ) : ℝ :=
  if h : ∃ ν : ℝ, 0 < ν ∧ ∑ i ∈ Finset.Icc 1 A, (i : ℝ) * classWeight ν q i = s * ∑ i ∈ Finset.Icc 1 A, classWeight ν q i then h.choose else 1
/-- `π̂_u`: the law on `1, …, α₊ - 1` with mean `n / z` and weights `∝ ν^i e^{-q C(i,2)} / i!`, extrapolated to `u = α₊`. -/
noncomputable def piHat (n : ℕ) (p z : ℝ) (u : ℕ) : ℝ :=
  classWeight (meanTilt (alphaCut n p - 1) (rateQ p) ((n : ℝ) / z)) (rateQ p) u
    / ∑ i ∈ Finset.Icc 1 (alphaCut n p - 1), classWeight (meanTilt (alphaCut n p - 1) (rateQ p) ((n : ℝ) / z)) (rateQ p) i
/-- The discrete scale `σ̂` of Theorem 1.11(c) at the centre `z`. -/
noncomputable def sigmaHat (n : ℕ) (p z : ℝ) : ℝ :=
  Real.sqrt (∑ u ∈ {alphaCut n p, alphaCut n p - 1}, muIndep n p u * Real.log (1 + z * piHat n p z u / muIndep n p u) ^ 2) / gainD n p
/-- The density range: `4 + A' ln ln n / ln n ≤ p ln n` and `p ≤ 1 - e^{-1/6}`, for large `n`. -/
def InStrip (A' : ℝ) (p : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, 4 + A' * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ p n * Real.log (n : ℝ) ∧ p n ≤ 1 - Real.exp (-1 / 6)
/-- `(χ - z) / σ → N(0, 1)` in distribution along `φ`, in `G(n, p)` and in `G(n, ⌊p N⌋)`. -/
def NormalLimit (p : ℕ → ℝ) (φ : ℕ → ℕ) (z σ : ℕ → ℝ) : Prop :=
  ∀ x : ℝ,
    Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G => (G.chromaticNumber.toNat : ℝ) ≤ z (φ j) + x * σ (φ j))) atTop (nhds (stdNormalCDF x)) ∧
    Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G => (G.chromaticNumber.toNat : ℝ) ≤ z (φ j) + x * σ (φ j)))
      atTop (nhds (stdNormalCDF x))
/-- `z_n` is the unique zero of `z ↦ E_p[𝔉_z]` in the band `|n / z - s₀| ≤ 3000 ln ln n / ln n`, for large `n` with `p ≥ c / ln ln n`. -/
def IsCentre (p z : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, c / Real.log (Real.log (n : ℝ)) ≤ p n →
    0 < z n ∧ |(n : ℝ) / z n - saddleS n (p n)| ≤ 3000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ∧
    gnpExp n (p n) (matchingSum n (p n) (z n)) = 0 ∧
    ∀ y : ℝ, 0 < y → |(n : ℝ) / y - saddleS n (p n)| ≤ 3000 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) →
      gnpExp n (p n) (matchingSum n (p n) y) = 0 → y = z n
/-- `P(|χ - z_n| > n^{ϖ_n + ε}) → 0` for every `ε > 0`, in both models. -/
def WidthUpper (p z : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => gnpProb n (p n) (fun G => (n : ℝ) ^ (widthExp n (p n) + ε) < |(G.chromaticNumber.toNat : ℝ) - z n|)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
      (n : ℝ) ^ (widthExp n (p n) + ε) < |(G.chromaticNumber.toNat : ℝ) - z n|)) atTop (nhds 0)
/-- `T = n e^{-2H} / (H^{3/2} ln n)`, the order of the demand for classes of size `α₊`. -/
noncomputable def demandScale (n : ℕ) (p : ℝ) : ℝ := (n : ℝ) * Real.exp (-2 * invLogH p) / (Real.log (n : ℝ) * (invLogH p) ^ (3 / 2 : ℝ))
/-- The packing parameter `P = T u² / n`. -/
noncomputable def packP (n : ℕ) (p : ℝ) (u : ℕ) : ℝ := demandScale n p * (u : ℝ) ^ 2 / (n : ℝ)
/-- The window (15) along `φ` with `u ∈ {α₊, α₊ - 1}` and `h_P = ln P / P`: `P → ∞`, `μ_u / (T h_P) → ∞`, `μ_u √h_P / T → 0`. -/
def CrowdWindow (p : ℕ → ℝ) (φ u : ℕ → ℕ) : Prop :=
  (∀ j, u j = alphaCut (φ j) (p (φ j)) ∨ u j = alphaCut (φ j) (p (φ j)) - 1) ∧
  Tendsto (fun j => packP (φ j) (p (φ j)) (u j)) atTop atTop ∧
  Tendsto (fun j => muIndep (φ j) (p (φ j)) (u j) / (demandScale (φ j) (p (φ j))
    * (Real.log (packP (φ j) (p (φ j)) (u j)) / packP (φ j) (p (φ j)) (u j)))) atTop atTop ∧
  Tendsto (fun j => muIndep (φ j) (p (φ j)) (u j) * Real.sqrt (Real.log (packP (φ j) (p (φ j)) (u j)) / packP (φ j) (p (φ j)) (u j))
    / demandScale (φ j) (p (φ j))) atTop (nhds 0)
/-- `(𝔉_{z_n} - E_p 𝔉_{z_n}) / (D σ_tot) → 0` and `(χ - z_n) / σ_tot → 0` in probability along `φ`, in both models; `E_p` is always the
mean in `G(n, p)`. -/
def Collapse (p : ℕ → ℝ) (φ : ℕ → ℕ) (z : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    (Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G => η * (gainD (φ j) (p (φ j)) * sigmaTot (φ j) (p (φ j)))
        < |matchingSum (φ j) (p (φ j)) (z (φ j)) G - gnpExp (φ j) (p (φ j)) (matchingSum (φ j) (p (φ j)) (z (φ j)))|)) atTop (nhds 0) ∧
      Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G => η * (gainD (φ j) (p (φ j)) * sigmaTot (φ j) (p (φ j)))
        < |matchingSum (φ j) (p (φ j)) (z (φ j)) G - gnpExp (φ j) (p (φ j)) (matchingSum (φ j) (p (φ j)) (z (φ j)))|)) atTop (nhds 0)) ∧
    (Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G => η * sigmaTot (φ j) (p (φ j)) < |(G.chromaticNumber.toNat : ℝ) - z (φ j)|)) atTop (nhds 0) ∧
      Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
        η * sigmaTot (φ j) (p (φ j)) < |(G.chromaticNumber.toNat : ℝ) - z (φ j)|)) atTop (nhds 0))

/-! ### Flagship Theorems, Part III: v4.0 (13 Declarations: Theorems 1.9-1.12) -/

/-! #### Theorem 1.9: comparison of `χ` with the root of a matching sum -/

/-- **Theorem 1.9 (comparison with a matching sum).** Uniformly over `c / log log n ≤ p ≤ 1 - e^{-1/6}` and over
all integers `k` in the band, both exceptional events have probability at most `ε`, and the two inequalities (9)
hold up to `ε`. -/
theorem main_thm_1_9_comparison (c K₀ ε : ℝ) (hc : 0 < c) (hK₀ : 0 < K₀) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, c / Real.log (Real.log (n : ℝ)) ≤ p → p ≤ 1 - Real.exp (-1 / 6) → ∀ k : ℕ, 1 ≤ k →
      |(n : ℝ) / (k : ℝ) - saddleS n p| ≤ K₀ * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) →
      gnpProb n p (fun G => Real.log (n : ℝ) ^ 12 ≤ matchingSum n p (k : ℝ) G
        ∧ ¬ G.chromaticNumber ≤ (k : ℕ∞)) ≤ ε ∧
      gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞)
        ∧ matchingSum n p (k : ℝ) G < -Real.log (n : ℝ) ^ 12) ≤ ε ∧
      gnpProb n p (fun G => Real.log (n : ℝ) ^ 12 ≤ matchingSum n p (k : ℝ) G) - ε
        ≤ gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞)) ∧
      gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞))
        ≤ gnpProb n p (fun G => -Real.log (n : ℝ) ^ 12 ≤ matchingSum n p (k : ℝ) G) + ε := by sorry

/-! #### Theorem 1.10: the width of `χ` at every `n`, exponent `ϖ_n` -/

/-- **Theorem 1.10, lower bound (14).** For every `n` large and uniformly in `y`, both models. Here
`ϖ_n = ½ max(min(x_n, 2 - 2 h_n - x_n), 1 - 2 h_n - x_n)` with `h_n = 2H / log n`. -/
theorem main_thm_1_10_width_lower {A' : ℝ} (hA : 52 < A') (p : ℕ → ℝ) (hp : InStrip A' p) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
      gnpProb n (p n) (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧
        (G.chromaticNumber.toNat : ℝ) ≤ y + (n : ℝ) ^ (widthExp n (p n) - ε)) ≤ δ ∧
      gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧
        (G.chromaticNumber.toNat : ℝ) ≤ y + (n : ℝ) ^ (widthExp n (p n) - ε)) ≤ δ := by sorry

/-- **Theorem 1.10, upper bound (15).** If `p → 0`, there are reals `z_n`, the same for both models, with
`P(|χ - z_n| > n^{ϖ_n + ε}) → 0`. -/
theorem main_thm_1_10_width_upper {A' : ℝ} (hA : 52 < A') (p : ℕ → ℝ) (hp : InStrip A' p)
    (h0 : Tendsto p atTop (nhds 0)) : ∃ z : ℕ → ℝ, WidthUpper p z := by sorry

/-! #### Theorem 1.11: normal limits -/

/-- **Theorem 1.11(a), interior phases, `p → 0`.** -/
theorem main_thm_1_11a_interior {A' : ℝ} (hA : 52 < A') (p : ℕ → ℝ) (hp : InStrip A' p)
    (h0 : Tendsto p atTop (nhds 0)) :
    ∃ z : ℕ → ℝ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ x₀ : ℝ, 0 < x₀ → x₀ < 1 →
      Tendsto (fun j => phase (φ j) (p (φ j))) atTop (nhds x₀) →
      NormalLimit p φ z (fun n => sigmaTot n (p n)) := by sorry

/-- **Theorem 1.11(b), every `n`.** If `2H - log log n - ½ log H → ∞`, the normal limit holds as `n → ∞` through
all integers. -/
theorem main_thm_1_11b_every_n {A' : ℝ} (hA : 52 < A') (p : ℕ → ℝ) (hp : InStrip A' p)
    (h14 : Tendsto (fun n : ℕ => 2 * invLogH (p n) - Real.log (Real.log (n : ℝ)) - Real.log (invLogH (p n)) / 2)
      atTop atTop) : ∃ z : ℕ → ℝ, NormalLimit p (fun n => n) z (fun n => sigmaTot n (p n)) := by sorry

/-- **Theorem 1.11(b), densities below `2 / log log n`.** -/
theorem main_thm_1_11b_below_two {A' : ℝ} (hA : 52 < A') (p : ℕ → ℝ) (hp : InStrip A' p) {c₀ : ℝ} (hc : c₀ < 2)
    (hpc : ∀ᶠ n : ℕ in atTop, p n ≤ c₀ / Real.log (Real.log (n : ℝ))) :
    ∃ z : ℕ → ℝ, NormalLimit p (fun n => n) z (fun n => sigmaTot n (p n)) := by sorry

/-- **Theorem 1.11(c), bounded `H`**, in particular constant density, with the scale `σ̂_n`. -/
theorem main_thm_1_11c_bounded {A' : ℝ} (hA : 52 < A') (p : ℕ → ℝ) (hp : InStrip A' p)
    (hB : ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, invLogH (p n) ≤ B) :
    ∃ z : ℕ → ℝ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ x₀ : ℝ, (0.002 : ℝ) < x₀ → x₀ < 1 →
      Tendsto (fun j => phase (φ j) (p (φ j))) atTop (nhds x₀) →
      NormalLimit p φ z (fun n => sigmaHat n (p n) (z n)) := by sorry

/-! #### Theorem 1.12: crowding at the ends of a cycle -/

/-- **Theorem 1.12(a).** Let `p → 0` and `p ≥ c / log log n` for a fixed `c > 0`. With `z_n` the zero of `E_p[𝔉_z]`, the
centred matching sum and the centred chromatic number collapse in the window (18), in both models. -/
theorem main_thm_1_12a_collapse (p : ℕ → ℝ) (h0 : Tendsto p atTop (nhds 0)) {c : ℝ} (hc : 0 < c)
    (hcor : ∀ᶠ n : ℕ in atTop, c / Real.log (Real.log (n : ℝ)) ≤ p n) :
    ∃ z : ℕ → ℝ, IsCentre p z ∧
      ∀ φ u : ℕ → ℕ, Tendsto φ atTop atTop → CrowdWindow p φ u → Collapse p φ z := by sorry

/-- **Theorem 1.12(b).** Let `p = c₀ / log log n` with fixed `c₀ ≥ 2`. There is an infinite sequence of integers along
which the window (18) holds with `u = α₊`; along it `𝔉_{z_n}` and `χ` collapse on their scales in both models, and
`P((χ - z_n) / σ_tot ≤ 1)` does not converge to `Φ(1)` in either model. -/
theorem main_thm_1_12b_crowding {c₀ : ℝ} (hc : 2 ≤ c₀) :
    let p : ℕ → ℝ := fun n => c₀ / Real.log (Real.log (n : ℝ))
    ∃ z : ℕ → ℝ, IsCentre p z ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ CrowdWindow p φ (fun j => alphaCut (φ j) (p (φ j))) ∧
      Collapse p φ z ∧
      ¬ Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
        (G.chromaticNumber.toNat : ℝ) ≤ z (φ j) + 1 * sigmaTot (φ j) (p (φ j)))) atTop (nhds (stdNormalCDF 1)) ∧
      ¬ Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
        (G.chromaticNumber.toNat : ℝ) ≤ z (φ j) + 1 * sigmaTot (φ j) (p (φ j)))) atTop
          (nhds (stdNormalCDF 1)) := by sorry

/-- **The change at `c₀ = 2`.** For `p = c₀ / log log n` with fixed `c₀ > 0` and with `z_n` the zero of `E_p[𝔉_z]`, the
normal limit on the scale `σ_tot` holds as `n → ∞` through all integers if and only if `c₀ < 2`, separately in
`G(n, p)` and in `G(n, ⌊pN⌋)`. -/
theorem main_thm_1_12_threshold_two {c₀ : ℝ} (hc : 0 < c₀) :
    let p : ℕ → ℝ := fun n => c₀ / Real.log (Real.log (n : ℝ))
    ∃ z : ℕ → ℝ, IsCentre p z ∧
      ((∀ x : ℝ, Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        (G.chromaticNumber.toNat : ℝ) ≤ z n + x * sigmaTot n (p n))) atTop (nhds (stdNormalCDF x))) ↔ c₀ < 2) ∧
      ((∀ x : ℝ, Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
        (G.chromaticNumber.toNat : ℝ) ≤ z n + x * sigmaTot n (p n))) atTop (nhds (stdNormalCDF x))) ↔
          c₀ < 2) := by sorry

/-! #### One centre `z_n` for Theorems 1.10-1.12 -/

/-- **One centre for Theorems 1.10-1.12.** For every density sequence in the strip there is one sequence `z_n`
that has all the stated properties in both models: it is the zero of `E_p[𝔉_z]` wherever `p ≥ c / log log n`, and it
serves in the upper bound (15), in all three normal limits, and in the collapse. -/
theorem main_thm_1_10_to_1_12_common_centre {A' : ℝ} (hA : 52 < A') (p : ℕ → ℝ) (hp : InStrip A' p) :
    ∃ z : ℕ → ℝ, IsCentre p z ∧
      (Tendsto p atTop (nhds 0) → WidthUpper p z) ∧
      (Tendsto p atTop (nhds 0) → ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ x₀ : ℝ, 0 < x₀ → x₀ < 1 →
        Tendsto (fun j => phase (φ j) (p (φ j))) atTop (nhds x₀) →
        NormalLimit p φ z (fun n => sigmaTot n (p n))) ∧
      (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
        Tendsto (fun j => 2 * invLogH (p (φ j)) - Real.log (Real.log (φ j : ℝ)) - Real.log (invLogH (p (φ j))) / 2)
          atTop atTop → NormalLimit p φ z (fun n => sigmaTot n (p n))) ∧
      (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∃ B : ℝ, ∀ᶠ j in atTop, invLogH (p (φ j)) ≤ B) →
        ∀ x₀ : ℝ, (0.002 : ℝ) < x₀ → x₀ < 1 → Tendsto (fun j => phase (φ j) (p (φ j))) atTop (nhds x₀) →
        NormalLimit p φ z (fun n => sigmaHat n (p n) (z n))) ∧
      (Tendsto p atTop (nhds 0) → ∀ c : ℝ, 0 < c →
        (∀ᶠ n : ℕ in atTop, c / Real.log (Real.log (n : ℝ)) ≤ p n) →
        ∀ φ u : ℕ → ℕ, Tendsto φ atTop atTop → CrowdWindow p φ u → Collapse p φ z) := by sorry

/-! #### The phase hypotheses of Theorem 1.11(a) and (c) are met -/

/-- **Theorem 1.11(a) is not vacuous.** For `p = c₀ / log log n` with fixed `c₀ ≥ 1` and every `x₀ ∈ (0, 1)` there is an
infinite sequence of integers whose phase tends to `x₀`, and the normal limit holds along it in both models. -/
theorem main_thm_1_11a_realized {c₀ : ℝ} (hc : 1 ≤ c₀) {x₀ : ℝ} (h1 : 0 < x₀) (h2 : x₀ < 1) :
    let p : ℕ → ℝ := fun n => c₀ / Real.log (Real.log (n : ℝ))
    ∃ z : ℕ → ℝ, IsCentre p z ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => phase (φ j) (p (φ j))) atTop (nhds x₀) ∧
      NormalLimit p φ z (fun n => sigmaTot n (p n)) := by sorry

/-- **Theorem 1.11(c) is not vacuous.** For every constant density `0 < p₀ ≤ 1 - e^{-1/6}` and every
`x₀ ∈ (0.002, 1)` there is an infinite sequence of integers whose phase tends to `x₀`, and the normal limit with the
scale `σ̂_n` holds along it in both models. -/
theorem main_thm_1_11c_realized {p₀ : ℝ} (h0 : 0 < p₀) (h1 : p₀ ≤ 1 - Real.exp (-1 / 6)) {x₀ : ℝ}
    (h2 : (0.002 : ℝ) < x₀) (h3 : x₀ < 1) :
    ∃ z : ℕ → ℝ, IsCentre (fun _ => p₀) z ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => phase (φ j) p₀) atTop (nhds x₀) ∧
      NormalLimit (fun _ => p₀) φ z (fun n => sigmaHat n p₀ (z n)) := by sorry

/-! ### Flagship Theorems, Part IV: Width Exponents, Density-One Law, and Corollaries 1.17--1.18 -/

/-- **Theorem 1.7(a), attainment of both extreme exponents for `p = c / ln n` (`c > 4`).** -/
theorem main_thm_1_7a_exponents_log {c : ℝ} (hc4 : 4 < c) :
    let p : ℕ → ℝ := fun n => c / Real.log (n : ℝ)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 4 - 1 / c - ε) ≤ sigmaTot n (p n) ∧
      sigmaTot n (p n) ≤ (n : ℝ) ^ (1 / 2 - 1 / c + ε)) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => Real.log (sigmaTot (φ k) (p (φ k))) / Real.log (φ k : ℝ))
        atTop (nhds (1 / 2 - 1 / c))) ∧
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k => Real.log (sigmaTot (ψ k) (p (ψ k))) / Real.log (ψ k : ℝ))
        atTop (nhds (1 / 4 - 1 / c))) := by sorry

/-- **Theorem 1.7(a), attainment of both extreme exponents for `p = (ln n)^{-γ}` (`0 < γ < 1`).** -/
theorem main_thm_1_7a_exponents_rpow {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let p : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ (-γ)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 4 - ε) ≤ sigmaTot n (p n) ∧
      sigmaTot n (p n) ≤ (n : ℝ) ^ (1 / 2 + ε)) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => Real.log (sigmaTot (φ k) (p (φ k))) / Real.log (φ k : ℝ))
        atTop (nhds (1 / 2))) ∧
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k => Real.log (sigmaTot (ψ k) (p (ψ k))) / Real.log (ψ k : ℝ))
        atTop (nhds (1 / 4))) := by sorry

/-- **Theorem 1.7(b), natural-density-one Gaussian law for every fixed `A' : ℝ`.** -/
theorem main_thm_1_7b_density_one (A' : ℝ) :
    ∃ (S : Set ℕ) (z : ℕ → ℝ),
      Tendsto (fun X : ℕ => (((Finset.range X).filter (fun n => n ∈ S)).card : ℝ) / (X : ℝ))
        atTop (nhds 1) ∧
      Tendsto (fun n => sigmaTot n (critFour A' n)) (atTop ⊓ Filter.principal S) atTop ∧
      (∀ x : ℝ,
        Tendsto (fun n => gnpProb n (critFour A' n) (fun G =>
          (G.chromaticNumber.toNat : ℝ) ≤ z n + x * sigmaTot n (critFour A' n)))
          (atTop ⊓ Filter.principal S) (nhds (stdNormalCDF x)) ∧
        Tendsto (fun n => gnmProb n (Nat.floor (critFour A' n * (n.choose 2 : ℝ))) (fun G =>
          (G.chromaticNumber.toNat : ℝ) ≤ z n + x * sigmaTot n (critFour A' n)))
          (atTop ⊓ Filter.principal S) (nhds (stdNormalCDF x))) := by sorry

/-- **Corollary 1.13, all sequences up to `4 / ln n`.** -/
theorem main_cor_1_13_all_sequences_up_to_4 :
    (∀ p : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, 0 ≤ p n) →
      (∀ᶠ n : ℕ in atTop, p n ≤ 4 / Real.log (n : ℝ)) →
      (Tendsto (sigmaExt p) atTop (nhds 0) →
        (∃ k : ℕ → ℕ, Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
          G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
          atTop (nhds 1)) ∧
        (∃ k' : ℕ → ℕ, Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
          G.chromaticNumber = (k' n : ℕ∞) ∨ G.chromaticNumber = ((k' n + 1 : ℕ) : ℕ∞)))
          atTop (nhds 1))) ∧
      (¬ Tendsto (sigmaExt p) atTop (nhds 0) →
        (¬ ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ n, (S n).card ≤ B) ∧
          Tendsto (fun n => gnpProb n (p n) (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (nhds 1)) ∧
        (¬ ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ n, (S n).card ≤ B) ∧
          Tendsto (fun n => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ)))
            (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (nhds 1)))) ∧
    (∀ A : ℝ, A < 17 → ∀ p : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, 0 ≤ p n) →
      (∀ᶠ n : ℕ in atTop, p n ≤ critP A n) →
      (∃ k : ℕ → ℕ, Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
        atTop (nhds 1)) ∧
      (∃ k' : ℕ → ℕ, Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
        G.chromaticNumber = (k' n : ℕ∞) ∨ G.chromaticNumber = ((k' n + 1 : ℕ) : ℕ∞)))
        atTop (nhds 1))) ∧
    ((¬ ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ n, (S n).card ≤ B) ∧
        Tendsto (fun n => gnpProb n (critP 17 n) (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (nhds 1)) ∧
     (¬ ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ n, (S n).card ≤ B) ∧
        Tendsto (fun n => gnmProb n (Nat.floor (critP 17 n * (n.choose 2 : ℝ)))
          (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (nhds 1))) := by sorry

/-- **Corollary 1.14, ordinary versus equitable colouring for fixed `c > 2`.** -/
theorem main_cor_1_14_ordinary_vs_equitable {c : ℝ} (hc2 : 2 < c) :
    let p : ℕ → ℝ := fun n => c / Real.log (n : ℝ)
    (∃ K_eq : ℕ → ℕ,
      Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
        equitableChromaticNumber G = (K_eq n : ℕ∞) ∨
        equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞))) atTop (nhds 1) ∧
      Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
        equitableChromaticNumber G = (K_eq n : ℕ∞) ∨
        equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞))) atTop (nhds 1)) ∧
    (c ≤ 4 → ∃ S_G : Set ℕ,
      Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => n ∈ S_G)).card : ℝ) / (N : ℝ))
        atTop (nhds (2 - 4 / c)) ∧
      ∀ ℓ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal S_G, ∀ y : ℝ,
        gnpProb n (p n) (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧
          (G.chromaticNumber.toNat : ℝ) ≤ y + ℓ) ≤ ε ∧
        gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
          y ≤ (G.chromaticNumber.toNat : ℝ) ∧ (G.chromaticNumber.toNat : ℝ) ≤ y + ℓ) ≤ ε) ∧
    (4 < c → ∀ ℓ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
      gnpProb n (p n) (fun G => y ≤ (G.chromaticNumber.toNat : ℝ) ∧
        (G.chromaticNumber.toNat : ℝ) ≤ y + ℓ) ≤ ε ∧
      gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
        y ≤ (G.chromaticNumber.toNat : ℝ) ∧ (G.chromaticNumber.toNat : ℝ) ≤ y + ℓ) ≤ ε) := by sorry

end PalomarChiGnpE2E
