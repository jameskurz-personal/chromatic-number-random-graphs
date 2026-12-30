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
import ChiGnpE2E

/-!
# Sharp Concentration of `χ(G(n, p))` and `χ(G(n, m))` through the First Critical Window (Theorems 1.1--1.6): Palomar Solution

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Discharges all 57 statements of `PalomarChallengeSparse` directly from `ChiGnpE2E` using pure
explicit term-mode forwarding wrappers (0 tactic blocks, 0 placeholders, standard axioms).
-/

@[expose] public section

namespace PalomarChiGnpE2E

open scoped BigOperators Classical
open Filter Topology MeasureTheory

noncomputable def gnpWeight (n : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ := p ^ G.edgeFinset.card * (1 - p) ^ (n.choose 2 - G.edgeFinset.card)
noncomputable def gnpProb (n : ℕ) (p : ℝ) (E : SimpleGraph (Fin n) → Prop) : ℝ := ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter E, gnpWeight n p G
noncomputable def gnpExp (n : ℕ) (p : ℝ) (f : SimpleGraph (Fin n) → ℝ) : ℝ := ∑ G : SimpleGraph (Fin n), gnpWeight n p G * f G
noncomputable def gnpCov (n : ℕ) (p : ℝ) (f g : SimpleGraph (Fin n) → ℝ) : ℝ := gnpExp n p (fun G => (f G - gnpExp n p f) * (g G - gnpExp n p g))
noncomputable def gnpVar (n : ℕ) (p : ℝ) (f : SimpleGraph (Fin n) → ℝ) : ℝ := gnpCov n p f f
noncomputable def graphsWithEdges (n m : ℕ) : Finset (SimpleGraph (Fin n)) := (Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => G.edgeFinset.card = m)
noncomputable def gnmExp (n m : ℕ) (f : SimpleGraph (Fin n) → ℝ) : ℝ := (∑ G ∈ graphsWithEdges n m, f G) / ((n.choose 2).choose m : ℝ)
noncomputable def gnmProb (n m : ℕ) (E : SimpleGraph (Fin n) → Prop) : ℝ := (((graphsWithEdges n m).filter E).card : ℝ) / ((n.choose 2).choose m : ℝ)
noncomputable def edgePairs (n : ℕ) : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset
def isIndepSet {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
noncomputable def indepSetCount {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) : ℕ := (((Finset.univ : Finset (Fin n)).powersetCard s).filter (isIndepSet G)).card
noncomputable def indepEdges {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) := (edgePairs n).filter (fun e => ∀ v ∈ e, v ∈ S)
def colorClassFinset {n k : ℕ} (σ : Fin n → Fin k) (c : Fin k) : Finset (Fin n) := Finset.univ.filter (fun v => σ v = c)
noncomputable def monoEdges {n k : ℕ} (σ : Fin n → Fin k) : Finset (Sym2 (Fin n)) := (Finset.univ : Finset (Fin k)).biUnion (fun c => indepEdges (colorClassFinset σ c))
def isProperMap {n k : ℕ} (G : SimpleGraph (Fin n)) (σ : Fin n → Fin k) : Prop := ∀ u v, G.Adj u v → σ u ≠ σ v
noncomputable def coloringSubsetCount {n k : ℕ} (A : Finset (Fin n → Fin k)) (G : SimpleGraph (Fin n)) : ℕ := (A.filter (isProperMap G)).card
def boundedColorings (n k a : ℕ) : Finset (Fin n → Fin k) := (Finset.univ : Finset _).filter (fun σ => ∀ c : Fin k, (colorClassFinset σ c).card ≤ a)
noncomputable def truncatedColoringCount {n : ℕ} (G : SimpleGraph (Fin n)) (k a : ℕ) : ℕ := coloringSubsetCount (boundedColorings n k a) G
noncomputable def withClassCount {n k : ℕ} (A : Finset (Fin n → Fin k)) (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) : ℕ := (A.filter (fun σ => isProperMap G σ ∧ ∃ c : Fin k, colorClassFinset σ c = S)).card
noncomputable def expectedClassCount (n k M a : ℕ) (p : ℝ) : ℝ := (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a, gnpExp n p (fun G => (withClassCount (boundedColorings n k M) S G : ℝ))) / gnpExp n p (fun G => (truncatedColoringCount G k M : ℝ))
noncomputable def omegaSeq (c : ℝ) (n : ℕ) : ℝ := min (Real.log (Real.log n)) ((c / Real.log n) ^ (-(1 : ℝ) / 4))
noncomputable def alphaPlus (c : ℝ) (n : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun a => (omegaSeq c n)⁻¹ ≤ gnpExp n (c / Real.log n) (fun G => (indepSetCount G a : ℝ)))).sup id
noncomputable def Z_all_gnp (n k : ℕ) (p : ℝ) : ℝ := gnpExp n p (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ) / k.factorial)
noncomputable def Z_trunc_gnp (n k M : ℕ) (p : ℝ) : ℝ := gnpExp n p (fun G => (truncatedColoringCount G k M : ℝ) / k.factorial)
noncomputable def K_all_gnp (c : ℝ) (n : ℕ) : ℕ := if h : ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ Z_all_gnp n k (c / Real.log n) then Nat.find h else n
noncomputable def K_trunc_gnp (c : ℝ) (n : ℕ) : ℕ := if h : ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ Z_trunc_gnp n k (alphaPlus c n) (c / Real.log n) then Nat.find h else n
noncomputable def Z_all_gnm (n m k : ℕ) : ℝ := gnmExp n m (fun G => (Fintype.card (G.Coloring (Fin k)) : ℝ) / k.factorial)
noncomputable def K_gnm (n m : ℕ) (η : ℝ) : ℕ := if h : ∃ k : ℕ, 1 ≤ k ∧ η ≤ Z_all_gnm n m k then Nat.find h else n
noncomputable def M_minus (n : ℕ) (p ω : ℝ) : ℕ := Nat.floor (max 0 (p * (n.choose 2 : ℝ) - ω * Real.sqrt (p * (1 - p) * (n.choose 2 : ℝ))))
noncomputable def M_ceil (n : ℕ) (p ω : ℝ) : ℕ := Nat.ceil (max 0 (p * (n.choose 2 : ℝ) - ω * Real.sqrt (p * (1 - p) * (n.choose 2 : ℝ))))
noncomputable def M_plus (n : ℕ) (p ω : ℝ) : ℕ := min (Nat.ceil (p * (n.choose 2 : ℝ) + ω * Real.sqrt (p * (1 - p) * (n.choose 2 : ℝ)))) (n.choose 2)
def isEquitableProfile {n k : ℕ} (σ : Fin n → Fin k) : Prop := ∀ c : Fin k, (colorClassFinset σ c).card = n / k ∨ (colorClassFinset σ c).card = n / k + 1
noncomputable def equitableColorings (n k : ℕ) : Finset (Fin n → Fin k) := (Finset.univ : Finset _).filter isEquitableProfile
def isEquitablyColorable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop := ∃ σ : Fin n → Fin k, isProperMap G σ ∧ isEquitableProfile σ
noncomputable def equitableChromaticNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ∞ := ⨅ (k : ℕ) (_ : 1 ≤ k) (_ : isEquitablyColorable G k), (k : ℕ∞)
noncomputable def equitableColoringCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ := coloringSubsetCount (equitableColorings n k) G
noncomputable def Z_eq_gnm (n m k : ℕ) : ℝ := gnmExp n m (fun G => (equitableColoringCount G k : ℝ) / k.factorial)
noncomputable def K_eq_gnm (n m : ℕ) (η : ℝ) : ℕ := if h : ∃ k : ℕ, 1 ≤ k ∧ η ≤ Z_eq_gnm n m k then Nat.find h else n
def equitableMonoPairs (n k : ℕ) : ℕ := (k - n % k) * (n / k).choose 2 + (n % k) * (n / k + 1).choose 2
noncomputable def tameColorings (n k : ℕ) (t_cap L2_cap : ℝ) : Finset (Fin n → Fin k) :=
 (Finset.univ : Finset _).filter (fun σ =>
 (∀ c : Fin k, |((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)| ≤ t_cap) ∧
 (∑ c : Fin k, (((colorClassFinset σ c).card : ℝ) - (n : ℝ) / (k : ℝ)) ^ 2) ≤ L2_cap)
noncomputable def tameColoringCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (t_cap L2_cap : ℝ) : ℕ := coloringSubsetCount (tameColorings n k t_cap L2_cap) G
noncomputable def surjectiveColorings (n k : ℕ) : Finset (Fin n → Fin k) := Finset.univ.filter (fun σ : Fin n → Fin k => Function.Surjective σ)
noncomputable def Z_tame {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (t_cap L2_cap : ℝ) : ℝ := (tameColoringCount G k t_cap L2_cap : ℝ) / k.factorial
noncomputable def Z_surj {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℝ := (coloringSubsetCount (surjectiveColorings n k) G : ℝ) / k.factorial
noncomputable def Y_all {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℝ := (Fintype.card (G.Coloring (Fin k)) : ℝ)
noncomputable def Z_all {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℝ := Y_all G k / k.factorial
noncomputable def Z_eq {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℝ := (equitableColoringCount G k : ℝ) / k.factorial
noncomputable def gnmInterval (ε : ℝ) (ω₀ : ℕ → ℝ) (n : ℕ) : Finset ℕ := Finset.Icc (Nat.ceil (ω₀ n * (n : ℝ) ^ (4/3 : ℝ) * (Real.log n) ^ 2)) (Nat.floor (((2 - ε) / Real.log n) * (n.choose 2 : ℝ)))
noncomputable def badSetGnm (ε : ℝ) (ω₀ ω : ℕ → ℝ) (n : ℕ) : Finset ℕ :=
 (gnmInterval ε ω₀ n).filter fun m' => let K := K_gnm n m' (1 / ω n); Real.log (Z_all_gnm n m' K) < (1 + 2 / Real.sqrt (Real.log n)) * ((n : ℝ) / (K : ℝ))
noncomputable def badSetEqGnm (ε : ℝ) (ω₀ ω : ℕ → ℝ) (n : ℕ) : Finset ℕ :=
 (gnmInterval ε ω₀ n).filter fun m' => let K_eq := K_eq_gnm n m' (1 / ω n); Real.log (Z_eq_gnm n m' K_eq) < (1 + 2 / Real.sqrt (Real.log n)) * ((n : ℝ) / (K_eq : ℝ))
noncomputable def sigma_edge (n : ℕ) (p : ℝ) (k : ℕ) : ℝ := (equitableMonoPairs n k : ℝ) * Real.sqrt (p / ((1 - p) * (n.choose 2 : ℝ)))
noncomputable def stdNormalPDF (x : ℝ) : ℝ := (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2) / 2)
noncomputable def stdNormalCDF (t : ℝ) : ℝ := ∫ x in Set.Iic t, stdNormalPDF x
noncomputable def tvDist {n : ℕ} (μ ν : SimpleGraph (Fin n) → ℝ) : ℝ := (1/2 : ℝ) * ∑ G : SimpleGraph (Fin n), |μ G - ν G|
noncomputable def tvDistJoint {n k : ℕ} (μ ν : SimpleGraph (Fin n) → (Fin n → Fin k) → ℝ) : ℝ := (1/2 : ℝ) * ∑ G : SimpleGraph (Fin n), ∑ σ : Fin n → Fin k, |μ G σ - ν G σ|
noncomputable def gnmUnifWeight (n M : ℕ) (G : SimpleGraph (Fin n)) : ℝ := if G.edgeFinset.card = M then 1 / (((n.choose 2).choose M : ℕ) : ℝ) else 0
noncomputable def plantedPriorWeight {n k : ℕ} (M : ℕ) (A : Finset (Fin n → Fin k)) (σ : Fin n → Fin k) : ℝ :=
 if σ ∈ A then (((n.choose 2 - (monoEdges σ).card).choose M : ℕ) : ℝ) / ∑ τ ∈ A, (((n.choose 2 - (monoEdges τ).card).choose M : ℕ) : ℝ) else 0
noncomputable def plantedKernelGnm {n k : ℕ} (M : ℕ) (σ : Fin n → Fin k) (G : SimpleGraph (Fin n)) : ℝ :=
 if G.edgeFinset.card = M ∧ isProperMap G σ then 1 / (((n.choose 2 - (monoEdges σ).card).choose M : ℕ) : ℝ) else 0
noncomputable def plantedGnmWeight {n k : ℕ} (M : ℕ) (A : Finset (Fin n → Fin k)) (G : SimpleGraph (Fin n)) : ℝ := ∑ σ : Fin n → Fin k, plantedPriorWeight M A σ * plantedKernelGnm M σ G
noncomputable def plantedAllGnmWeight (n M k : ℕ) (G : SimpleGraph (Fin n)) : ℝ := plantedGnmWeight M (Finset.univ : Finset (Fin n → Fin k)) G
noncomputable def plantedTameGnmWeight (n M k : ℕ) (t_cap L2_cap : ℝ) (G : SimpleGraph (Fin n)) : ℝ := plantedGnmWeight M (tameColorings n k t_cap L2_cap) G
noncomputable def plantedEqGnmWeight (n M k : ℕ) (G : SimpleGraph (Fin n)) : ℝ := plantedGnmWeight M (equitableColorings n k) G
noncomputable def jointPlantedAllWeight (n M k : ℕ) (G : SimpleGraph (Fin n)) (σ : Fin n → Fin k) : ℝ := plantedPriorWeight M (Finset.univ : Finset (Fin n → Fin k)) σ * plantedKernelGnm M σ G
noncomputable def jointNullAllWeight (n M k : ℕ) (hk : 1 ≤ k) (G : SimpleGraph (Fin n)) (σ : Fin n → Fin k) : ℝ :=
 if 0 < Fintype.card (G.Coloring (Fin k)) then (if isProperMap G σ then gnmUnifWeight n M G / (Fintype.card (G.Coloring (Fin k)) : ℝ) else 0)
 else if σ = fun _ => ⟨0, hk⟩ then gnmUnifWeight n M G else 0
noncomputable def plantedUnifGnmWeight (n M k : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
 (1 / ((k : ℝ) ^ n)) * ∑ σ : Fin n → Fin k, if M ≤ n.choose 2 - (monoEdges σ).card then plantedKernelGnm M σ G else if G = ⊥ then 1 else 0
noncomputable def plantedKernelGnp {n k : ℕ} (p' : ℝ) (σ : Fin n → Fin k) (G : SimpleGraph (Fin n)) : ℝ :=
 if isProperMap G σ then p' ^ G.edgeFinset.card * (1 - p') ^ (n.choose 2 - (monoEdges σ).card - G.edgeFinset.card) else 0
noncomputable def plantedNaiveGnpWeight {n k : ℕ} (p : ℝ) (π : (Fin n → Fin k) → ℝ) (G : SimpleGraph (Fin n)) : ℝ := ∑ σ : Fin n → Fin k, π σ * plantedKernelGnp p σ G
noncomputable def pPlant {n k : ℕ} (p : ℝ) (σ : Fin n → Fin k) : ℝ := p * (n.choose 2 : ℝ) / ((n.choose 2 - (monoEdges σ).card : ℕ) : ℝ)
noncomputable def plantedMatchGnpWeight {n k : ℕ} (p : ℝ) (m : ℕ) (A : Finset (Fin n → Fin k)) (G : SimpleGraph (Fin n)) : ℝ := ∑ σ : Fin n → Fin k, plantedPriorWeight m A σ * plantedKernelGnp (pPlant p σ) σ G
noncomputable def plantedEqMatchGnpWeight (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ := (1 / ((equitableColorings n k).card : ℝ)) * ∑ σ ∈ equitableColorings n k, plantedKernelGnp (pPlant p σ) σ G

/-! ### Parameters of Theorems 1.3(4), 1.5(1), 1.6 and 1.7 -/

/-- `alpha0Seq c n`: the smooth phase whose fractional part selects the exceptional `n` at `p = c / ln n`. -/
noncomputable def alpha0OfLog (c L : ℝ) : ℝ := (2 / (-Real.log (1 - c / L))) * (L - Real.log ((2 / c) * L ^ 2) + 1 + (2 * Real.log L + Real.log (2 / c) - 1 + c / 2) / L) + 1
noncomputable def alpha0Seq (c : ℝ) (n : ℕ) : ℝ := alpha0OfLog c (Real.log (n : ℝ))
/-- Balanced number of monochromatic pairs `n (n / k - 1) / 2` and the edge scale `σ_edge` built from it. -/
noncomputable def F_bal (n k : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) / (k : ℝ) - 1) / 2
noncomputable def sigma_edge_bal (n : ℕ) (p : ℝ) (k : ℕ) : ℝ := F_bal n k * Real.sqrt (p / ((1 - p) * (n.choose 2 : ℝ)))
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
/-- The first window `p = (2 + A ln ln n / ln n) / ln n`. -/
noncomputable def critP (A : ℝ) (n : ℕ) : ℝ := (2 + A * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) / Real.log (n : ℝ)

/-! ### Flagship Theorems, Part I (26 Declarations: Theorems 1.1(a)–(c), 1.3(1)–(4), 1.4(a)–(c), 1.5(1)–(2)) -/

section SharedRange
variable {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (p ω : ℕ → ℝ)
 (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2/3 : ℝ)) * (Real.log n) ^ 2 ≤ p n)
 (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log n)
 (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log n)
include hε0 hε2 hp_lo hp_hi hω_top hω_ub

theorem main_thm_1_1a_common_center :
 Tendsto (fun n : ℕ => let K := K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
  gnpProb n (p n) (fun G => G.chromaticNumber = (K : ℕ∞) ∨ G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞))) atTop (nhds 1) ∧
 Tendsto (fun n : ℕ => let K := K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n); let m := Nat.floor (p n * (n.choose 2 : ℝ))
  gnmProb n m (fun G => G.chromaticNumber = (K : ℕ∞) ∨ G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞))) atTop (nhds 1) :=
  ChiGnpE2E.main_thm_1_1a_common_center hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub

theorem main_thm_1_4a_equitable_common_center (hω_sqrtp : ∀ᶠ n : ℕ in atTop, ω n * Real.sqrt (p n) ≤ 1 / 100) :
 Tendsto (fun n : ℕ => let K_eq := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
  gnpProb n (p n) (fun G => equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞))) atTop (nhds 1) ∧
 Tendsto (fun n : ℕ => let K_eq := K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n); let m := Nat.floor (p n * (n.choose 2 : ℝ))
  gnmProb n m (fun G => equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞))) atTop (nhds 1) :=
  ChiGnpE2E.main_thm_1_4a_equitable_common_center hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub hω_sqrtp

theorem main_thm_1_5_1_lln_uniform_gnm {δ : ℝ} (hδ : 0 < δ) :
 ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ M, M ≤ n.choose 2 →
  |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
  let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ); let q_M : ℝ := -Real.log (1 - p_M)
  (∀ k, K_gnm n M (1 / ω n) + 1 ≤ k → ((k - K_gnm n M (1 / ω n) : ℕ) : ℝ) ≤ (K_gnm n M (1 / ω n) : ℝ) / (1000 * Real.log n) →
  let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log k / q_M); let L2_cap : ℝ := 2 * (k : ℝ) / q_M
  gnmProb n M (fun G => δ ≤ |Z_tame G k t_cap L2_cap / gnmExp n M (fun H => Z_tame H k t_cap L2_cap) - 1|) ≤ η ∧
  gnmProb n M (fun G => δ ≤ |Z_surj G k / gnmExp n M (fun H => Z_surj H k) - 1|) ≤ η ∧
  gnmProb n M (fun G => δ ≤ |Z_all G k / gnmExp n M (fun H => Z_all H k) - 1|) ≤ η ∧
  gnmProb n M (fun G => δ ≤ |Y_all G k / gnmExp n M (fun H => Y_all H k) - 1|) ≤ η) ∧
  (∀ k, K_eq_gnm n M (1 / ω n) + 1 ≤ k → ((k - K_eq_gnm n M (1 / ω n) : ℕ) : ℝ) ≤ (K_eq_gnm n M (1 / ω n) : ℝ) / (1000 * Real.log n) →
  gnmProb n M (fun G => δ ≤ |Z_eq G k / gnmExp n M (fun H => Z_eq H k) - 1|) ≤ η) :=
  ChiGnpE2E.main_thm_1_5_1_lln_uniform_gnm hε0 hε2 hδ p ω hp_lo hp_hi hω_top hω_ub

theorem main_thm_1_5_2_quiet_planting_all_and_joint_gnm :
 ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ M, M ≤ n.choose 2 →
  |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
  (∀ k, K_gnm n M (1 / ω n) + 1 ≤ k → ((k - K_gnm n M (1 / ω n) : ℕ) : ℝ) ≤ (K_gnm n M (1 / ω n) : ℝ) / (1000 * Real.log n) →
  let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ); let q_M : ℝ := -Real.log (1 - p_M)
  let t_cap : ℝ := Real.sqrt ((2 + ε / 4) * Real.log k / q_M); let L2_cap : ℝ := 2 * (k : ℝ) / q_M
  tvDist (plantedTameGnmWeight n M k t_cap L2_cap) (gnmUnifWeight n M) ≤ η ∧
  tvDist (plantedAllGnmWeight n M k) (gnmUnifWeight n M) ≤ η ∧
  ∀ hk1 : 1 ≤ k, tvDistJoint (jointPlantedAllWeight n M k) (jointNullAllWeight n M k hk1) ≤ η) ∧
  (∀ k', 2 ≤ k' → k' ≤ K_gnm n M (1 / ω n) - 1 → 1 - η ≤ tvDist (plantedAllGnmWeight n M k') (gnmUnifWeight n M)) :=
  ChiGnpE2E.main_thm_1_5_2_quiet_planting_all_and_joint_gnm hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub

theorem main_thm_1_5_2_quiet_planting_equitable_gnm :
 ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ M, M ≤ n.choose 2 →
  |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
  (∀ k, K_eq_gnm n M (1 / ω n) + 1 ≤ k → ((k - K_eq_gnm n M (1 / ω n) : ℕ) : ℝ) ≤ (K_eq_gnm n M (1 / ω n) : ℝ) / (1000 * Real.log n) →
  tvDist (plantedEqGnmWeight n M k) (gnmUnifWeight n M) ≤ η) ∧
  (∀ k', 2 ≤ k' → k' ≤ K_eq_gnm n M (1 / ω n) - 1 → 1 - η ≤ tvDist (plantedEqGnmWeight n M k') (gnmUnifWeight n M)) :=
  ChiGnpE2E.main_thm_1_5_2_quiet_planting_equitable_gnm hε0 hε2 p ω hp_lo hp_hi hω_top hω_ub

section NearK
variable (k : ℕ → ℕ) (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
 (hk_hi : ∀ᶠ n : ℕ in atTop, ((k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ) ≤ (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log n))
include hk_lo hk_hi

theorem main_thm_1_5_1_lognormal_clt_and_uncond_failure_gnp :
 Tendsto (fun n : ℕ => sigma_edge n (p n) (k n) / (((n : ℝ) / (k n : ℝ)) * Real.sqrt (p n) / Real.sqrt 2)) atTop (nhds 1) ∧
 Tendsto (fun n : ℕ => sigma_edge n (p n) (k n)) atTop atTop ∧
 (∀ t : ℝ, Tendsto (fun n : ℕ => let m := Nat.floor (p n * (n.choose 2 : ℝ))
  gnpProb n (p n) (fun G => 0 < Z_all G (k n) ∧ (Real.log (Z_all G (k n)) - Real.log (gnmExp n m (fun H => Z_all H (k n)))) / sigma_edge n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧
 (∀ δ > (0 : ℝ), Tendsto (fun n : ℕ => gnpProb n (p n) (fun G => Z_all G (k n) / gnpExp n (p n) (fun H => Z_all H (k n)) ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge n (p n) (k n)) ^ 2))) atTop (nhds 1)) :=
  ChiGnpE2E.main_thm_1_5_1_lognormal_clt_and_uncond_failure_gnp hε0 hε2 p ω k hp_lo hp_hi hω_top hω_ub hk_lo hk_hi

variable (k_eq : ℕ → ℕ) (hkeq_lo : ∀ᶠ n : ℕ in atTop, K_eq_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k_eq n)
 (hkeq_hi : ∀ᶠ n : ℕ in atTop, ((k_eq n - K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ) ≤ (K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log n))
include hkeq_lo hkeq_hi

theorem main_thm_1_5_1_cond_lln_gnp {δ : ℝ} (hδ : 0 < δ) :
 Tendsto (fun n : ℕ => gnpProb n (p n) (fun G => δ ≤ |Z_surj G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_surj H (k n)) - 1|)) atTop (nhds 0) ∧
 Tendsto (fun n : ℕ => gnpProb n (p n) (fun G => δ ≤ |Z_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_all H (k n)) - 1|)) atTop (nhds 0) ∧
 Tendsto (fun n : ℕ => gnpProb n (p n) (fun G => δ ≤ |Y_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Y_all H (k n)) - 1|)) atTop (nhds 0) ∧
 Tendsto (fun n : ℕ => gnpProb n (p n) (fun G => δ ≤ |Z_eq G (k_eq n) / gnmExp n G.edgeFinset.card (fun H => Z_eq H (k_eq n)) - 1|)) atTop (nhds 0) :=
  ChiGnpE2E.main_thm_1_5_1_cond_lln_gnp hε0 hε2 hδ p ω k k_eq hp_lo hp_hi hω_top hω_ub hk_lo hk_hi hkeq_lo hkeq_hi

theorem main_thm_1_5_2_gnp_naive_vs_matched_planting :
 (∀ η > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ π : (Fin n → Fin (k n)) → ℝ, (∀ σ, 0 ≤ π σ) → (∑ σ, π σ = 1) →
  1 - η ≤ tvDist (plantedNaiveGnpWeight (p n) π) (gnpWeight n (p n))) ∧
 Tendsto (fun n : ℕ => let m := Nat.floor (p n * (n.choose 2 : ℝ)); let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
  let t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n) / q_m); let L2_m : ℝ := 2 * (k n : ℝ) / q_m
  tvDist (plantedMatchGnpWeight (p n) m (tameColorings n (k n) t_m L2_m)) (gnpWeight n (p n))) atTop (nhds 0) ∧
 Tendsto (fun n : ℕ => tvDist (plantedEqMatchGnpWeight n (k_eq n) (p n)) (gnpWeight n (p n))) atTop (nhds 0) :=
  ChiGnpE2E.main_thm_1_5_2_gnp_naive_vs_matched_planting hε0 hε2 p ω k k_eq hp_lo hp_hi hω_top hω_ub hk_lo hk_hi hkeq_lo hkeq_hi
end NearK
end SharedRange

section GnmRange
variable {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (m : ℕ → ℕ) (ω : ℕ → ℝ) (hm_le : ∀ᶠ n : ℕ in atTop, m n ≤ n.choose 2)
 (hm_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2/3 : ℝ)) * (Real.log n) ^ 2 ≤ (m n : ℝ) / (n.choose 2 : ℝ))
 (hm_hi : ∀ᶠ n : ℕ in atTop, (m n : ℝ) / (n.choose 2 : ℝ) ≤ (2 - ε) / Real.log n)
 (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log n)
include hε0 hε2 hm_le hm_lo hm_hi hω_top hω_ub

theorem main_thm_1_1_gnm :
 Tendsto (fun n : ℕ => let K := K_gnm n (m n) (1 / ω n)
  gnmProb n (m n) (fun G => G.chromaticNumber = (K : ℕ∞) ∨ G.chromaticNumber = ((K + 1 : ℕ) : ℕ∞))) atTop (nhds 1) :=
  ChiGnpE2E.main_thm_1_1_gnm hε0 hε2 m ω hm_le hm_lo hm_hi hω_top hω_ub

theorem main_thm_1_4a_equitable_gnm (hω_sqrtp : ∀ᶠ n : ℕ in atTop, ω n * Real.sqrt ((m n : ℝ) / (n.choose 2 : ℝ)) ≤ 1 / 100) :
 Tendsto (fun n : ℕ => let K_eq := K_eq_gnm n (m n) (1 / ω n)
  gnmProb n (m n) (fun G => equitableChromaticNumber G = (K_eq : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq + 1 : ℕ) : ℕ∞))) atTop (nhds 1) :=
  ChiGnpE2E.main_thm_1_4a_equitable_gnm hε0 hε2 m ω hm_le hm_lo hm_hi hω_top hω_ub hω_sqrtp
end GnmRange

section AEOnePoint
variable {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (ω₀ ω : ℕ → ℝ)
 (hω0_top : Tendsto ω₀ atTop atTop) (hω0_small : Tendsto (fun n : ℕ => ω₀ n * (n : ℝ) ^ (-(2/3 : ℝ)) * (Real.log n) ^ 3) atTop (nhds 0))
 (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log n)
include hε0 hε2 hω0_top hω0_small hω_top hω_ub

theorem main_thm_1_1b_gnm_ae_one_point :
 Tendsto (fun n : ℕ => sSup {r : ℝ | ∃ m' ∈ gnmInterval ε ω₀ n \ badSetGnm ε ω₀ ω n, r = gnmProb n m' (fun G => G.chromaticNumber ≠ (K_gnm n m' (1 / ω n) : ℕ∞))}) atTop (nhds 0) ∧
 (∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ((badSetGnm ε ω₀ ω n).card : ℝ) / ((gnmInterval ε ω₀ n).card : ℝ) ≤ (1 + δ) / Real.log n) ∧
 (∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ m₁ ∈ gnmInterval ε ω₀ n, ∀ m₂ ∈ gnmInterval ε ω₀ n, m₁ ≤ m₂ →
  (10 / δ) * (n : ℝ) * Real.log n ≤ ((m₂ - m₁ : ℕ) : ℝ) →
  (((badSetGnm ε ω₀ ω n) ∩ Finset.Icc m₁ m₂).card : ℝ) / ((m₂ - m₁ : ℕ) : ℝ) ≤ (1 + δ) / Real.log ((K_gnm n m₁ (1 / ω n) : ℕ) : ℝ)) :=
  ChiGnpE2E.main_thm_1_1b_gnm_ae_one_point hε0 hε2 ω₀ ω hω0_top hω0_small hω_top hω_ub

theorem main_thm_1_4b_equitable_gnm_ae_one_point :
 Tendsto (fun n : ℕ => sSup {r : ℝ | ∃ m' ∈ gnmInterval ε ω₀ n \ badSetEqGnm ε ω₀ ω n, r = gnmProb n m' (fun G => equitableChromaticNumber G ≠ (K_eq_gnm n m' (1 / ω n) : ℕ∞))}) atTop (nhds 0) ∧
 (∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ((badSetEqGnm ε ω₀ ω n).card : ℝ) / ((gnmInterval ε ω₀ n).card : ℝ) ≤ (1 + δ) / Real.log n) :=
  ChiGnpE2E.main_thm_1_4b_equitable_gnm_ae_one_point hε0 hε2 ω₀ ω hω0_top hω0_small hω_top hω_ub
end AEOnePoint

section SmoothGnp
variable (ω : ℕ → ℝ) (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log n)
include hω_top hω_ub

theorem main_thm_1_1c_gnp_ae_one_point_poly {β : ℝ} (hβ0 : 0 < β) (hβhi : β < 2 / 3) :
 let p : ℕ → ℝ := fun n : ℕ => (n : ℝ) ^ (-β)
 ∃ S : Set ℕ, (∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, n ∈ S → 1 - δ ≤ gnpProb n (p n) (fun G => G.chromaticNumber = (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℕ∞))) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ N₀ : ℕ in atTop, (((Finset.Icc 1 N₀).filter (fun n : ℕ => n ∉ S)).card : ℝ) / (N₀ : ℝ) ≤ C / Real.log N₀) :=
  ChiGnpE2E.main_thm_1_1c_gnp_ae_one_point_poly hβ0 hβhi ω hω_top hω_ub

theorem main_thm_1_4b_equitable_gnp_ae_one_point_poly {β : ℝ} (hβ0 : 0 < β) (hβhi : β < 2 / 3) :
 let p : ℕ → ℝ := fun n : ℕ => (n : ℝ) ^ (-β)
 ∃ S_eq : Set ℕ, (∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, n ∈ S_eq → 1 - δ ≤ gnpProb n (p n) (fun G => equitableChromaticNumber G = (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℕ∞))) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ N₀ : ℕ in atTop, (((Finset.Icc 1 N₀).filter (fun n : ℕ => n ∉ S_eq)).card : ℝ) / (N₀ : ℝ) ≤ C / Real.log N₀) :=
  ChiGnpE2E.main_thm_1_4b_equitable_gnp_ae_one_point_poly hβ0 hβhi ω hω_top hω_ub

theorem main_thm_1_1c_gnp_ae_one_point_log {α c : ℝ} (hreg : (1 < α ∧ 0 < c) ∨ (α = 1 ∧ 0 < c ∧ c < 2))
 (hωp_zero : Tendsto (fun n : ℕ => ω n * Real.sqrt (c / (Real.log n) ^ α)) atTop (nhds 0)) :
 let p : ℕ → ℝ := fun n : ℕ => c / (Real.log n) ^ α
 ∃ S : Set ℕ, (∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, n ∈ S → 1 - δ ≤ gnpProb n (p n) (fun G => G.chromaticNumber = (K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℕ∞))) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ N₀ : ℕ in atTop, (((Finset.Icc 1 N₀).filter (fun n : ℕ => n ∉ S)).card : ℝ) / (N₀ : ℝ) ≤ C / Real.log N₀) :=
  ChiGnpE2E.main_thm_1_1c_gnp_ae_one_point_log hreg ω hω_top hω_ub hωp_zero

theorem main_thm_1_4b_equitable_gnp_ae_one_point_log {α c : ℝ} (hreg : (1 < α ∧ 0 < c) ∨ (α = 1 ∧ 0 < c ∧ c < 2))
 (hωp_zero : Tendsto (fun n : ℕ => ω n * Real.sqrt (c / (Real.log n) ^ α)) atTop (nhds 0)) :
 let p : ℕ → ℝ := fun n : ℕ => c / (Real.log n) ^ α
 ∃ S_eq : Set ℕ, (∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, n ∈ S_eq → 1 - δ ≤ gnpProb n (p n) (fun G => equitableChromaticNumber G = (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℕ∞))) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ N₀ : ℕ in atTop, let s0_N₀ : ℕ := N₀ / K_eq_gnm N₀ (M_ceil N₀ (p N₀) (ω N₀)) (1 / ω N₀)
  (((Finset.Icc 1 N₀).filter (fun n : ℕ => n ∉ S_eq)).card : ℝ) / (N₀ : ℝ) ≤ C / Real.log (s0_N₀ : ℝ)) :=
  ChiGnpE2E.main_thm_1_4b_equitable_gnp_ae_one_point_log hreg ω hω_top hω_ub hωp_zero

theorem main_thm_1_4c_separation_gnp_gnm {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (p : ℕ → ℝ)
 (hp_super : ∀ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-(1/2 : ℝ)) * Real.log n ≤ p n)
 (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log n) (hω_sqrtp : ∀ᶠ n : ℕ in atTop, ω n * Real.sqrt (p n) ≤ 1 / 100) :
 let K : ℕ → ℕ := fun n : ℕ => K_gnm n (M_ceil n (p n) (ω n)) (1 / ω n); let K_eq : ℕ → ℕ := fun n : ℕ => K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n)
 let Δ : ℕ → ℝ := fun n : ℕ => (Real.log (2 * Real.pi / p n) / (2 * Real.log ((n : ℝ) * p n))) * ((K n : ℝ) ^ 2 / (n : ℝ))
 Tendsto Δ atTop atTop ∧ (∀ δ > (0 : ℝ), (∀ᶠ n : ℕ in atTop, (1 - δ) * Δ n ≤ (K_eq n : ℝ) - (K n : ℝ) ∧ (K_eq n : ℝ) - (K n : ℝ) ≤ (1 + δ) * Δ n) ∧
  Tendsto (fun n : ℕ => gnpProb n (p n) (fun G => ((equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞)) ∧ (G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞))) ∧
  (1 - δ) * Δ n ≤ ((equitableChromaticNumber G).toNat : ℝ) - (G.chromaticNumber.toNat : ℝ) ∧ ((equitableChromaticNumber G).toNat : ℝ) - (G.chromaticNumber.toNat : ℝ) ≤ (1 + δ) * Δ n)) atTop (nhds 1) ∧
  Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G => ((equitableChromaticNumber G = (K_eq n : ℕ∞) ∨ equitableChromaticNumber G = ((K_eq n + 1 : ℕ) : ℕ∞)) ∧ (G.chromaticNumber = (K n : ℕ∞) ∨ G.chromaticNumber = ((K n + 1 : ℕ) : ℕ∞))) ∧
  (1 - δ) * Δ n ≤ ((equitableChromaticNumber G).toNat : ℝ) - (G.chromaticNumber.toNat : ℝ) ∧ ((equitableChromaticNumber G).toNat : ℝ) - (G.chromaticNumber.toNat : ℝ) ≤ (1 + δ) * Δ n)) atTop (nhds 1)) :=
  ChiGnpE2E.main_thm_1_4c_separation_gnp_gnm hε0 hε2 p ω hp_super hp_hi hω_top hω_ub hω_sqrtp

theorem main_thm_1_5_2_unif_planting_failure_gnm {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (p ω_p : ℕ → ℝ)
 (hωp_top : Tendsto ω_p atTop atTop) (hp_lo : ∀ᶠ n : ℕ in atTop, ω_p n * (n : ℝ) ^ (-(1/2 : ℝ)) * Real.log n ≤ p n)
 (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log n) :
 Tendsto (fun n : ℕ => let m := Nat.floor (p n * (n.choose 2 : ℝ)); let k := K_gnm n m (1 / ω n) + 1
  tvDist (plantedUnifGnmWeight n m k) (gnmUnifWeight n m)) atTop (nhds 1) :=
  ChiGnpE2E.main_thm_1_5_2_unif_planting_failure_gnm hε0 hε2 p ω ω_p hωp_top hp_lo hp_hi hω_top hω_ub
end SmoothGnp

theorem main_thm_1_3_part1_gnp {c δ : ℝ} (hc2 : 2 < c) (hδ : 0 < δ) :
 Tendsto (fun n : ℕ => gnpProb n (c / Real.log n) (fun G => ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞) < G.chromaticNumber)) atTop (𝓝 1) :=
  ChiGnpE2E.main_thm_1_3_part1_gnp hc2 hδ
theorem main_thm_1_3_part1_gnm {c δ : ℝ} (hc2 : 2 < c) (hδ : 0 < δ) :
 Tendsto (fun n : ℕ => gnmProb n ⌊(c / Real.log n) * (n.choose 2 : ℝ)⌋₊ (fun G => ((K_all_gnp c n + ⌊(n : ℝ) ^ (1 - 2 / c - δ)⌋₊ : ℕ) : ℕ∞) < G.chromaticNumber)) atTop (𝓝 1) :=
  ChiGnpE2E.main_thm_1_3_part1_gnm hc2 hδ

section Thm13All
variable {c : ℝ} {C_off : ℕ} {k : ℕ → ℕ} (hk_near : ∀ᶠ n : ℕ in atTop, K_all_gnp c n ≤ k n + C_off ∧ k n ≤ K_all_gnp c n + C_off)
include hk_near

theorem main_thm_1_3_part2_gnp {c₀ : ℝ} (hc2 : 2 < c) (hc₀ : 0 < c₀) (A : ∀ n : ℕ, Finset (Fin n → Fin (k n)))
 (hretain : ∀ᶠ n : ℕ in atTop, c₀ * Z_all_gnp n (k n) (c / Real.log n) ≤ gnpExp n (c / Real.log n) (fun G => (coloringSubsetCount (A n) G : ℝ) / (k n).factorial)) :
 (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, let p := c / Real.log n; let ZA := fun G => (coloringSubsetCount (A n) G : ℝ) / (k n).factorial
  Real.exp ((Real.sqrt (c / 2) - 1 - ε) * ((n : ℝ) / (k n : ℝ))) ≤ gnpExp n p (fun G => (ZA G) ^ 2) / (gnpExp n p ZA) ^ 2) ∧
 Tendsto (fun n : ℕ => let p := c / Real.log n; let ZA := fun G => (coloringSubsetCount (A n) G : ℝ) / (k n).factorial
  gnpExp n p (fun G => (ZA G) ^ 2) / (gnpExp n p ZA) ^ 2) atTop atTop :=
  ChiGnpE2E.main_thm_1_3_part2_gnp hc2 hc₀ hk_near A hretain

theorem main_thm_1_3_part2_gnm {c₀ : ℝ} (hc2 : 2 < c) (hc₀ : 0 < c₀) (A : ∀ n : ℕ, Finset (Fin n → Fin (k n)))
 (hretain : ∀ᶠ n : ℕ in atTop, let m := ⌊(c / Real.log n) * (n.choose 2 : ℝ)⌋₊; c₀ * Z_all_gnm n m (k n) ≤ gnmExp n m (fun G => (coloringSubsetCount (A n) G : ℝ) / (k n).factorial)) :
 (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, let m := ⌊(c / Real.log n) * (n.choose 2 : ℝ)⌋₊; let ZA := fun G => (coloringSubsetCount (A n) G : ℝ) / (k n).factorial
  Real.exp ((Real.sqrt (c / 2) - 1 - ε) * ((n : ℝ) / (k n : ℝ))) ≤ gnmExp n m (fun G => (ZA G) ^ 2) / (gnmExp n m ZA) ^ 2) ∧
 Tendsto (fun n : ℕ => let m := ⌊(c / Real.log n) * (n.choose 2 : ℝ)⌋₊; let ZA := fun G => (coloringSubsetCount (A n) G : ℝ) / (k n).factorial
  gnmExp n m (fun G => (ZA G) ^ 2) / (gnmExp n m ZA) ^ 2) atTop atTop :=
  ChiGnpE2E.main_thm_1_3_part2_gnm hc2 hc₀ hk_near A hretain

theorem main_thm_1_3_part3_below (hc0 : 0 < c) (hc2 : c < 2) :
 (∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, expectedClassCount n (k n) n (alphaPlus c n) (c / Real.log n) ≤ (n : ℝ) ^ (-(2 / c - 1) + δ)) ∧
 Tendsto (fun n : ℕ => expectedClassCount n (k n) n (alphaPlus c n) (c / Real.log n)) atTop (𝓝 0) :=
  ChiGnpE2E.main_thm_1_3_part3_below hc0 hc2 hk_near
end Thm13All

section Thm13Trunc
variable {c : ℝ} {C_off : ℕ} {k : ℕ → ℕ} (hk_near : ∀ᶠ n : ℕ in atTop, K_trunc_gnp c n ≤ k n + C_off ∧ k n ≤ K_trunc_gnp c n + C_off)
include hk_near

theorem main_thm_1_3_part3_above (hc2 : 2 < c) :
 (∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - 2 / c - δ) ≤ expectedClassCount n (k n) (alphaPlus c n) (alphaPlus c n) (c / Real.log n) ∧
  expectedClassCount n (k n) (alphaPlus c n) (alphaPlus c n) (c / Real.log n) ≤ (n : ℝ) ^ (1 - 2 / c + δ)) ∧
 Tendsto (fun n : ℕ => expectedClassCount n (k n) (alphaPlus c n) (alphaPlus c n) (c / Real.log n)) atTop atTop :=
  ChiGnpE2E.main_thm_1_3_part3_above hc2 hk_near

theorem main_thm_1_3_part4_gt_four_gnp (hc4 : 4 < c) :
 (∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, let p := c / Real.log n; let Z := fun G => (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / (k n).factorial
  (n : ℝ) ^ (1 - 4 / c - δ) ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2) ∧
 Tendsto (fun n : ℕ => let p := c / Real.log n; let Z := fun G => (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / (k n).factorial
  gnpVar n p Z / (gnpExp n p Z) ^ 2) atTop atTop :=
  ChiGnpE2E.main_thm_1_3_part4_gt_four_gnp hc4 hk_near

theorem main_thm_1_3_part4_density_gnp {δ : ℝ} (hc2 : 2 < c) (hc4 : c ≤ 4) (hδ0 : 0 < δ) (hδ_lt : δ < 2 - 4 / c) :
 ∃ S : ℕ → Prop, (∀ᶠ N₀ : ℕ in atTop, 2 - 4 / c - δ ≤ (((Finset.Icc 1 N₀).filter S).card : ℝ) / (N₀ : ℝ)) ∧
  (∀ᶠ n : ℕ in atTop, S n → let p := c / Real.log n; let Z := fun G => (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / (k n).factorial
  (n : ℝ) ^ (δ / 8) ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2) :=
  ChiGnpE2E.main_thm_1_3_part4_density_gnp hc2 hc4 hδ0 hδ_lt hk_near
end Thm13Trunc

/-! ### Flagship Theorems, Part II: v3.1 (39 Declarations) -/

/-! #### Corollary 1.2 (all sequences below `2 / ln n`) -/

theorem main_cor_1_2_zero_gap {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (p : ℕ → ℝ) (hp0 : ∀ᶠ n : ℕ in atTop, 0 ≤ p n) (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ)) :
   (∃ k : ℕ → ℕ, Tendsto (fun n : ℕ => gnpProb n (p n) (fun G => G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞))) atTop (nhds 1)) ∧
   (∃ k' : ℕ → ℕ, Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
     G.chromaticNumber = (k' n : ℕ∞) ∨ G.chromaticNumber = ((k' n + 1 : ℕ) : ℕ∞))) atTop (nhds 1)) :=
  ChiGnpE2E.main_cor_1_2_zero_gap hε0 hε2 p hp0 hp_hi

/-! #### Theorem 1.3(3)-(4): two-sided exponents and exact natural densities -/

theorem main_thm_1_3_part3_full {c : ℝ} (hc0 : 0 < c) (_hc_ne : c ≠ 2) {C_off : ℕ} {k_all k_trunc : ℕ → ℕ} (hk_all : ∀ᶠ n : ℕ in atTop, K_all_gnp c n ≤ k_all n + C_off ∧ k_all n ≤ K_all_gnp c n + C_off)
   (hk_trunc : ∀ᶠ n : ℕ in atTop, K_trunc_gnp c n ≤ k_trunc n + C_off ∧ k_trunc n ≤ K_trunc_gnp c n + C_off) : (c < 2 → (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
     (n : ℝ) ^ (-(2 / c - 1) - δ) ≤ expectedClassCount n (k_all n) n (alphaPlus c n) (c / Real.log (n : ℝ))
      ∧ expectedClassCount n (k_all n) n (alphaPlus c n) (c / Real.log (n : ℝ)) ≤ (n : ℝ) ^ (-(2 / c - 1) + δ))
    ∧ Tendsto (fun n : ℕ => expectedClassCount n (k_all n) n (alphaPlus c n) (c / Real.log (n : ℝ))) atTop (nhds 0)) ∧ (2 < c → (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
     (n : ℝ) ^ (1 - 2 / c - δ) ≤ expectedClassCount n (k_trunc n) (alphaPlus c n) (alphaPlus c n) (c / Real.log (n : ℝ))
      ∧ expectedClassCount n (k_trunc n) (alphaPlus c n) (alphaPlus c n) (c / Real.log (n : ℝ)) ≤ (n : ℝ) ^ (1 - 2 / c + δ)) ∧ Tendsto (fun n : ℕ =>
      expectedClassCount n (k_trunc n) (alphaPlus c n) (alphaPlus c n) (c / Real.log (n : ℝ))) atTop atTop) :=
  ChiGnpE2E.main_thm_1_3_part3_full hc0 _hc_ne hk_all hk_trunc

theorem main_thm_1_3_part4_ratio_and_gt_four_gnp {c : ℝ} (hc2 : 2 < c) {C_off : ℕ} {k : ℕ → ℕ} (hk_near : ∀ᶠ n : ℕ in atTop, K_trunc_gnp c n ≤ k n + C_off ∧ k n ≤ K_trunc_gnp c n + C_off) :
   (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let p := c / Real.log (n : ℝ)
    let Z := fun G : SimpleGraph (Fin n) => (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
    let N := expectedClassCount n (k n) (alphaPlus c n) (alphaPlus c n) p
    (1 - δ) * N ^ 2 / gnpExp n p (fun G => (indepSetCount G (alphaPlus c n) : ℝ)) ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2) ∧ (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let p := c / Real.log (n : ℝ)
    let Z := fun G : SimpleGraph (Fin n) => (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
    (n : ℝ) ^ (2 - 4 / c - δ) / gnpExp n p (fun G => (indepSetCount G (alphaPlus c n) : ℝ)) ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2) ∧ (4 < c →
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
     let p := c / Real.log (n : ℝ)
     let Z := fun G : SimpleGraph (Fin n) => (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
     (n : ℝ) ^ (1 - 4 / c - δ) ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2) ∧ Tendsto (fun n : ℕ =>
      let p := c / Real.log (n : ℝ)
      let Z := fun G : SimpleGraph (Fin n) => (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
      gnpVar n p Z / (gnpExp n p Z) ^ 2) atTop atTop) :=
  ChiGnpE2E.main_thm_1_3_part4_ratio_and_gt_four_gnp hc2 hk_near

theorem main_thm_1_3_part4_explicit_exact_density_gnp {c δ : ℝ} (hc2 : 2 < c) (hc4 : c ≤ 4) (hδ0 : 0 < δ) (hδ_lt : δ < 2 - 4 / c) {C_off : ℕ} {k : ℕ → ℕ} (hk_near : ∀ᶠ n : ℕ in atTop,
    K_trunc_gnp c n ≤ k n + C_off ∧ k n ≤ K_trunc_gnp c n + C_off) :
   let S : ℕ → Prop := fun n => δ / 2 ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ 2 - 4 / c - δ / 2
   Tendsto (fun N₀ : ℕ => (((Finset.Icc 1 N₀).filter S).card : ℝ) / (N₀ : ℝ)) atTop (nhds (2 - 4 / c - δ)) ∧ (∀ᶠ n : ℕ in atTop, S n →
    let p := c / Real.log (n : ℝ)
    let Z := fun G : SimpleGraph (Fin n) => (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
    (n : ℝ) ^ (δ / 8) ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2) ∧ (∀ B : ℝ, ∀ᶠ n : ℕ in atTop, S n →
    let p := c / Real.log (n : ℝ)
    let Z := fun G : SimpleGraph (Fin n) => (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
    B ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2) :=
  ChiGnpE2E.main_thm_1_3_part4_explicit_exact_density_gnp hc2 hc4 hδ0 hδ_lt hk_near

theorem main_thm_1_3_part4_exact_density_gnp {c δ : ℝ} (hc2 : 2 < c) (hc4 : c ≤ 4) (hδ0 : 0 < δ) (hδ_lt : δ < 2 - 4 / c) {C_off : ℕ} {k : ℕ → ℕ} (hk_near : ∀ᶠ n : ℕ in Filter.atTop,
    K_trunc_gnp c n ≤ k n + C_off ∧ k n ≤ K_trunc_gnp c n + C_off) : ∃ S : ℕ → Prop, Tendsto (fun N₀ : ℕ => (((Finset.Icc 1 N₀).filter S).card : ℝ) / (N₀ : ℝ))
     atTop (nhds (2 - 4 / c - δ)) ∧ (∀ᶠ n : ℕ in atTop, S n →
     let p := c / Real.log (n : ℝ)
     let Z := fun G : SimpleGraph (Fin n) => (truncatedColoringCount G (k n) (alphaPlus c n) : ℝ) / ((k n).factorial : ℝ)
     (n : ℝ) ^ (δ / 8) ≤ gnpVar n p Z / (gnpExp n p Z) ^ 2) :=
  ChiGnpE2E.main_thm_1_3_part4_exact_density_gnp hc2 hc4 hδ0 hδ_lt hk_near

theorem fejer_equidistribution_asymp_antitone {f g : ℕ → ℝ} (hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n) (hg_anti : ∀ᶠ n : ℕ in atTop, g (n + 1) ≤ g n) (hg_zero : Tendsto g atTop (nhds 0))
   (hg_inf : Tendsto (fun n : ℕ => (n : ℝ) * g n) atTop atTop) (hf_asymp : Tendsto (fun n : ℕ => (f (n + 1) - f n) / g n) atTop (nhds 1))
   {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) : Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => a < Int.fract (f n) ∧ Int.fract (f n) < b)).card : ℝ)
     / (N : ℝ)) atTop (nhds (b - a)) ∧ Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) < b)).card : ℝ)
     / (N : ℝ)) atTop (nhds (b - a)) ∧ Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => a ≤ Int.fract (f n) ∧ Int.fract (f n) ≤ b)).card : ℝ)
     / (N : ℝ)) atTop (nhds (b - a)) :=
  ChiGnpE2E.fejer_equidistribution_asymp_antitone hg_pos hg_anti hg_zero hg_inf hf_asymp ha0 hab hb1

theorem alpha0Seq_fract_exact_density {c u v : ℝ} (hc : 0 < c) (hu0 : 0 ≤ u) (huv : u < v) (hv1 : v ≤ 1) : Tendsto (fun N : ℕ =>
    (((Finset.Icc 1 N).filter (fun n => u < Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) < v)).card : ℝ) / (N : ℝ)) atTop (nhds (v - u)) ∧ Tendsto (fun N : ℕ =>
    (((Finset.Icc 1 N).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) < v)).card : ℝ) / (N : ℝ)) atTop (nhds (v - u)) ∧ Tendsto (fun N : ℕ =>
    (((Finset.Icc 1 N).filter (fun n => u ≤ Int.fract (alpha0Seq c n) ∧ Int.fract (alpha0Seq c n) ≤ v)).card : ℝ) / (N : ℝ)) atTop (nhds (v - u)) :=
  ChiGnpE2E.alpha0Seq_fract_exact_density hc hu0 huv hv1

/-! #### Theorem 1.4(b), sharp exceptional proportion `O(1 / ln N₀)` at `p = c / (ln n) ^ α` -/

theorem main_thm_1_4b_equitable_gnp_ae_one_point_log_sharp {α c : ℝ} (hreg : (1 < α ∧ 0 < c) ∨ (α = 1 ∧ 0 < c ∧ c < 2)) (ω : ℕ → ℝ) (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
   (hωp_zero : Tendsto (fun n : ℕ => ω n * Real.sqrt (c / (Real.log (n : ℝ)) ^ α)) atTop (nhds 0)) :
   let p : ℕ → ℝ := fun n => c / (Real.log (n : ℝ)) ^ α
   ∃ S_eq : Set ℕ, (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, n ∈ S_eq → 1 - δ ≤ gnpProb n (p n) (fun G =>
      equitableChromaticNumber G = (K_eq_gnm n (M_ceil n (p n) (ω n)) (1 / ω n) : ℕ∞))) ∧ (∃ C : ℝ, 0 < C ∧ ∀ᶠ N₀ : ℕ in atTop,
     (((Finset.Icc 1 N₀).filter (fun n => n ∉ S_eq)).card : ℝ) / (N₀ : ℝ) ≤ C / Real.log (N₀ : ℝ)) :=
  ChiGnpE2E.main_thm_1_4b_equitable_gnp_ae_one_point_log_sharp hreg ω hω_top hω_ub hωp_zero

/-! #### Theorem 1.5(1) for all five observables, and Theorem 1.5 on `[K + 1, c_n K]` -/

theorem main_thm_1_5_1_cond_lln_gnp_complete {ε δ : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (hδ : 0 < δ) (p ω : ℕ → ℝ) (k k_eq : ℕ → ℕ) (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
   (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ)) (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
   (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n) (hk_hi : ∀ᶠ n : ℕ in atTop, ((k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
     ≤ (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) (hkeq_lo : ∀ᶠ n : ℕ in atTop, K_eq_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k_eq n)
   (hkeq_hi : ∀ᶠ n : ℕ in atTop, ((k_eq n - K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
     ≤ (K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) : Tendsto (fun n : ℕ =>
    let m := Nat.floor (p n * (n.choose 2 : ℝ))
    let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
    let t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
    let L2_m : ℝ := 2 * (k n : ℝ) / q_m
    gnpProb n (p n) (fun G => δ ≤ |Z_tame G (k n) t_m L2_m / gnmExp n G.edgeFinset.card (fun H => Z_tame H (k n) t_m L2_m) - 1|)) atTop (nhds 0) ∧ Tendsto (fun n : ℕ =>
    gnpProb n (p n) (fun G =>
     let p_G : ℝ := (G.edgeFinset.card : ℝ) / (n.choose 2 : ℝ)
     let q_G : ℝ := -Real.log (1 - p_G)
     let t_G : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_G)
     let L2_G : ℝ := 2 * (k n : ℝ) / q_G
     δ ≤ |Z_tame G (k n) t_G L2_G / gnmExp n G.edgeFinset.card (fun H => Z_tame H (k n) t_G L2_G) - 1|)) atTop (nhds 0) ∧ Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
     δ ≤ |Z_surj G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_surj H (k n)) - 1|)) atTop (nhds 0) ∧ Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
     δ ≤ |Z_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_all H (k n)) - 1|)) atTop (nhds 0) ∧ Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
     δ ≤ |Y_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Y_all H (k n)) - 1|)) atTop (nhds 0) ∧ Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
     δ ≤ |Z_eq G (k_eq n) / gnmExp n G.edgeFinset.card (fun H => Z_eq H (k_eq n)) - 1|)) atTop (nhds 0) :=
  ChiGnpE2E.main_thm_1_5_1_cond_lln_gnp_complete hε0 hε2 hδ p ω k k_eq hp_lo hp_hi hω_top hω_ub hk_lo hk_hi hkeq_lo hkeq_hi

theorem main_thm_1_5_1_lognormal_clt_and_uncond_failure_all_bal_gnp {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (p ω : ℕ → ℝ) (k k_eq : ℕ → ℕ) (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
   (hp_hi : ∀ᶠ n : ℕ in atTop, p n ≤ (2 - ε) / Real.log (n : ℝ)) (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ))
   (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n) (hk_hi : ∀ᶠ n : ℕ in atTop, ((k n - K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
     ≤ (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) (hkeq_lo : ∀ᶠ n : ℕ in atTop, K_eq_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k_eq n)
   (hkeq_hi : ∀ᶠ n : ℕ in atTop, ((k_eq n - K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℕ) : ℝ)
     ≤ (K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ) / (1000 * Real.log (n : ℝ))) : ((∀ t : ℝ, Tendsto (fun n : ℕ =>
     let m := Nat.floor (p n * (n.choose 2 : ℝ))
     let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
     let t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
     let L2_m : ℝ := 2 * (k n : ℝ) / q_m
     gnpProb n (p n) (fun G => 0 < Z_tame G (k n) t_m L2_m ∧ (Real.log (Z_tame G (k n) t_m L2_m) - Real.log (gnmExp n m (fun H => Z_tame H (k n) t_m L2_m)))
       / sigma_edge_bal n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧ (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ =>
     let m := Nat.floor (p n * (n.choose 2 : ℝ))
     let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
     let t_m : ℝ := Real.sqrt ((2 + ε / 4) * Real.log (k n : ℝ) / q_m)
     let L2_m : ℝ := 2 * (k n : ℝ) / q_m
     gnpProb n (p n) (fun G => Z_tame G (k n) t_m L2_m / gnpExp n (p n) (fun H => Z_tame H (k n) t_m L2_m)
       ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge_bal n (p n) (k n)) ^ 2))) atTop (nhds 1))) ∧ ((∀ t : ℝ, Tendsto (fun n : ℕ =>
     let m := Nat.floor (p n * (n.choose 2 : ℝ))
     gnpProb n (p n) (fun G => 0 < Z_surj G (k n) ∧ (Real.log (Z_surj G (k n)) - Real.log (gnmExp n m (fun H => Z_surj H (k n))))
       / sigma_edge_bal n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧ (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
      Z_surj G (k n) / gnpExp n (p n) (fun H => Z_surj H (k n)) ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge_bal n (p n) (k n)) ^ 2))) atTop (nhds 1))) ∧
   ((∀ t : ℝ, Tendsto (fun n : ℕ =>
     let m := Nat.floor (p n * (n.choose 2 : ℝ))
     gnpProb n (p n) (fun G => 0 < Z_all G (k n) ∧ (Real.log (Z_all G (k n)) - Real.log (gnmExp n m (fun H => Z_all H (k n))))
       / sigma_edge_bal n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧ (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
      Z_all G (k n) / gnpExp n (p n) (fun H => Z_all H (k n)) ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge_bal n (p n) (k n)) ^ 2))) atTop (nhds 1))) ∧
   ((∀ t : ℝ, Tendsto (fun n : ℕ =>
     let m := Nat.floor (p n * (n.choose 2 : ℝ))
     gnpProb n (p n) (fun G => 0 < Y_all G (k n) ∧ (Real.log (Y_all G (k n)) - Real.log (gnmExp n m (fun H => Y_all H (k n))))
       / sigma_edge_bal n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧ (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
      Y_all G (k n) / gnpExp n (p n) (fun H => Y_all H (k n)) ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge_bal n (p n) (k n)) ^ 2))) atTop (nhds 1))) ∧
   ((∀ t : ℝ, Tendsto (fun n : ℕ =>
     let m := Nat.floor (p n * (n.choose 2 : ℝ))
     gnpProb n (p n) (fun G => 0 < Z_eq G (k_eq n) ∧ (Real.log (Z_eq G (k_eq n)) - Real.log (gnmExp n m (fun H => Z_eq H (k_eq n))))
       / sigma_edge_bal n (p n) (k_eq n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧ (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
      Z_eq G (k_eq n) / gnpExp n (p n) (fun H => Z_eq H (k_eq n)) ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge_bal n (p n) (k_eq n)) ^ 2))) atTop (nhds 1))) :=
  ChiGnpE2E.main_thm_1_5_1_lognormal_clt_and_uncond_failure_all_bal_gnp hε0 hε2 p ω k k_eq hp_lo hp_hi hω_top hω_ub hk_lo hk_hi hkeq_lo hkeq_hi

theorem main_thm_1_5_1_lln_uniform_gnm_extended {δ : ℝ} (hδ : 0 < δ) (p ω c : ℕ → ℝ) (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
   (hp_log : Tendsto (fun n : ℕ => p n * Real.log (n : ℝ)) atTop (nhds 0)) (hc_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ c n)
   (hc_p : Tendsto (fun n : ℕ => c n * Real.sqrt (p n * Real.log (n : ℝ))) atTop (nhds 0)) (hc_log : Tendsto (fun n : ℕ => c n / Real.log (n : ℝ)) atTop (nhds 0))
   (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, M ≤ n.choose 2 →
      |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) →
      let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
      let q_M : ℝ := -Real.log (1 - p_M)
      (∀ k : ℕ, K_gnm n M (1 / ω n) + 1 ≤ k → (k : ℝ) ≤ c n * (K_gnm n M (1 / ω n) : ℝ) →
       let t_cap : ℝ := Real.sqrt ((9 / 4 : ℝ) * Real.log (k : ℝ) / q_M)
       let L2_cap : ℝ := 2 * (k : ℝ) / q_M
       gnmProb n M (fun G => δ ≤ |Z_tame G k t_cap L2_cap / gnmExp n M (fun H => Z_tame H k t_cap L2_cap) - 1|) ≤ η ∧
       gnmProb n M (fun G => δ ≤ |Z_surj G k / gnmExp n M (fun H => Z_surj H k) - 1|) ≤ η ∧
       gnmProb n M (fun G => δ ≤ |Z_all G k / gnmExp n M (fun H => Z_all H k) - 1|) ≤ η ∧
       gnmProb n M (fun G => δ ≤ |Y_all G k / gnmExp n M (fun H => Y_all H k) - 1|) ≤ η) ∧ (∀ k : ℕ, K_eq_gnm n M (1 / ω n) + 1 ≤ k →
       (k : ℝ) ≤ c n * (K_eq_gnm n M (1 / ω n) : ℝ) → gnmProb n M (fun G => δ ≤ |Z_eq G k / gnmExp n M (fun H => Z_eq H k) - 1|) ≤ η) :=
  ChiGnpE2E.thm_1_5_1_lln_uniform_gnm_extended hδ p ω c hp_lo hp_log hc_lo hc_p hc_log hω_top hω_ub

theorem main_thm_1_5_1_cond_lln_gnp_extended {δ : ℝ} (hδ : 0 < δ) (p ω c : ℕ → ℝ) (k k_eq : ℕ → ℕ) (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
   (hp_log : Tendsto (fun n : ℕ => p n * Real.log (n : ℝ)) atTop (nhds 0)) (hc_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ c n)
   (hc_p : Tendsto (fun n : ℕ => c n * Real.sqrt (p n * Real.log (n : ℝ))) atTop (nhds 0)) (hc_log : Tendsto (fun n : ℕ => c n / Real.log (n : ℝ)) atTop (nhds 0))
   (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
   (hk_hi : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ c n * (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ))
   (hkeq_lo : ∀ᶠ n : ℕ in atTop, K_eq_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k_eq n) (hkeq_hi : ∀ᶠ n : ℕ in atTop,
    (k_eq n : ℝ) ≤ c n * (K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ)) : Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
     δ ≤ |Z_surj G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_surj H (k n)) - 1|)) atTop (nhds 0) ∧ Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
     δ ≤ |Z_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Z_all H (k n)) - 1|)) atTop (nhds 0) ∧ Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
     δ ≤ |Y_all G (k n) / gnmExp n G.edgeFinset.card (fun H => Y_all H (k n)) - 1|)) atTop (nhds 0) ∧ Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
     δ ≤ |Z_eq G (k_eq n) / gnmExp n G.edgeFinset.card (fun H => Z_eq H (k_eq n)) - 1|)) atTop (nhds 0) :=
  ChiGnpE2E.thm_1_5_1_cond_lln_gnp_extended hδ p ω c k k_eq hp_lo hp_log hc_lo hc_p hc_log hω_top hω_ub hk_lo hk_hi hkeq_lo hkeq_hi

theorem main_thm_1_5_1_lognormal_clt_and_uncond_failure_gnp_extended (p ω c : ℕ → ℝ) (k : ℕ → ℕ) (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
   (hp_log : Tendsto (fun n : ℕ => p n * Real.log (n : ℝ)) atTop (nhds 0)) (hc_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ c n)
   (hc_p : Tendsto (fun n : ℕ => c n * Real.sqrt (p n * Real.log (n : ℝ))) atTop (nhds 0)) (hc_log : Tendsto (fun n : ℕ => c n / Real.log (n : ℝ)) atTop (nhds 0))
   (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
   (hk_hi : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ c n * (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ)) :
   Tendsto (fun n : ℕ => sigma_edge n (p n) (k n) / (((n : ℝ) / (k n : ℝ)) * Real.sqrt (p n) / Real.sqrt 2)) atTop (nhds 1) ∧
   Tendsto (fun n : ℕ => sigma_edge n (p n) (k n)) atTop atTop ∧ (∀ t : ℝ, Tendsto (fun n : ℕ =>
    let m := Nat.floor (p n * (n.choose 2 : ℝ))
    gnpProb n (p n) (fun G => 0 < Z_all G (k n) ∧ (Real.log (Z_all G (k n)) - Real.log (gnmExp n m (fun H => Z_all H (k n))))
      / sigma_edge n (p n) (k n) ≤ t)) atTop (nhds (stdNormalCDF t))) ∧ (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
     Z_all G (k n) / gnpExp n (p n) (fun H => Z_all H (k n)) ≤ Real.exp (-(1 / 2 - δ) * (sigma_edge n (p n) (k n)) ^ 2))) atTop (nhds 1)) :=
  ChiGnpE2E.thm_1_5_1_lognormal_clt_and_uncond_failure_gnp_extended p ω c k hp_lo hp_log hc_lo hc_p hc_log hω_top hω_ub hk_lo hk_hi

theorem main_thm_1_5_2_quiet_planting_all_and_joint_gnm_extended (p ω c : ℕ → ℝ) (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
   (hp_log : Tendsto (fun n : ℕ => p n * Real.log (n : ℝ)) atTop (nhds 0)) (hc_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ c n)
   (hc_p : Tendsto (fun n : ℕ => c n * Real.sqrt (p n * Real.log (n : ℝ))) atTop (nhds 0)) (hc_log : Tendsto (fun n : ℕ => c n / Real.log (n : ℝ)) atTop (nhds 0))
   (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, M ≤ n.choose 2 →
      |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) → (∀ k : ℕ, K_gnm n M (1 / ω n) + 1 ≤ k →
       (k : ℝ) ≤ c n * (K_gnm n M (1 / ω n) : ℝ) →
       let p_M : ℝ := (M : ℝ) / (n.choose 2 : ℝ)
       let q_M : ℝ := -Real.log (1 - p_M)
       let t_cap : ℝ := Real.sqrt ((9 / 4 : ℝ) * Real.log (k : ℝ) / q_M)
       let L2_cap : ℝ := 2 * (k : ℝ) / q_M
       tvDist (plantedTameGnmWeight n M k t_cap L2_cap) (gnmUnifWeight n M) ≤ η ∧ tvDist (plantedAllGnmWeight n M k) (gnmUnifWeight n M) ≤ η ∧ ∀ hk1 : 1 ≤ k,
       tvDistJoint (jointPlantedAllWeight n M k) (jointNullAllWeight n M k hk1) ≤ η) ∧ (∀ k' : ℕ, 2 ≤ k' → k' ≤ K_gnm n M (1 / ω n) - 1 →
       1 - η ≤ tvDist (plantedAllGnmWeight n M k') (gnmUnifWeight n M)) :=
  ChiGnpE2E.thm_1_5_2_quiet_planting_all_and_joint_gnm_extended p ω c hp_lo hp_log hc_lo hc_p hc_log hω_top hω_ub

theorem main_thm_1_5_2_quiet_planting_equitable_gnm_extended (p ω c : ℕ → ℝ) (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
   (hp_log : Tendsto (fun n : ℕ => p n * Real.log (n : ℝ)) atTop (nhds 0)) (hc_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ c n)
   (hc_p : Tendsto (fun n : ℕ => c n * Real.sqrt (p n * Real.log (n : ℝ))) atTop (nhds 0)) (hc_log : Tendsto (fun n : ℕ => c n / Real.log (n : ℝ)) atTop (nhds 0))
   (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, M ≤ n.choose 2 →
      |(M : ℝ) - p n * (n.choose 2 : ℝ)| ≤ ω n * Real.sqrt (p n * (1 - p n) * (n.choose 2 : ℝ)) → (∀ k : ℕ, K_eq_gnm n M (1 / ω n) + 1 ≤ k →
       (k : ℝ) ≤ c n * (K_eq_gnm n M (1 / ω n) : ℝ) → tvDist (plantedEqGnmWeight n M k) (gnmUnifWeight n M) ≤ η) ∧ (∀ k' : ℕ, 2 ≤ k' → k' ≤ K_eq_gnm n M (1 / ω n) - 1 →
       1 - η ≤ tvDist (plantedEqGnmWeight n M k') (gnmUnifWeight n M)) :=
  ChiGnpE2E.thm_1_5_2_quiet_planting_equitable_gnm_extended p ω c hp_lo hp_log hc_lo hc_p hc_log hω_top hω_ub

theorem main_thm_1_5_2_gnp_naive_vs_matched_planting_extended (p ω c : ℕ → ℝ) (k k_eq : ℕ → ℕ) (hp_lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ p n)
   (hp_log : Tendsto (fun n : ℕ => p n * Real.log (n : ℝ)) atTop (nhds 0)) (hc_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ c n)
   (hc_p : Tendsto (fun n : ℕ => c n * Real.sqrt (p n * Real.log (n : ℝ))) atTop (nhds 0)) (hc_log : Tendsto (fun n : ℕ => c n / Real.log (n : ℝ)) atTop (nhds 0))
   (hω_top : Tendsto ω atTop atTop) (hω_ub : ∀ᶠ n : ℕ in atTop, ω n ≤ Real.log (n : ℝ)) (hk_lo : ∀ᶠ n : ℕ in atTop, K_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k n)
   (hk_hi : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ c n * (K_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ))
   (hkeq_lo : ∀ᶠ n : ℕ in atTop, K_eq_gnm n (M_plus n (p n) (ω n)) (1 / ω n) + 1 ≤ k_eq n) (hkeq_hi : ∀ᶠ n : ℕ in atTop,
    (k_eq n : ℝ) ≤ c n * (K_eq_gnm n (M_minus n (p n) (ω n)) (1 / ω n) : ℝ)) : (∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ π : (Fin n → Fin (k n)) → ℝ,
      (∀ σ, 0 ≤ π σ) → (∑ σ, π σ = 1) → 1 - η ≤ tvDist (plantedNaiveGnpWeight (p n) π) (gnpWeight n (p n))) ∧ Tendsto (fun n : ℕ =>
    let m := Nat.floor (p n * (n.choose 2 : ℝ))
    let q_m : ℝ := -Real.log (1 - (m : ℝ) / (n.choose 2 : ℝ))
    let t_m : ℝ := Real.sqrt ((9 / 4 : ℝ) * Real.log (k n : ℝ) / q_m)
    let L2_m : ℝ := 2 * (k n : ℝ) / q_m
    tvDist (plantedMatchGnpWeight (p n) m (tameColorings n (k n) t_m L2_m)) (gnpWeight n (p n))) atTop (nhds 0) ∧ Tendsto (fun n : ℕ =>
    tvDist (plantedEqMatchGnpWeight n (k_eq n) (p n)) (gnpWeight n (p n))) atTop (nhds 0) :=
  ChiGnpE2E.thm_1_5_2_gnp_naive_vs_matched_planting_extended p ω c k k_eq hp_lo hp_log hc_lo hc_p hc_log hω_top hω_ub hk_lo hk_hi hkeq_lo hkeq_hi

/-! #### Theorem 1.6(a), large-supply half (`μ > n / (ln n) ^ 50`) -/

theorem main_thm_1_6a_large_supply_trichotomy (p : ℕ → ℝ) (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ)) (hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4) :
   ∃ z : ℕ → ℝ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ᶠ j : ℕ in atTop, (φ j : ℝ) / (Real.log (φ j : ℝ)) ^ 50 < muIndep (φ j) (p (φ j)) (alphaCut (φ j) (p (φ j)))) →
    (Tendsto (fun j => sigmaOne (φ j) (p (φ j))) atTop (nhds 0) → ∃ k : ℕ → ℕ, Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
      G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞))) atTop (nhds 1) ∧
     Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G => G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1)) ∧ (∀ t u : ℝ, 0 < t → Tendsto (fun j => sigmaOne (φ j) (p (φ j))) atTop (nhds t) →
     Tendsto (fun j => z (φ j) - (⌊z (φ j)⌋ : ℝ)) atTop (nhds u) → ∀ i : ℤ, Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
      (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x)) ∧
     Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G => (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
      (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x))) ∧ (Tendsto (fun j => sigmaOne (φ j) (p (φ j))) atTop atTop → ∀ x : ℝ,
     Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G => ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / sigmaOne (φ j) (p (φ j)) ≤ x)) atTop (nhds (stdNormalCDF x)) ∧
     Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
      ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / sigmaOne (φ j) (p (φ j)) ≤ x)) atTop (nhds (stdNormalCDF x))) :=
  ChiGnpE2E.main_thm_1_6a_large_supply_trichotomy p hp_lo hp_hi

theorem main_thm_1_6a_large_supply_concentration_iff (p : ℕ → ℝ) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (hp_lo : ∀ᶠ j : ℕ in atTop, 1 ≤ p (φ j) * Real.log (φ j : ℝ))
   (hp_hi : ∀ᶠ j : ℕ in atTop, p (φ j) * Real.log (φ j : ℝ) ≤ 4) (hs : ∀ᶠ j : ℕ in atTop, (φ j : ℝ) / (Real.log (φ j : ℝ)) ^ 50
    < muIndep (φ j) (p (φ j)) (alphaCut (φ j) (p (φ j)))) : (Tendsto (fun j => sigmaOne (φ j) (p (φ j))) atTop (nhds 0) ↔
    ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) ∧ Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (nhds 1)) ∧
   (Tendsto (fun j => sigmaOne (φ j) (p (φ j))) atTop (nhds 0) ↔ ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) ∧
     Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (nhds 1)) :=
  ChiGnpE2E.main_thm_1_6a_large_supply_concentration_iff p φ hφ hp_lo hp_hi hs

/-! #### Theorem 1.6(a), small-supply half (`μ ≤ √n / (ln n) ^ 4`) -/

theorem main_thm_1_6a_small_supply_trichotomy (p : ℕ → ℝ) (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ)) (hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4) :
   ∃ z : ℕ → ℝ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ᶠ j : ℕ in atTop, muIndep (φ j) (p (φ j)) (alphaCut (φ j) (p (φ j)))
     ≤ Real.sqrt (φ j : ℝ) / (Real.log (φ j : ℝ)) ^ 4) → (Tendsto (fun j => sigmaOne (φ j) (p (φ j))) atTop (nhds 0) → ∃ k : ℕ → ℕ,
     Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G => G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞))) atTop (nhds 1) ∧
     Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G => G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞)))
      atTop (nhds 1)) ∧ (∀ t u : ℝ, 0 < t → Tendsto (fun j => sigmaOne (φ j) (p (φ j))) atTop (nhds t) →
     Tendsto (fun j => z (φ j) - (⌊z (φ j)⌋ : ℝ)) atTop (nhds u) → ∀ i : ℤ, Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
      (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x)) ∧
     Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G => (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
      (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x))) ∧ (Tendsto (fun j => sigmaOne (φ j) (p (φ j))) atTop atTop → ∀ x : ℝ,
     Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G => ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / sigmaOne (φ j) (p (φ j)) ≤ x)) atTop (nhds (stdNormalCDF x)) ∧
     Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
      ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / sigmaOne (φ j) (p (φ j)) ≤ x)) atTop (nhds (stdNormalCDF x))) :=
  ChiGnpE2E.main_thm_1_6a_small_supply_trichotomy p hp_lo hp_hi

theorem main_thm_1_6a_small_supply_concentration_iff (p : ℕ → ℝ) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ)) (hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4)
   (hs : ∀ᶠ j : ℕ in atTop, muIndep (φ j) (p (φ j)) (alphaCut (φ j) (p (φ j))) ≤ Real.sqrt (φ j : ℝ) / (Real.log (φ j : ℝ)) ^ 4) :
   (Tendsto (fun j => sigmaOne (φ j) (p (φ j))) atTop (nhds 0) ↔ ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) ∧
     Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (nhds 1)) ∧ (Tendsto (fun j => sigmaOne (φ j) (p (φ j))) atTop (nhds 0) ↔
    ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) ∧ Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ)))
      (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (nhds 1)) :=
  ChiGnpE2E.main_thm_1_6a_small_supply_concentration_iff p φ hφ hp_lo hp_hi hs

/-! #### Theorem 1.6(b): the law of `χ` in the critical window, including `p = 2 / ln n` and natural density one -/

theorem main_thm_1_6b_below_17 {A : ℝ} (hA : A < 17) : ∃ k : ℕ → ℕ, Tendsto (fun n : ℕ => gnpProb n (critP A n) (fun G => G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
     atTop (nhds 1) ∧ Tendsto (fun n : ℕ => gnmProb n (Nat.floor (critP A n * (n.choose 2 : ℝ))) (fun G =>
     G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞))) atTop (nhds 1) :=
  ChiGnpE2E.main_thm_1_6b_below_17 hA

theorem main_thm_1_6b_two_point_at_two : ∃ k : ℕ → ℕ, Tendsto (fun n : ℕ => gnpProb n (2 / Real.log (n : ℝ)) (fun G => G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
     atTop (nhds 1) ∧ Tendsto (fun n : ℕ => gnmProb n (Nat.floor (2 / Real.log (n : ℝ) * (n.choose 2 : ℝ)))
     (fun G => G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞))) atTop (nhds 1) :=
  ChiGnpE2E.main_thm_1_6b_two_point_at_two

theorem main_thm_1_6b_at_17 : ∃ ϱ t : ℝ, (3.9215 : ℝ) < ϱ ∧ ϱ < 3.9216 ∧ (∀ r : ℝ, 0 < r → Real.log (1 + r) / Real.sqrt r ≤ Real.log (1 + ϱ) / Real.sqrt ϱ) ∧
    t = Real.exp (1 / 4 : ℝ) * (Real.log (1 + ϱ) / Real.sqrt ϱ) / Real.pi ^ (1 / 4 : ℝ) ∧ (0.7761 : ℝ) < t ∧ t < 0.7762 ∧
    limsup (fun n : ℕ => sigmaOne n (critP 17 n)) atTop = t ∧ ∃ z : ℕ → ℝ, (∃ φ : ℕ → ℕ, ∃ u : ℝ, StrictMono φ ∧
      Tendsto (fun j => rhoRatio (φ j) (critP 17 (φ j))) atTop (nhds ϱ) ∧ Tendsto (fun j => sigmaOne (φ j) (critP 17 (φ j))) atTop (nhds t) ∧
      Tendsto (fun j => z (φ j) - (⌊z (φ j)⌋ : ℝ)) atTop (nhds u)) ∧ (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      Tendsto (fun j => rhoRatio (φ j) (critP 17 (φ j))) atTop (nhds ϱ) → (∀ u : ℝ, Tendsto (fun j => z (φ j) - (⌊z (φ j)⌋ : ℝ)) atTop (nhds u) → ∀ i : ℤ,
       Tendsto (fun j => gnpProb (φ j) (critP 17 (φ j)) (fun G => (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
       (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x)) ∧ Tendsto (fun j => gnmProb (φ j) (Nat.floor (critP 17 (φ j) * ((φ j).choose 2 : ℝ)))
       (fun G => (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x))) ∧
      (∀ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) → ¬ Tendsto (fun j => gnpProb (φ j) (critP 17 (φ j)) (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (nhds 1) ∧
       ¬ Tendsto (fun j => gnmProb (φ j) (Nat.floor (critP 17 (φ j) * ((φ j).choose 2 : ℝ))) (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (nhds 1))) ∧
     (∀ (B : ℕ) (S : ℕ → Finset ℕ), (∀ n, (S n).card ≤ B) → ¬ Tendsto (fun n : ℕ => gnpProb n (critP 17 n) (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (nhds 1) ∧
      ¬ Tendsto (fun n : ℕ => gnmProb n (Nat.floor (critP 17 n * (n.choose 2 : ℝ))) (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (nhds 1)) :=
  ChiGnpE2E.main_thm_1_6b_at_17

theorem main_thm_1_6b_above_17 {A : ℝ} (hA : 17 < A) : ∃ z : ℕ → ℝ, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j => rhoRatio (φ j) (critP A (φ j))) atTop (nhds 1) ∧
     Tendsto (fun j => sigmaOne (φ j) (critP A (φ j))) atTop atTop ∧ Tendsto (fun j => sigmaOne (φ j) (critP A (φ j)) / Real.log (φ j : ℝ) ^ ((A - 17) / 4 : ℝ)) atTop
      (nhds (Real.exp (1 / 4 : ℝ) * (Real.log (1 + 1) / Real.sqrt 1) / Real.pi ^ (1 / 4 : ℝ)))) ∧ (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
     Tendsto (fun j => rhoRatio (φ j) (critP A (φ j))) atTop (nhds 1) → ∀ x : ℝ, Tendsto (fun j => gnpProb (φ j) (critP A (φ j)) (fun G =>
      ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / sigmaOne (φ j) (critP A (φ j)) ≤ x)) atTop (nhds (stdNormalCDF x)) ∧
     Tendsto (fun j => gnmProb (φ j) (Nat.floor (critP A (φ j) * ((φ j).choose 2 : ℝ)))
      (fun G => ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / sigmaOne (φ j) (critP A (φ j)) ≤ x)) atTop (nhds (stdNormalCDF x))) ∧
    (∀ (B : ℕ) (S : ℕ → Finset ℕ), (∀ n, (S n).card ≤ B) → ¬ Tendsto (fun n : ℕ => gnpProb n (critP A n) (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (nhds 1) ∧
     ¬ Tendsto (fun n : ℕ => gnmProb n (Nat.floor (critP A n * (n.choose 2 : ℝ))) (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (nhds 1)) :=
  ChiGnpE2E.main_thm_1_6b_above_17 hA

theorem main_thm_1_6b_density_one (A : ℝ) : ∃ (S : Set ℕ) (k : ℕ → ℕ), Tendsto (fun X : ℕ => (((Finset.range X).filter (fun n => n ∈ S)).card : ℝ) / (X : ℝ)) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ => gnpProb n (critP A n) (fun G => G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
     (atTop ⊓ Filter.principal S) (nhds 1) ∧ Tendsto (fun n : ℕ => gnmProb n (Nat.floor (critP A n * (n.choose 2 : ℝ))) (fun G =>
     G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞))) (atTop ⊓ Filter.principal S) (nhds 1) :=
  ChiGnpE2E.main_thm_1_6b_density_one A

/-! #### Theorem 1.6(b): the cutoff `A = 17` for the deterministic width `σ_n` -/

theorem main_thm_1_6b_width_below_17 {A : ℝ} (hA : A < 17) : Tendsto (fun n : ℕ => sigmaOne n (critP A n)) atTop (nhds 0) :=
  ChiGnpE2E.main_thm_1_6b_width_below_17 hA

theorem main_thm_1_6b_width_at_17 : ∃ ϱ : ℝ, (3.9215 : ℝ) < ϱ ∧ ϱ < 3.9216 ∧ (∀ r : ℝ, 0 < r → Real.log (1 + r) / Real.sqrt r ≤ Real.log (1 + ϱ) / Real.sqrt ϱ) ∧
    limsup (fun n : ℕ => sigmaOne n (critP 17 n)) atTop = Real.exp (1 / 4 : ℝ) * (Real.log (1 + ϱ) / Real.sqrt ϱ) / Real.pi ^ (1 / 4 : ℝ) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
     Tendsto (fun j => rhoRatio (φ j) (critP 17 (φ j))) atTop (nhds ϱ) ∧ Tendsto (fun j => sigmaOne (φ j) (critP 17 (φ j))) atTop
      (nhds (Real.exp (1 / 4 : ℝ) * (Real.log (1 + ϱ) / Real.sqrt ϱ) / Real.pi ^ (1 / 4 : ℝ))) :=
  ChiGnpE2E.main_thm_1_6b_width_at_17

theorem main_thm_1_6b_width_above_17 {A : ℝ} (hA : 17 < A) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j => rhoRatio (φ j) (critP A (φ j))) atTop (nhds 1) ∧
    Tendsto (fun j => sigmaOne (φ j) (critP A (φ j))) atTop atTop ∧ Tendsto (fun j => sigmaOne (φ j) (critP A (φ j)) / Real.log (φ j : ℝ) ^ ((A - 17) / 4 : ℝ)) atTop
     (nhds (Real.exp (1 / 4 : ℝ) * (Real.log (1 + 1) / Real.sqrt 1) / Real.pi ^ (1 / 4 : ℝ))) :=
  ChiGnpE2E.main_thm_1_6b_width_above_17 hA

/-! #### Theorem 1.6(a) full closure and Theorem 1.6(c) coexistence -/

theorem main_thm_1_6a_full_trichotomy (p : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ))
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4) :
    ∃ z : ℕ → ℝ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      (Tendsto (fun j => sigmaOne (φ j) (p (φ j))) atTop (nhds 0) → ∃ k : ℕ → ℕ,
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
          G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞)))
          atTop (nhds 1) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
          G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞)))
          atTop (nhds 1)) ∧
      (∀ t u : ℝ, 0 < t → Tendsto (fun j => sigmaOne (φ j) (p (φ j))) atTop (nhds t) →
        Tendsto (fun j => z (φ j) - (⌊z (φ j)⌋ : ℝ)) atTop (nhds u) → ∀ i : ℤ,
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
          (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
          (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x)) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
          (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
          (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x))) ∧
      (Tendsto (fun j => sigmaOne (φ j) (p (φ j))) atTop atTop → ∀ x : ℝ,
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
          ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / sigmaOne (φ j) (p (φ j)) ≤ x)) atTop
          (nhds (stdNormalCDF x)) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
          ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / sigmaOne (φ j) (p (φ j)) ≤ x)) atTop
          (nhds (stdNormalCDF x))) :=
  ChiGnpE2E.v51_main_thm_1_6a_full_trichotomy p hp_lo hp_hi

theorem main_thm_1_6a_full_concentration_iff (p : ℕ → ℝ) (φ : ℕ → ℕ)
    (hφ : Tendsto φ atTop atTop)
    (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ))
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4) :
    (Tendsto (fun j => sigmaOne (φ j) (p (φ j))) atTop (nhds 0) ↔
      ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) ∧
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G => G.chromaticNumber.toNat ∈ S j))
          atTop (nhds 1)) ∧
    (Tendsto (fun j => sigmaOne (φ j) (p (φ j))) atTop (nhds 0) ↔
      ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ)))
          (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (nhds 1)) :=
  ChiGnpE2E.v51_main_thm_1_6a_full_concentration_iff p φ hφ hp_lo hp_hi

theorem main_thm_1_6c_coexistence {c : ℝ} (hc2 : 2 < c) (hc4 : c ≤ 4) :
    let p : ℕ → ℝ := fun n => c / Real.log (n : ℝ)
    ∃ z : ℕ → ℝ,
      (∃ S_G : Set ℕ,
        Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => n ∈ S_G)).card : ℝ) / (N : ℝ))
          atTop (nhds (2 - 4 / c)) ∧
        Tendsto (fun n => sigmaOne n (p n)) (atTop ⊓ Filter.principal S_G) atTop ∧
        ∀ x : ℝ,
          Tendsto (fun n => gnpProb n (p n) (fun G =>
            ((G.chromaticNumber.toNat : ℝ) - z n) / sigmaOne n (p n) ≤ x))
            (atTop ⊓ Filter.principal S_G) (nhds (stdNormalCDF x)) ∧
          Tendsto (fun n => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
            ((G.chromaticNumber.toNat : ℝ) - z n) / sigmaOne n (p n) ≤ x))
            (atTop ⊓ Filter.principal S_G) (nhds (stdNormalCDF x))) ∧
      (c < 4 → ∃ S_2 : Set ℕ, ∃ k : ℕ → ℕ,
        Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => n ∈ S_2)).card : ℝ) / (N : ℝ))
          atTop (nhds (4 / c - 1)) ∧
        Tendsto (fun n => sigmaOne n (p n)) (atTop ⊓ Filter.principal S_2) (nhds 0) ∧
        Tendsto (fun n => gnpProb n (p n) (fun G =>
          G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
          (atTop ⊓ Filter.principal S_2) (nhds 1) ∧
        Tendsto (fun n => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
          G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
          (atTop ⊓ Filter.principal S_2) (nhds 1)) ∧
      (∀ x : ℝ, 0 < x → x < 1 → ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
        Tendsto (fun j => Real.log (muIndep (φ j) (p (φ j)) (alphaCut (φ j) (p (φ j)))) / Real.log (φ j : ℝ))
          atTop (nhds x) →
        Tendsto (fun j => Real.log (sigmaOne (φ j) (p (φ j))) / Real.log (φ j : ℝ))
          atTop (nhds (min x (2 - 4 / c - x) / 2))) ∧
      ((∀ x : ℝ, min x (2 - 4 / c - x) / 2 ≤ 1 / 2 - 1 / c) ∧
        0 < 1 - 2 / c ∧ 1 - 2 / c < 1 ∧
        min (1 - 2 / c) (2 - 4 / c - (1 - 2 / c)) / 2 = 1 / 2 - 1 / c ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun j => Real.log (muIndep (φ j) (p (φ j)) (alphaCut (φ j) (p (φ j)))) / Real.log (φ j : ℝ))
            atTop (nhds (1 - 2 / c)) ∧
          Tendsto (fun j => Real.log (sigmaOne (φ j) (p (φ j))) / Real.log (φ j : ℝ))
            atTop (nhds (1 / 2 - 1 / c))) :=
  ChiGnpE2E.v51_main_thm_1_6c_coexistence hc2 hc4


end PalomarChiGnpE2E
