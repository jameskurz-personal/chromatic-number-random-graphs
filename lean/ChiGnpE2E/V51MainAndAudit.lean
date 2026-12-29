module

public import ChiGnpE2E.V3MainAndAudit
public import ChiGnpE2E.Theorem16aFull
public import ChiGnpE2E.Theorem16cCoexistence
public import ChiGnpE2E.Theorem17aAttainment
public import ChiGnpE2E.Theorem17bDensityOne
public import ChiGnpE2E.Corollaries113And114

/-!
# Assembly of v5.1 Closure Theorems for `PalomarSolution` (`V51MainAndAudit`)

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Rewrites the eight v5.1 closure theorems from `Theorem16aFull`, `Theorem16cCoexistence`,
`Theorem17aAttainment`, `Theorem17bDensityOne`, and `Corollaries113And114` into the exact
`PalomarChallenge` definitional vocabulary (`v31Sigma`, `v31SigmaTot`, `v51ExtendedSigma`,
`win52P`, `critP`, `v3Mu`, `v3ACut`) so that `PalomarSolution.lean` discharges all 86 main
theorems by pure term-mode forwarding wrappers.
-/

@[expose] public section

namespace ChiGnpE2E

open scoped BigOperators Classical
open Filter Topology MeasureTheory

/-- Extended width `σ_ext` in the `PalomarChallenge` vocabulary (`v31Sigma`). -/
noncomputable def v51ExtendedSigma (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  if p n * Real.log (n : ℝ) < 1 then 0 else v31Sigma n (p n)

theorem v51ExtendedSigma_eq : v51ExtendedSigma = v3ExtendedSigma := by
  funext p n; unfold v51ExtendedSigma v3ExtendedSigma; rw [v31Sigma_eq]

/-- **Theorem 1.6(a), full unconditional trichotomy** (closing the middle `μ` band). -/
theorem v51_main_thm_1_6a_full_trichotomy (p : ℕ → ℝ)
    (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ))
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4) :
    ∃ z : ℕ → ℝ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      (Tendsto (fun j => v31Sigma (φ j) (p (φ j))) atTop (nhds 0) → ∃ k : ℕ → ℕ,
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
          G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞)))
          atTop (nhds 1) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
          G.chromaticNumber = (k j : ℕ∞) ∨ G.chromaticNumber = ((k j + 1 : ℕ) : ℕ∞)))
          atTop (nhds 1)) ∧
      (∀ t u : ℝ, 0 < t → Tendsto (fun j => v31Sigma (φ j) (p (φ j))) atTop (nhds t) →
        Tendsto (fun j => z (φ j) - (⌊z (φ j)⌋ : ℝ)) atTop (nhds u) → ∀ i : ℤ,
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
          (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
          (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x)) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
          (G.chromaticNumber.toNat : ℤ) - ⌊z (φ j)⌋ ≤ i)) atTop
          (nhds (∫ x in {x : ℝ | ⌈u + t * x⌉ ≤ i}, stdNormalPDF x))) ∧
      (Tendsto (fun j => v31Sigma (φ j) (p (φ j))) atTop atTop → ∀ x : ℝ,
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G =>
          ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / v31Sigma (φ j) (p (φ j)) ≤ x)) atTop
          (nhds (stdNormalCDF x)) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ))) (fun G =>
          ((G.chromaticNumber.toNat : ℝ) - z (φ j)) / v31Sigma (φ j) (p (φ j)) ≤ x)) atTop
          (nhds (stdNormalCDF x))) := by
  rw [v31Sigma_eq]
  exact main_thm_1_6a_full_trichotomy p hp_lo hp_hi

/-- **Theorem 1.6(a), full unconditional concentration criterion** (no restriction on `μ`). -/
theorem v51_main_thm_1_6a_full_concentration_iff (p : ℕ → ℝ) (φ : ℕ → ℕ)
    (hφ : Tendsto φ atTop atTop)
    (hp_lo : ∀ᶠ n : ℕ in atTop, 1 ≤ p n * Real.log (n : ℝ))
    (hp_hi : ∀ᶠ n : ℕ in atTop, p n * Real.log (n : ℝ) ≤ 4) :
    (Tendsto (fun j => v31Sigma (φ j) (p (φ j))) atTop (nhds 0) ↔
      ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) ∧
        Tendsto (fun j => gnpProb (φ j) (p (φ j)) (fun G => G.chromaticNumber.toNat ∈ S j))
          atTop (nhds 1)) ∧
    (Tendsto (fun j => v31Sigma (φ j) (p (φ j))) atTop (nhds 0) ↔
      ∃ (B : ℕ) (S : ℕ → Finset ℕ), (∀ j, (S j).card ≤ B) ∧
        Tendsto (fun j => gnmProb (φ j) (Nat.floor (p (φ j) * ((φ j).choose 2 : ℝ)))
          (fun G => G.chromaticNumber.toNat ∈ S j)) atTop (nhds 1)) := by
  rw [v31Sigma_eq]
  exact main_thm_1_6a_full_concentration_iff p φ hφ hp_lo hp_hi

/-- **Theorem 1.6(c), coexistence for `2 < c ≤ 4`.** -/
theorem v51_main_thm_1_6c_coexistence {c : ℝ} (hc2 : 2 < c) (hc4 : c ≤ 4) :
    let p : ℕ → ℝ := fun n => c / Real.log (n : ℝ)
    ∃ z : ℕ → ℝ,
      (∃ S_G : Set ℕ,
        Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => n ∈ S_G)).card : ℝ) / (N : ℝ))
          atTop (nhds (2 - 4 / c)) ∧
        Tendsto (fun n => v31Sigma n (p n)) (atTop ⊓ Filter.principal S_G) atTop ∧
        ∀ x : ℝ,
          Tendsto (fun n => gnpProb n (p n) (fun G =>
            ((G.chromaticNumber.toNat : ℝ) - z n) / v31Sigma n (p n) ≤ x))
            (atTop ⊓ Filter.principal S_G) (nhds (stdNormalCDF x)) ∧
          Tendsto (fun n => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
            ((G.chromaticNumber.toNat : ℝ) - z n) / v31Sigma n (p n) ≤ x))
            (atTop ⊓ Filter.principal S_G) (nhds (stdNormalCDF x))) ∧
      (c < 4 → ∃ S_2 : Set ℕ, ∃ k : ℕ → ℕ,
        Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n => n ∈ S_2)).card : ℝ) / (N : ℝ))
          atTop (nhds (4 / c - 1)) ∧
        Tendsto (fun n => v31Sigma n (p n)) (atTop ⊓ Filter.principal S_2) (nhds 0) ∧
        Tendsto (fun n => gnpProb n (p n) (fun G =>
          G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
          (atTop ⊓ Filter.principal S_2) (nhds 1) ∧
        Tendsto (fun n => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
          G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
          (atTop ⊓ Filter.principal S_2) (nhds 1)) ∧
      (∀ x : ℝ, 0 < x → x < 1 → ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
        Tendsto (fun j => Real.log (v3Mu (φ j) (p (φ j)) (v3ACut (φ j) (p (φ j)))) / Real.log (φ j : ℝ))
          atTop (nhds x) →
        Tendsto (fun j => Real.log (v31Sigma (φ j) (p (φ j))) / Real.log (φ j : ℝ))
          atTop (nhds (min x (2 - 4 / c - x) / 2))) ∧
      ((∀ x : ℝ, min x (2 - 4 / c - x) / 2 ≤ 1 / 2 - 1 / c) ∧
        0 < 1 - 2 / c ∧ 1 - 2 / c < 1 ∧
        min (1 - 2 / c) (2 - 4 / c - (1 - 2 / c)) / 2 = 1 / 2 - 1 / c ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun j => Real.log (v3Mu (φ j) (p (φ j)) (v3ACut (φ j) (p (φ j)))) / Real.log (φ j : ℝ))
            atTop (nhds (1 - 2 / c)) ∧
          Tendsto (fun j => Real.log (v31Sigma (φ j) (p (φ j))) / Real.log (φ j : ℝ))
            atTop (nhds (1 / 2 - 1 / c))) := by
  rw [v31Sigma_eq]
  exact main_thm_1_6c_coexistence hc2 hc4

/-- **Theorem 1.7(a), attainment of both extreme exponents for `p(n) = c / ln n` (`c > 4`).** -/
theorem v51_main_thm_1_7a_exponents_log {c : ℝ} (hc4 : 4 < c) :
    let p : ℕ → ℝ := fun n => c / Real.log (n : ℝ)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 4 - 1 / c - ε) ≤ v31SigmaTot n (p n) ∧
      v31SigmaTot n (p n) ≤ (n : ℝ) ^ (1 / 2 - 1 / c + ε)) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => Real.log (v31SigmaTot (φ k) (p (φ k))) / Real.log (φ k : ℝ))
        atTop (nhds (1 / 2 - 1 / c))) ∧
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k => Real.log (v31SigmaTot (ψ k) (p (ψ k))) / Real.log (ψ k : ℝ))
        atTop (nhds (1 / 4 - 1 / c))) := by
  rw [v31SigmaTot_eq]
  exact main_thm_1_7a_exponents_log hc4

/-- **Theorem 1.7(a), attainment of both extreme exponents for `p(n) = (ln n)^{-γ}` (`0 < γ < 1`).** -/
theorem v51_main_thm_1_7a_exponents_rpow {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let p : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ (-γ)
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 4 - ε) ≤ v31SigmaTot n (p n) ∧
      v31SigmaTot n (p n) ≤ (n : ℝ) ^ (1 / 2 + ε)) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => Real.log (v31SigmaTot (φ k) (p (φ k))) / Real.log (φ k : ℝ))
        atTop (nhds (1 / 2))) ∧
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k => Real.log (v31SigmaTot (ψ k) (p (ψ k))) / Real.log (ψ k : ℝ))
        atTop (nhds (1 / 4))) := by
  rw [v31SigmaTot_eq]
  exact main_thm_1_7a_exponents_rpow hγ0 hγ1

/-- **Theorem 1.7(b), natural-density-one Gaussian law for every fixed `A' : ℝ`.** -/
theorem v51_main_thm_1_7b_density_one (A' : ℝ) :
    ∃ (S : Set ℕ) (z : ℕ → ℝ),
      Tendsto (fun X : ℕ => (((Finset.range X).filter (fun n => n ∈ S)).card : ℝ) / (X : ℝ))
        atTop (nhds 1) ∧
      Tendsto (fun n => v31SigmaTot n (win52P A' n)) (atTop ⊓ Filter.principal S) atTop ∧
      (∀ x : ℝ,
        Tendsto (fun n => gnpProb n (win52P A' n) (fun G =>
          (G.chromaticNumber.toNat : ℝ) ≤ z n + x * v31SigmaTot n (win52P A' n)))
          (atTop ⊓ Filter.principal S) (nhds (stdNormalCDF x)) ∧
        Tendsto (fun n => gnmProb n (Nat.floor (win52P A' n * (n.choose 2 : ℝ))) (fun G =>
          (G.chromaticNumber.toNat : ℝ) ≤ z n + x * v31SigmaTot n (win52P A' n)))
          (atTop ⊓ Filter.principal S) (nhds (stdNormalCDF x))) := by
  rw [v31SigmaTot_eq]
  exact main_thm_1_7b_density_one A'

/-- **Corollary 1.13, all sequences up to `4 / ln n`.** -/
theorem v51_main_cor_1_13_all_sequences_up_to_4 :
    (∀ p : ℕ → ℝ,
      (∀ᶠ n : ℕ in atTop, 0 ≤ p n) →
      (∀ᶠ n : ℕ in atTop, p n ≤ 4 / Real.log (n : ℝ)) →
      (Tendsto (v51ExtendedSigma p) atTop (nhds 0) →
        (∃ k : ℕ → ℕ, Tendsto (fun n : ℕ => gnpProb n (p n) (fun G =>
          G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞)))
          atTop (nhds 1)) ∧
        (∃ k' : ℕ → ℕ, Tendsto (fun n : ℕ => gnmProb n (Nat.floor (p n * (n.choose 2 : ℝ))) (fun G =>
          G.chromaticNumber = (k' n : ℕ∞) ∨ G.chromaticNumber = ((k' n + 1 : ℕ) : ℕ∞)))
          atTop (nhds 1))) ∧
      (¬ Tendsto (v51ExtendedSigma p) atTop (nhds 0) →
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
          (fun G => G.chromaticNumber.toNat ∈ S n)) atTop (nhds 1))) := by
  rw [v51ExtendedSigma_eq]
  exact main_cor_1_13_all_sequences_up_to_4

/-- **Corollary 1.14, ordinary versus equitable colouring for fixed `c > 2`.** -/
theorem v51_main_cor_1_14_ordinary_vs_equitable {c : ℝ} (hc2 : 2 < c) :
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
        y ≤ (G.chromaticNumber.toNat : ℝ) ∧ (G.chromaticNumber.toNat : ℝ) ≤ y + ℓ) ≤ ε) :=
  main_cor_1_14_ordinary_vs_equitable hc2

end ChiGnpE2E
