module

public import ChiGnpE2E.V3TwoLayerFluct
public import ChiGnpE2E.V3TwoLayerCenter
import Mathlib.Tactic

/-!
# Corridor Interface (`V3CorrDefs`)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Definitions and seams for Theorems 1.9-1.12 of Paper 13 v4 (Sections 13-17), the range
`c / log log n ≤ p ≤ 1 - e^{-1/6}`, that is `6 ≤ H ≤ C log L`.

A *seam* is a `Prop`-valued definition. The module named in its docstring proves it, and the
assembly module takes it as a hypothesis, so that no file contains an unproved declaration.

Two conventions differ from the paper and are harmless:
* the saddle `v3SInt` of v3 also allows classes of size `0`, which the paper omits in Section 13;
  this changes a saddle weight by a factor `1 + o(1)`;
* the number of colours `k` is always a natural number. The centre `center` is the zero of the
  piecewise linear interpolation of `k ↦ E[F_k]`.
-/

@[expose] public section

namespace ChiGnpE2E.Corr

open Finset
open scoped BigOperators Classical

/-! ### Part 1: Sizes, labels, cutoffs and weights (Section 13.1) -/

/-- The cap `d = a - 3` on the residual classes. -/
noncomputable def cap (n : ℕ) (p : ℝ) : ℕ := v3ACut n p - 3

/-- The candidate labels: vertex sets of size `a`, `a - 1` or `a - 2`. -/
noncomputable def labels (n a : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powersetCard a ∪ Finset.univ.powersetCard (a - 1)
    ∪ Finset.univ.powersetCard (a - 2)

/-- `ν(H) = min(H^{-4}, 0.00098 / H)`. -/
noncomputable def nu (H : ℝ) : ℝ := min (1 / H ^ 4) (98 / (100000 * H))

/-- The defining cutoff `m_* = ⌊n / (s₀ H⁴)⌋`. -/
noncomputable def mStar (n : ℕ) (p : ℝ) : ℕ := ⌊(n : ℝ) / (v3S0 n p * (v3H p) ^ 4)⌋₊

/-- The auxiliary cutoff `m₀ = ⌊n ν / s₀⌋`. -/
noncomputable def m0 (n : ℕ) (p : ℝ) : ℕ := ⌊(n : ℝ) * nu (v3H p) / v3S0 n p⌋₊

/-- The weight `w_M = exp(S_d(|V(M)|, k - |M|))` of a matching. -/
noncomputable def wt (n k : ℕ) (p : ℝ) (M : Finset (Finset (Fin n))) : ℝ :=
  Real.exp (v3SInt (cap n p) (v3q p) (n - (matchingVerts M).card) (k - M.card))

/-- The labels available in `G`. -/
noncomputable def avail (n : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : Finset (Finset (Fin n)) :=
  (labels n (v3ACut n p)).filter (isIndepSet G)

/-- `𝔉_k(G)`: logarithm of the matching sum with cutoff `m_*`. -/
noncomputable def F (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  Real.log (flZ (mStar n p) (wt n k p) (avail n p G))

/-- `𝔉_k^∘(G)`: logarithm of the matching sum with cutoff `m₀`. -/
noncomputable def Phi (n k : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  Real.log (flZ (m0 n p) (wt n k p) (avail n p G))

theorem wt_pos (n k : ℕ) (p : ℝ) (M : Finset (Finset (Fin n))) : 0 < wt n k p M :=
  Real.exp_pos _

theorem mem_labels {n a : ℕ} {W : Finset (Fin n)} :
    W ∈ labels n a ↔ W.card = a ∨ W.card = a - 1 ∨ W.card = a - 2 := by
  simp [labels, Finset.mem_powersetCard]

theorem card_le_of_mem_labels {n a : ℕ} {W : Finset (Fin n)} (h : W ∈ labels n a) :
    W.card ≤ a := by
  rcases mem_labels.mp h with h | h | h <;> omega

theorem nu_pos {H : ℝ} (hH : 0 < H) : 0 < nu H := by
  unfold nu; exact lt_min (by positivity) (by positivity)

theorem m0_le_mStar {n : ℕ} {p : ℝ} (hs : 0 < v3S0 n p) (hH : 0 < v3H p) :
    m0 n p ≤ mStar n p := by
  unfold m0 mStar
  refine Nat.floor_le_floor ?_
  have h1 : nu (v3H p) ≤ 1 / v3H p ^ 4 := min_le_left _ _
  calc (n : ℝ) * nu (v3H p) / v3S0 n p ≤ (n : ℝ) * (1 / v3H p ^ 4) / v3S0 n p := by gcongr
    _ = (n : ℝ) / (v3S0 n p * v3H p ^ 4) := by field_simp

/-- `𝔉_k ≥ 𝔉_k^∘` pointwise. -/
theorem Phi_le_F {n k : ℕ} {p : ℝ} (hs : 0 < v3S0 n p) (hH : 0 < v3H p)
    (G : SimpleGraph (Fin n)) : Phi n k p G ≤ F n k p G := by
  unfold Phi F
  refine Real.log_le_log (flZ_pos (wt_pos n k p) _) ?_
  unfold flZ
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun M _ _ => (wt_pos n k p M).le
  intro M hM
  rw [mem_matchingsIn_iff] at hM ⊢
  exact ⟨hM.1, hM.2.1, hM.2.2.trans (m0_le_mStar hs hH)⟩

/-! ### Part 2: Coefficients, prices and scales -/

/-- `ρ_u = z π_u / μ_u` at the tilt with cap `h` and mean `n / z`; `z` may be real. -/
noncomputable def rhoCap (h n : ℕ) (z p : ℝ) (u : ℕ) : ℝ :=
  z * v3PiExtrap h (v3q p) ((n : ℝ) / z) u / v3Mu n p u

/-- `ρ_u`, with the cap `d = a - 3`. -/
noncomputable def rho (n : ℕ) (z p : ℝ) (u : ℕ) : ℝ := rhoCap (cap n p) n z p u

/-- `Q_u(X) = (|X|)_u / (n)_u`, as a function of `x = |X|`. -/
noncomputable def Qfit (n x u : ℕ) : ℝ := (x.descFactorial u : ℝ) / (n.descFactorial u : ℝ)

/-- The price `P_u = log(1 + 2 ρ_u max_M Q_u(V(M))^{-1})` of a label of size `u`; the maximum is
attained by `m₀` labels of size `a`. -/
noncomputable def price (n k : ℕ) (p : ℝ) (u : ℕ) : ℝ :=
  Real.log (1 + 2 * rho n k p u * (Qfit n (n - v3ACut n p * m0 n p) u)⁻¹)

/-- `A = (∑_{u ∈ {a, a-1}} μ_u log²(1 + ρ_u))^{1/2}` at the real parameter `z`; the choice
`h = a - 3` gives `A` and `h = a - 1` gives `Â`. -/
noncomputable def scaleA (h n : ℕ) (z p : ℝ) : ℝ :=
  Real.sqrt (∑ u ∈ {v3ACut n p, v3ACut n p - 1},
    v3Mu n p u * Real.log (1 + rhoCap h n z p u) ^ 2)

/-- The centre `z_n`: the zero in the band of the interpolated mean of `𝔉_k`. -/
noncomputable def center (K₀ : ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  if h : ∃ z : ℝ, 0 < z ∧ |(n : ℝ) / z - v3S0 n p| ≤ K₀ * Real.log (v3L n) / v3L n ∧
      v3Pwl (fun k => gnpExp n p (F n k p)) z = 0
  then h.choose else 0

/-! ### Part 3: Standing hypotheses and the saddle seam (module `V3CorrSaddle`) -/

/-- Standing hypotheses of Sections 13-17. The bound `6 ≤ H` in `hH` is the only place where the
constant `6` enters the interface. -/
structure Reg (L₀ C K₀ : ℝ) (n k : ℕ) (p : ℝ) : Prop where
  hL : L₀ ≤ v3L n
  hp0 : 0 < p
  hp1 : p < 1
  hH : 6 ≤ v3H p
  hHhi : v3H p ≤ C * Real.log (v3L n)
  hk : 1 ≤ k
  band : |(n : ℝ) / k - v3S0 n p| ≤ K₀ * Real.log (v3L n) / v3L n

/-- What the later modules use from Lemmas 13.1-13.3. The numbers `1.003` and `0.003` are the
paper's `1 + κ + o(1)` and `κ + o(1)` with `κ = 0.002`. -/
structure SaddleFacts (n k : ℕ) (p : ℝ) : Prop where
  /-- (138): matchings shorten the residual classes by at most `0.011`. -/
  shift : ∀ M ∈ matchingsIn (mStar n p + 1) (labels n (v3ACut n p)),
    ((n - (matchingVerts M).card : ℕ) : ℝ) / ((k - M.card : ℕ) : ℝ) ≤ (n : ℝ) / k ∧
    (n : ℝ) / k - 11 / 1000 ≤ ((n - (matchingVerts M).card : ℕ) : ℝ) / ((k - M.card : ℕ) : ℝ)
  /-- (144): insertion of a label, with a factor `2` to spare. -/
  insert : ∀ M ∈ matchingsIn (mStar n p) (labels n (v3ACut n p)), ∀ W ∈ labels n (v3ACut n p),
    (∀ U ∈ M, Disjoint U W) → M.card + 1 ≤ mStar n p →
    rho n k p W.card / 2 * wt n k p M
        ≤ Qfit n (n - (matchingVerts M).card) W.card * wt n k p (insert W M) ∧
    Qfit n (n - (matchingVerts M).card) W.card * wt n k p (insert W M)
        ≤ 2 * rho n k p W.card * wt n k p M
  /-- The residual vertex sets are large enough for all falling factorials used. -/
  room : 2 * (v3ACut n p * (m0 n p + 1)) ≤ n ∧ 1 ≤ m0 n p
  /-- (146): price bounds. -/
  priceL : ∀ u ∈ ({v3ACut n p, v3ACut n p - 1, v3ACut n p - 2} : Finset ℕ),
    0 ≤ price n k p u ∧ price n k p u ≤ 3 * v3L n ∧
    v3Mu n p u * price n k p u ≤ (n : ℝ) ^ (1003 / 1000 : ℝ)
  /-- (147): the cutoff changes the mean by at most `exp(-0.1 m₀)`. -/
  cutoff : gnpExp n p (fun G => F n k p G - Phi n k p G) ≤ Real.exp (-(m0 n p : ℝ) / 10)

/-- **Seam of module 1** (`V3CorrSaddle`): Lemmas 13.1-13.3. -/
def SeamSaddle : Prop :=
  ∀ C K₀ : ℝ, 0 < C → 0 < K₀ → ∃ L₀ : ℝ, ∀ (n k : ℕ) (p : ℝ), Reg L₀ C K₀ n k p →
    SaddleFacts n k p

/-! ### Part 4: Rows, hits and replacement (module `V3CorrReplace`, Section 14)

Lemma 14.1 has no seam: it is a statement about arbitrary rows and functionals, and later modules use
the theorems `pin_bound`, `two_row_replace` and `two_row_replace_pinned` directly. -/

/-- A *row*: the active pairs `act`, their two names, and the class of each slot. A permutation
`π` of `α` places the name `x` in the slot `π x`. -/
structure Row (ι α κ : Type*) where
  act : Finset ι
  fst : ι → α
  snd : ι → α
  cls : α → κ

variable {ι α κ : Type*}

/-- The tests in `A` that are hit by `π`: both names lie in one class. -/
noncomputable def Row.hits (R : Row ι α κ) (A : Finset ι) (π : Equiv.Perm α) : Finset ι :=
  A.filter (fun g => R.cls (π (R.fst g)) = R.cls (π (R.snd g)))

/-- The tests in `A` that involve no name of `X`. -/
noncomputable def Row.omit (R : Row ι α κ) (X : Finset α) (A : Finset ι) : Finset ι :=
  A.filter (fun g => R.fst g ∉ X ∧ R.snd g ∉ X)

/-- Admissible rows: distinct pairs of distinct names, classes of size at most `a`, and incident
weight at most `Δ` at every name. -/
structure Row.Ok [Fintype α] (R : Row ι α κ) (a : ℕ) (Δ : ℝ) (h : ι → ℝ) : Prop where
  ne : ∀ g ∈ R.act, R.fst g ≠ R.snd g
  inj : ∀ g ∈ R.act, ∀ g' ∈ R.act, s(R.fst g, R.snd g) = s(R.fst g', R.snd g') → g = g'
  size : ∀ c, (Finset.univ.filter fun s => R.cls s = c).card ≤ a
  deg : ∀ x, ∑ g ∈ R.act.filter (fun g => R.fst g = x ∨ R.snd g = x), h g ≤ Δ

/-- The marginal hit probability `f = ∑_j B_{t_j} / B_v` of a row. -/
noncomputable def Row.marg [Fintype α] (R : Row ι α κ) : ℝ :=
  ((Finset.univ.filter fun s : α × α => s.1 ≠ s.2 ∧ R.cls s.1 = R.cls s.2).card : ℝ)
    / ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))

/-- Hypotheses (154) and (156) on the functional `K`: positive, decreasing with one-step relative
loss at most `h_e`, and mixed differences at most `C h_e h_g K`. -/
structure MixedHyp (K : Finset ι → ℝ) (h : ι → ℝ) (C : ℝ) : Prop where
  pos : ∀ S, 0 < K S
  h0 : ∀ e, 0 ≤ h e
  h1 : ∀ e, h e ≤ 1
  hC : 0 ≤ C
  anti : ∀ S e, K (insert e S) ≤ K S
  step : ∀ S e, K S - K (insert e S) ≤ h e * K S
  mixed : ∀ S e g, e ≠ g →
    |(K (insert g S) - K (insert e (insert g S))) - (K S - K (insert e S))| ≤ C * h e * h g * K S

/-- Permutations compatible with a set `P` of pins `(name, slot)`. -/
noncomputable def pinned [Fintype α] (P : Finset (α × α)) : Finset (Equiv.Perm α) :=
  Finset.univ.filter fun π => ∀ c ∈ P, π c.1 = c.2

/-- Average over the permutations compatible with `P`. -/
noncomputable def pavg [Fintype α] (P : Finset (α × α)) (f : Equiv.Perm α → ℝ) : ℝ :=
  (∑ π ∈ pinned P, f π) / ((pinned P).card : ℝ)

/-- Pins are compatible if their names are distinct and their slots are distinct. -/
def Compat (P : Finset (α × α)) : Prop :=
  Set.InjOn Prod.fst (P : Set (α × α)) ∧ Set.InjOn Prod.snd (P : Set (α × α))

/-! ### Part 5: The artificial menu (Lemma 14.2) -/

/-- Edges of `G` inside `W`. -/
noncomputable def edgesIn {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) := indepEdges W ∩ G.edgeFinset

/-- The artificial menu after the deletion of `S`: labels of `Λ` with no edge of `G`, and labels
whose *unique* edge of `G` lies in `S`. -/
noncomputable def menu {n : ℕ} (Λ : Finset (Finset (Fin n))) (G : SimpleGraph (Fin n))
    (S : Finset (Sym2 (Fin n))) : Finset (Finset (Fin n)) :=
  Λ.filter fun W => edgesIn G W = ∅ ∨ ∃ e ∈ S, edgesIn G W = {e}

/-- `u_e`: the total price of the labels with unique defect `e`. -/
noncomputable def defectPrice {n : ℕ} (Λ : Finset (Finset (Fin n))) (G : SimpleGraph (Fin n))
    (P : Finset (Fin n) → ℝ) (e : Sym2 (Fin n)) : ℝ :=
  ∑ W ∈ Λ.filter (fun W => edgesIn G W = {e}), P W

/-- `h_e = min(1, 2 u_e)`. -/
noncomputable def hwt {n : ℕ} (Λ : Finset (Finset (Fin n))) (G : SimpleGraph (Fin n))
    (P : Finset (Fin n) → ℝ) (e : Sym2 (Fin n)) : ℝ := min 1 (2 * defectPrice Λ G P e)

/-- `K(S) = (R₁(S) + B)^{-i}`. -/
noncomputable def recip {n : ℕ} (m : ℕ) (w : Finset (Finset (Fin n)) → ℝ)
    (Λ : Finset (Finset (Fin n))) (G : SimpleGraph (Fin n)) (B : ℝ) (i : ℕ)
    (S : Finset (Sym2 (Fin n))) : ℝ := ((flZ m w (menu Λ G S) + B) ^ i)⁻¹

/-- **Seam of module 2** (`V3CorrReplace`, Lemma 14.2): the reciprocal of the matching sum has
mixed differences bounded with constant `8`. -/
def SeamMixed : Prop :=
  ∀ (n k : ℕ) (p : ℝ), SaddleFacts n k p → m0 n p ≤ mStar n p →
    ∀ (G : SimpleGraph (Fin n)) (B : ℝ) (i : ℕ), 0 < B → 1 ≤ i → i ≤ 2 →
      MixedHyp (recip (m0 n p) (wt n k p) (labels n (v3ACut n p)) G B i)
        (hwt (labels n (v3ACut n p)) G (fun W => price n k p W.card)) 8

/-! ### Part 6: Near pairs (module `V3CorrNear`, Lemma 15.4) -/

/-- Pairs inside the classes of a partition. -/
noncomputable def partE {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Finset (Sym2 (Fin n)) := matchingEdges P.parts

/-- Number of vertices in the intersections of size at least `t` of two partitions. -/
noncomputable def bigMass {n : ℕ} (t : ℝ) (P Q : Finpartition (Finset.univ : Finset (Fin n))) : ℕ :=
  ∑ A ∈ P.parts, ∑ B ∈ Q.parts, if t ≤ ((A ∩ B).card : ℝ) then (A ∩ B).card else 0

/-- Two partitions into `l` classes are *near* if intersections of size at least `0.85 n / l` cover
more than `0.9 n` vertices. -/
def Near {n : ℕ} (l : ℕ) (P Q : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  (9 / 10 : ℝ) * n < (bigMass (85 / 100 * ((n : ℝ) / l)) P Q : ℝ)

/-- Numerical hypotheses of Lemma 15.4. `A₀` bounds the class sizes. -/
structure NearReg (n l A₀ : ℕ) (q : ℝ) : Prop where
  hlog : (10 : ℝ) ^ 12 ≤ Real.log l
  hAs : (A₀ : ℝ) ≤ (1 + 1 / 10 ^ 6) * ((n : ℝ) / l)
  hAl : (A₀ : ℝ) ≤ Real.exp (Real.log l / 1000)
  hq0 : 0 < q
  hq1 : q ≤ 1 / 6
  hqs : |q * ((n : ℝ) / l) - 2 * Real.log l| ≤ 1 / 1000

/-- A partition into `l` classes of size between `c n / l` and `A₀`, with the exponential moment
(152). -/
structure NearClass {n : ℕ} (l A₀ : ℕ) (q c : ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Prop where
  card : P.parts.card = l
  lo : ∀ A ∈ P.parts, c * ((n : ℝ) / l) ≤ (A.card : ℝ)
  hi : ∀ A ∈ P.parts, A.card ≤ A₀
  mom : ∑ A ∈ P.parts, Real.exp (4 * q * max ((n : ℝ) / l - A.card) 0) ≤ 5 * l

/-- **Seam of module 5** (`V3CorrNear`, Lemma 15.4): the sum over the unordered partitions near a
fixed one. The fixed partition needs classes of size at least `0.99 s`; the partitions summed over
need `(1 - 10^{-6}) s`, which every rounded histogram satisfies for large `n`. -/
def SeamNear : Prop :=
  ∀ (n l A₀ : ℕ) (q : ℝ), NearReg n l A₀ q →
    ∀ P₀ : Finpartition (Finset.univ : Finset (Fin n)), NearClass l A₀ q (99 / 100) P₀ →
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
          NearClass l A₀ q (1 - 1 / 10 ^ 6) P ∧ Near l P₀ P),
        Real.exp (-q * ((partE P \ partE P₀).card : ℝ)) ≤ Real.exp (30 * ((n : ℝ) / l))

/-! ### Part 7: Independent lists (module `V3CorrLists`, Lemma 16.1) -/

/-- Expectation when each label of size `u ∈ {a, a-1, a-2}` is present independently with its
marginal probability `(1 - p)^{C(u, 2)}`. -/
noncomputable def listExp (n : ℕ) (p : ℝ) (f : Finset (Finset (Fin n)) → ℝ) : ℝ :=
  let a := v3ACut n p
  powersetExp (Finset.univ.powersetCard a) ((1 - p) ^ a.choose 2) fun X =>
    powersetExp (Finset.univ.powersetCard (a - 1)) ((1 - p) ^ (a - 1).choose 2) fun Y =>
      powersetExp (Finset.univ.powersetCard (a - 2)) ((1 - p) ^ (a - 2).choose 2) fun Z =>
        f (X ∪ Y ∪ Z)

/-- **Seam of module 6** (`V3CorrLists`, (184)): transfer to independent lists, for test functions
with `|g'| ≤ c₁` and `|g''| ≤ c₂`. The exponent `0.005` is the paper's `2κ + o(1)`. -/
def SeamTransfer : Prop :=
  ∀ C K₀ : ℝ, 0 < C → 0 < K₀ → ∃ L₀ : ℝ, ∀ (n k : ℕ) (p : ℝ), Reg L₀ C K₀ n k p →
    ∀ (g : ℝ → ℝ) (c₁ c₂ : ℝ), ContDiff ℝ 2 g → (∀ x, |deriv g x| ≤ c₁) →
      (∀ x, |deriv (deriv g) x| ≤ c₂) →
      |gnpExp n p (fun G => g (Phi n k p G))
          - listExp n p (fun X => g (Real.log (flZ (m0 n p) (wt n k p) X)))|
        ≤ (c₁ + c₂) * (n : ℝ) ^ (5 / 1000 : ℝ)

/-! ### Part 8: Final statements (module `V3CorrMain`) -/

/-- **Lower bound in Theorem 1.9 at the auxiliary cutoff**, the outcome of the second moment
(Sections 14 and 15). -/
def SeamExist : Prop :=
  ∀ C K₀ ε : ℝ, 0 < C → 0 < K₀ → 0 < ε → ∃ L₀ : ℝ, ∀ (n k : ℕ) (p : ℝ), Reg L₀ C K₀ n k p →
    gnpProb n p (fun G => (v3L n) ^ 12 - 1 ≤ Phi n k p G) - ε
      ≤ gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞))

/-- **Theorem 1.9** (Theorem A), for all band constants `K₀` above some `K`. -/
def StmtA : Prop :=
  ∀ c : ℝ, 0 < c → ∃ K : ℝ, ∀ K₀ ≥ K, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ,
    c / Real.log (Real.log n) ≤ p → p ≤ 1 - Real.exp (-1 / 6) → ∀ k : ℕ, 1 ≤ k →
    |(n : ℝ) / k - v3S0 n p| ≤ K₀ * Real.log (v3L n) / v3L n →
    gnpProb n p (fun G => (v3L n) ^ 12 ≤ F n k p G) - ε
        ≤ gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞)) ∧
    gnpProb n p (fun G => G.chromaticNumber ≤ (k : ℕ∞))
        ≤ gnpProb n p (fun G => -(v3L n) ^ 12 ≤ F n k p G) + ε

/-- The hypotheses of `StmtA` give `Reg`: the condition `p ≤ 1 - e^{-1/6}` is `6 ≤ H`. -/
theorem six_le_v3H {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 - Real.exp (-1 / 6)) : 6 ≤ v3H p := by
  have h1 : Real.exp (-1 / 6) ≤ 1 - p := by linarith
  have h2 : -1 / 6 ≤ Real.log (1 - p) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h1)]; exact h1
  have h3 : Real.log (1 - p) < 0 := Real.log_neg (lt_of_lt_of_le (Real.exp_pos _) h1) (by linarith)
  unfold v3H v3q
  rw [le_div_iff₀ (by linarith)]
  linarith

end ChiGnpE2E.Corr
