# ChiGnpE2E + ChiGnpPHalf + ChiGnp: The Chromatic Number of Random Graphs in Lean 4

A Lean 4.37.0 and Mathlib formalization for the paper [*Fluctuations, Phase Transitions, and Limit Laws for the Chromatic Number of Random Graphs*](../paper/paper.pdf) by James Kurz (`james.kurz@gmail.com`, [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)).

## Verify the Lean proof in one command

```bash
git clone https://github.com/jameskurz-personal/chromatic-number-random-graphs.git
cd chromatic-number-random-graphs
./verify_all.sh --lean-fast    # Six targets and 88 named axiom reports
cd lean && ./verify_all.sh     # Full 5-gate audit across every module
```

| Gate | What runs | What it establishes |
| :--- | :--- | :--- |
| 1. Sources | A scan of every file with comments removed | Lean 4.37.0 is pinned. No proof file contains `sorry`, `axiom` or `native_decide`. Every file is a `module`, and none is left out of the build |
| 2. Build | `lake build --wfail` | The whole library compiles from source with zero warnings |
| 3. Kernel replay | `leanchecker` on every module | The kernel accepts every declaration again, read back from the compiled files |
| 4. Axioms | `#print axioms`, then `tools/AxiomSweep.lean` | Every named theorem and every constant reachable from the library uses only `propext`, `Classical.choice` and `Quot.sound` |
| 5. Statements | `tools/KernelCompare.lean` | The 86 theorems in `PalomarSolution.lean` and all their definitions agree exactly with `PalomarChallenge.lean` |

The package has 239 library and audit files (`288,233` lines, excluding the 2 standalone runners in `tools/`; 241 Lean files and `288,391` lines total): `ChiGnpE2E` (`213` proof modules, `86` main theorems in `PalomarChallenge.lean`), `ChiGnpPHalf` (`7` proof modules, `59` audited flagship theorems covering the Section 18 analytic core), and `ChiGnp` (`3` proof modules: `PhaseDiagramAllP.lean`, `3,077` lines, `25` audited flagship theorems for Section 19; `V62AllPBounds.lean`, `537` lines, `40` audited flagship theorems for Sections 24–26; and `V7BoundaryBounds.lean`, `660` lines, `23` audited flagship theorems for Sections 30–33), plus root, solution, and audit files (`4,498` distinct audit targets in total). The full audit prints a table with the result and time of each gate, and exits `0` only if all five pass. A missing tool, module or theorem counts as a failure. Logs are in `.lake/verify/`. The [`verify_all.sh`](../verify_all.sh) one folder up runs the paper's Python checks as well.

**Requirements:** [elan](https://github.com/leanprover/elan), git and Python 3. Mathlib is downloaded from its official build cache. The earlier version, about 91,000 lines, took 82 minutes to build on a standard GitHub runner. This one is larger, so plan for several hours.

| Option | Use |
| :--- | :--- |
| `--skip-build` | Repeat the audit on an existing build. Lake first confirms that the build matches the sources |
| `--keep-build` | Resume an interrupted build instead of starting again |
| `--build-only` | Stop after gate 2. The CI uses this to split the work into two jobs |
| `--jobs N` | Limit the number of threads. Use a small number if memory is short |

## Five-minute statement check

The kernel checks the proofs. A reader still has to check that the statements say the right thing, and that does not require reading any proof. Open [`PalomarChallenge.lean`](PalomarChallenge.lean). It imports only Mathlib and leaves every theorem open with `sorry` on purpose, so nothing in it depends on this library.

**1. The random graphs (one minute).** Find [`gnpWeight`](PalomarChallenge.lean#L44), [`gnpProb`](PalomarChallenge.lean#L45) and [`gnmProb`](PalomarChallenge.lean#L51). A graph is Mathlib's `SimpleGraph (Fin n)`. The probability of an event in $G(n,p)$ is the sum of $p^{e(G)}(1-p)^{\binom{n}{2}-e(G)}$ over the graphs in the event. In $G(n,m)$ it is a count divided by $\binom{\binom{n}{2}}{m}$.

**2. The first window (one minute).** Find [`critP`](PalomarChallenge.lean#L156). It is $p = \frac{1}{\ln n}\left(2 + A\frac{\ln\ln n}{\ln n}\right)$.

**3. Two theorems (three minutes).** Read [`main_cor_1_2_zero_gap`](PalomarChallenge.lean#L377), then this one:

```lean
theorem main_thm_1_6b_below_17 {A : ℝ} (hA : A < 17) : ∃ k : ℕ → ℕ,
    Tendsto (fun n : ℕ => gnpProb n (critP A n) (fun G =>
      G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞))) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ => gnmProb n (Nat.floor (critP A n * (n.choose 2 : ℝ))) (fun G =>
      G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞))) atTop (nhds 1)
```

In words: for every $A < 17$ there is one sequence $k(n)$ such that, in both models, the chromatic number is $k(n)$ or $k(n)+1$ with probability tending to $1$.

**With more time,** read [`main_thm_1_6b_at_17`](PalomarChallenge.lean#L644) and [`main_thm_1_6b_above_17`](PalomarChallenge.lean#L658) for the other side of the cutoff, [`main_thm_1_7b_cutoff_52`](PalomarChallenge.lean#L734) for the second window, and [`main_thm_1_12_threshold_two`](PalomarChallenge.lean#L949) for the change at $2/\ln\ln n$. These use further definitions, such as [`sigmaOne`](PalomarChallenge.lean#L150) and [`sigmaTot`](PalomarChallenge.lean#L152), which are in the same file.

## From theorem to declaration

All names are in the namespace `PalomarChiGnpE2E`. The statements are in `PalomarChallenge.lean`, and `PalomarSolution.lean` proves each one by a direct reference to the library.

| Paper | Declarations |
| :--- | :--- |
| Theorem 1.1, two explicit values up to $2/\ln n$ | (a) `main_thm_1_1a_common_center`, `main_thm_1_1_gnm`<br>(b) `main_thm_1_1b_gnm_ae_one_point`<br>(c) `main_thm_1_1c_gnp_ae_one_point_poly`, `main_thm_1_1c_gnp_ae_one_point_log` |
| Corollary 1.2, every sequence below $2/\ln n$ | `main_cor_1_2_zero_gap` |
| Theorem 1.3, breakdown of moment methods | (1) `main_thm_1_3_part1_gnp`, `main_thm_1_3_part1_gnm`<br>(2) `main_thm_1_3_part2_gnp`, `main_thm_1_3_part2_gnm`<br>(3) `main_thm_1_3_part3_below`, `main_thm_1_3_part3_above`, `main_thm_1_3_part3_full`<br>(4) `main_thm_1_3_part4_gt_four_gnp`, `main_thm_1_3_part4_density_gnp`, `main_thm_1_3_part4_ratio_and_gt_four_gnp`, `main_thm_1_3_part4_explicit_exact_density_gnp`, `main_thm_1_3_part4_exact_density_gnp`<br>Auxiliary: `fejer_equidistribution_asymp_antitone`, `alpha0Seq_fract_exact_density` |
| Theorem 1.4, equitable colourings | (a) `main_thm_1_4a_equitable_common_center`, `main_thm_1_4a_equitable_gnm`<br>(b) `main_thm_1_4b_equitable_gnm_ae_one_point`, `main_thm_1_4b_equitable_gnp_ae_one_point_poly`, `main_thm_1_4b_equitable_gnp_ae_one_point_log`, `main_thm_1_4b_equitable_gnp_ae_one_point_log_sharp`<br>(c) `main_thm_1_4c_separation_gnp_gnm` |
| Theorem 1.5(1), number of colourings | `main_thm_1_5_1_lln_uniform_gnm`, `main_thm_1_5_1_cond_lln_gnp`, `main_thm_1_5_1_cond_lln_gnp_complete`, `main_thm_1_5_1_lognormal_clt_and_uncond_failure_gnp`, `main_thm_1_5_1_lognormal_clt_and_uncond_failure_all_bal_gnp`<br>Extended range: `main_thm_1_5_1_lln_uniform_gnm_extended`, `main_thm_1_5_1_cond_lln_gnp_extended`, `main_thm_1_5_1_lognormal_clt_and_uncond_failure_gnp_extended` |
| Theorem 1.5(2), quiet planting | `main_thm_1_5_2_quiet_planting_all_and_joint_gnm`, `main_thm_1_5_2_quiet_planting_equitable_gnm`, `main_thm_1_5_2_unif_planting_failure_gnm`, `main_thm_1_5_2_gnp_naive_vs_matched_planting`<br>Extended range: `main_thm_1_5_2_quiet_planting_all_and_joint_gnm_extended`, `main_thm_1_5_2_quiet_planting_equitable_gnm_extended`, `main_thm_1_5_2_gnp_naive_vs_matched_planting_extended` |
| Theorem 1.6(a), full criterion and limit laws (all $\mu$) | `main_thm_1_6a_full_trichotomy`, `main_thm_1_6a_full_concentration_iff` (superseding the split small/large-supply statements `main_thm_1_6a_small_supply_*`, `main_thm_1_6a_large_supply_*`) |
| Theorem 1.6(b), cutoff $A = 17$ | For $\chi$: `main_thm_1_6b_below_17`, `main_thm_1_6b_two_point_at_two`, `main_thm_1_6b_at_17`, `main_thm_1_6b_above_17`, `main_thm_1_6b_density_one`<br>For the scale $\sigma_n$: `main_thm_1_6b_width_below_17`, `main_thm_1_6b_width_at_17`, `main_thm_1_6b_width_above_17` |
| Theorem 1.6(c), coexistence for $2 < c \le 4$ | `main_thm_1_6c_coexistence` |
| Theorem 1.7, normal law and cutoff $A' = 52$ | (a) `main_thm_1_7a_gaussian_law`, `main_thm_1_7a_width_bounds`, `main_thm_1_7a_every_n`, `main_thm_1_7a_exponents_log`, `main_thm_1_7a_exponents_rpow`<br>(b) `main_thm_1_7b_limit_laws`, `main_thm_1_7b_width_at_52`, `main_thm_1_7b_width_above_52`, `main_thm_1_7b_cutoff_52`, `main_thm_1_7b_density_one`<br>(c) `main_thm_1_7c_anticonc_gnp`, `main_thm_1_7c_anticonc_gnm` |
| Theorem 1.8, equitable colourings up to $C/\ln n$ | `main_thm_1_8_equitable_common_center`, `main_thm_1_8_equitable_gnm` |
| Theorem 1.9, comparison with a matching sum | `main_thm_1_9_comparison` |
| Theorem 1.10, width at every $n$ | Lower bound: `main_thm_1_10_width_lower`<br>Upper bound: `main_thm_1_10_width_upper` |
| Theorem 1.11, normal limits | (a) `main_thm_1_11a_interior`, `main_thm_1_11a_realized`<br>(b) `main_thm_1_11b_every_n`, `main_thm_1_11b_below_two`<br>(c) `main_thm_1_11c_bounded`, `main_thm_1_11c_realized` |
| Theorem 1.12, crowding | (a) `main_thm_1_12a_collapse`<br>(b) `main_thm_1_12b_crowding`<br>With 1.11(b), the change at the constant $2$: `main_thm_1_12_threshold_two` |
| Theorems 1.10 to 1.12 with one centre $z_n$ | `main_thm_1_10_to_1_12_common_centre` |
| Corollaries 1.23 and 1.24 | `main_cor_1_13_all_sequences_up_to_4`, `main_cor_1_14_ordinary_vs_equitable` |
| Section 18 analytic core (`ChiGnpPHalf`) | 59 audited theorems across `PackingPhase`, `MacroFarPairAndNearBounds`, `DiscreteGaussianConvexOrder`, `TransferAndProbeObstruction`, `CriticalPhase`, `PackedUpperWidth`, and `EquitableAndCentre` (see [`ChiGnpPHalf/Audit.lean`](ChiGnpPHalf/Audit.lean)) |
| Section 19 global all-$p$ phase diagram (`ChiGnp`) | 25 audited flagship theorems (183 declarations) in `ChiGnp/PhaseDiagramAllP.lean`: strict concavity of $h_u$, geometric tail sandwich, uniqueness and bounds of $x_c(u)$ and $x_-(u)$, small-$u$ asymptotics, free-phase strict prefix positivity, packed-phase no-cascade, bathtub optimality, and absence of a macroscopic second-moment wall across every $p \in (0, 1)$ (see [`ChiGnp/Audit.lean`](ChiGnp/Audit.lean)) |
| Sections 24–26 all-$p$ analytic & counting bounds (`ChiGnp`) | 40 audited flagship theorems in `ChiGnp/V62AllPBounds.lean`: jammed endpoint $x_- < 3/10 < 1/3$, jammed margins ($\gamma > x$, $A + \gamma < 1$, $3x < 1$) and finite-family exchange loss $\le V - \lceil T/2\rceil$, all-$p$ critical price $K(B) < 1$, medium/omission record exponents ($-83, -100$), planting cancellation/monotonicity, group logarithmic tangent & gap $(z - c)^2/(1 + c)$, and left-boundary equation uniqueness, bracket, and exact multiplier identity/bounds (see [`ChiGnp/V62Audit.lean`](ChiGnp/V62Audit.lean)) |
| Sections 30–33 jammed CLT, collapse-window & boundary bounds (`ChiGnp`) | 23 audited flagship theorems in `ChiGnp/V7BoundaryBounds.lean`: Lambert-$W$ fixed point $w = e^{-dw}$, uniqueness threshold $d \le e \iff dw \le 1$, exact tree-martingale variance $v(d) = w - \frac{1}{2}dw^2 > w^2$ on $(0, e]$ and non-extrapolation $v(d) < 0$ for $d > 2e^2$, exact two-cycle construction for every $d > e$, coupled integral identity $\int_{w^2}^w \frac{\ln(z/w^2)}{dz}\,dz = \frac{1}{2}dw^2$, jammed/saturated ceiling lower bounds, boundary score slope $P_* > 0$, jammed-to-packed scale jump $1/(1-A)$, global overlap rate negativity off $\{0, t_-, 1\}$, bipartite component repair gain, reveal-order Jensen loss, and Lipschitz-ratio log bound (see [`ChiGnp/V7Audit.lean`](ChiGnp/V7Audit.lean)) |

The two `realized` theorems show that the phase hypotheses of Theorem 1.11(a) and (c) are met by actual sequences, so those statements are not empty.

## Scope

The core results of Theorems 1.1–1.12 and Corollaries 1.23–1.24 (the v5.1 core across $0 \le p \le p_* = 1 - e^{-1/6}$) are formalized in `ChiGnpE2E` (86 main theorems), subject to the limitations below, including the explicit Theorem 1.5 $k$-window ranges and the $p \to 0$ remark before Theorem 1.11 noted below. In addition, `ChiGnpPHalf` (7 proof modules, 6,657 lines, 59 audited theorems) formalizes the analytic core of Section 18 ($p_* < p \le p_{\max} = 1 - e^{-100/143}$), `ChiGnp.PhaseDiagramAllP` (3,077 lines, 25 audited flagship theorems, 183 declarations) verifies key analytic properties of Section 19, `ChiGnp.V62AllPBounds` (537 lines, 40 audited flagship theorems) formalizes key analytic and counting bounds for Sections 24–26, and `ChiGnp.V7BoundaryBounds` (660 lines, 23 audited flagship theorems) formalizes key analytic and combinatorial identities for Sections 30–33.

Not yet formalized in Lean 4:

- The end-to-end graph-level assembly of Section 18 including the range $p_* < p \le p_{\max} = 1 - e^{-100/143}$ (Theorems 1.9–1.11 above $p_*$, Theorem 1.13, Corollary 1.14, Propositions 1.15–1.16, and the packed-phase upper width closure), which is proved by conventional mathematical argument backed by the 60-digit interval-arithmetic certificate `scripts/verify_p_half_ball.py`. This also excludes the extra constant-density upper bounds at $x\in\{0,1\}\cup(0,0.002]$ for $p\le p_*$ and the extra free interval $(x_c,0.002]$ on the overlap specified in Section 34.
- The graph-level proofs of Sections 20–27 and Sections 30–33 (packed-phase CLT, dense extension through $p_1$, sharp right-endpoint CLT, saturated and jammed exact formulas and CLTs, all-$p$ feasible-band width and CLT, jammed matching width, left-endpoint CLT, universal profile rigidity with equitable gap, right-endpoint collapse-window Lambert-$W$ tree-martingale CLT, diverging-$D$ wrap CLT, critical $A = 1$ excess and Gaussian laws, and phase-boundary CLTs at $x_-$ and $x = A$), which are proved analytically, audited by cross-family reviews, and backed by the deterministic Python and outward-rounded interval-arithmetic scripts in `scripts/` and `verify/` (with key deterministic bounds formalized in `ChiGnp.V62AllPBounds` and `ChiGnp.V7BoundaryBounds`).
- The remark before Theorem 1.11 that $\hat\sigma_n = (1 + o(1))\sigma_{\mathrm{tot}}$ if $p \to 0$.

Theorem 1.5 is formalized for two explicit ranges of the number of colours $k$: from $K+1$ to $(1 + \frac{1}{1000\ln n})K$, and from $K+1$ to $c_n K$ when $p\ln n \to 0$. In $G(n,p)$ the threshold $K$ is taken at slightly different edge counts at the two ends. The field `fidelity` in [`formalization.yaml`](formalization.yaml) lists the known differences between the Lean statements and the paper.

## What you trust

- **The Lean kernel, the three standard axioms and Mathlib.** `leanchecker` replays this library, not Mathlib, whose compiled files come from its official cache.
- **The definitions in `PalomarChallenge.lean`.** The chromatic number is Mathlib's. The random graph laws, the equitable chromatic number, the normal distribution function, and the thresholds and scales are defined in that file.
- **The two programs in `tools/`,** which are short enough to read. They are our own. The [Palomar registry](https://palomar-registry.org) runs its own independent checks.

You do not need to trust the names, the comments, this README or the authorship of the code. The Lean code was written by AI systems under the author's direction. The [main README](../README.md#about-and-links) gives the details.

## Module architecture

| Part | Modules in `ChiGnpE2E/` | Content |
| :--- | :--- | :--- |
| Foundations | `GraphProb`, `ColoringBridge`, `Asymptotics` | The laws of $G(n,p)$ and $G(n,m)$, basic probability inequalities, the link to `SimpleGraph.chromaticNumber` |
| Local limit theorem and breakdown | `TiltedLocalCLT`, `Theorem13*`, `FejerEquidistribution` | Fourier inversion for class sizes, Theorem 1.3, natural densities |
| Second moment, sparse range | `Engine1*` | Row-by-row Fourier argument from $n^{-2/3}(\ln n)^2$ upwards |
| Second moment, dense range | `OverlapLandscape`, `TameMassAndEngine2`, `Engine2Asymptotics`, `RegionII*` | Permutation argument up to $(2-\varepsilon)/\ln n$ |
| Theorems 1.1 and 1.4 | `MainTheorem11`, `GenericSecondMoment`, `Theorem11*`, `Theorem14*` | The two ranges combined |
| Corollary 1.2 | `ZeroGap*` | All densities up to $n^{-0.55}$ |
| Theorem 1.5 | `Theorem15*` | Laws of large numbers, log-normal limit, planted models |
| Theorem 1.6 | `CriticalWindow17`, `V3Window17*`, `V3WindowTestsDischarge`, `V3LargeSupply*`, `V3LaplaceCLT`, and the remaining `V3*` modules | The window at $2/\ln n$, the criterion in terms of $\sigma_n$, saddle-point estimates, Janson's inequality |
| Theorem 1.7 | `V3TwoLayer*`, `V3GaussianZkRk`, `V3Window52`, `Window52Analytic`, `ZeroSecondMomentAntiConc*` | The normal law above $4/\ln n$ and the window at $A' = 52$ |
| Theorem 1.8 | `EquitablePersistence` | Equitable colourings up to $C/\ln n$ |
| Theorems 1.9 to 1.12 | `V3Corr*` | The matching sum, the centre $z_n$, width, normal limits, crowding, transfer to $G(n,m)$ |
| v5.1 closure & assembly | `Theorem16aFull`, `Theorem16cCoexistence`, `Theorem17aAttainment`, `Theorem17bDensityOne`, `Corollaries113And114`, `V51MainAndAudit`, `V3MainAndAudit`, `V4MainAndAudit` | Full Theorem 1.6(a), Theorem 1.6(c), Theorem 1.7(a)-(b) closures, Corollaries 1.23-1.24, and final assembly |
| Section 18 analytic core (`ChiGnpPHalf/`) | `PackingPhase`, `MacroFarPairAndNearBounds`, `DiscreteGaussianConvexOrder`, `TransferAndProbeObstruction`, `CriticalPhase`, `PackedUpperWidth`, `EquitableAndCentre` | Packing root, two-branch bounds, discrete-Gaussian convex order, critical phase $x_c(1/\ln 2)$, Boolean noise hypercontractivity/OGP, equitable KL gap, saddle barriers |
| Section 19 & Sections 24–26 (`ChiGnp/`) | `PhaseDiagramAllP`, `V62AllPBounds` | Global four-phase portrait across all $p \in (0, 1)$, uniqueness of $x_c(H)$ and $x_-(H)$, small-$u$ asymptotics, no-cascade, bathtub optimality, no macroscopic wall; plus 40 v6.2 theorems covering $x_- < 3/10 < 1/3$, jammed margins and exchange loss, all-$p$ critical price $K(B) < 1$, record/planting bounds, group logarithmic tangent, and left-boundary multiplier identity |
| Audit | `ChiGnpE2E/Audit` (`AuditPart1`–`5`), `ChiGnpPHalf/Audit`, `ChiGnp/Audit`, `ChiGnp/V62Audit` | `#print axioms` for every public theorem in `ChiGnpE2E`, all 59 flagship theorems in `ChiGnpPHalf`, all 25 flagship theorems in `ChiGnp.PhaseDiagramAllP`, and all 40 flagship theorems in `ChiGnp.V62AllPBounds` (`4,475` theorems total) |

Names containing `V3` or `1_9_ii` come from the numbering of an earlier version. In particular, `1_9_ii` refers to Theorem 1.7(c).

| File at the top level | Role |
| :--- | :--- |
| `verify_all.sh` | The one-command verification |
| `PalomarChallenge.lean` | Definitions and main statements, Mathlib only, no proofs |
| `PalomarSolution.lean` | The same statements, proved by reference to the library |
| `ChiGnpE2E.lean`, `Audit.lean` | Roots of the library and of the axiom audit |
| `comparator_chi_gnp_e2e.json` | The list of main theorems and permitted axioms |
| `tools/` | The axiom sweep and the statement comparator |
| `formalization.yaml` | Machine-readable metadata and the exact scope |

To print the axiom report by hand, run `lake env lean ChiGnpE2E/Audit.lean`. The root `Audit.lean` only imports that file and prints nothing itself.
