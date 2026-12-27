# Sharp Concentration and Gaussian Fluctuations of the Chromatic Number of Random Graphs

**James Kurz** (`james.kurz@gmail.com` · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

[Paper (PDF)](paper/paper.pdf) · [Lean statements](lean/PalomarChallenge.lean) · [Lean guide](lean/README.md) · [Zenodo](https://doi.org/10.5281/zenodo.25688194) · [Hexagon](https://hexagonmath.org/2612.08071) · [Palomar](https://palomar-registry.org)

Colour the vertices of a random graph so that neighbours always differ, using as few colours as possible: how much does that number, the chromatic number $\chi$, vary from one random graph to the next? Following every number of vertices $n$ as the edge density $p$ grows, this paper finds three changes: two consecutive values suffice up to $2/\ln n$, a normal law takes over for every $n$ just above $4/\ln n$, and at $2/\ln\ln n$ the largest independent sets start to crowd each other out and the explicit formula for the spread fails. Most of the paper, including the exact position of all three changes, is also proved in Lean 4, and one command checks that proof.

## Verify in One Command

```bash
git clone https://github.com/jameskurz-personal/chromatic-number-random-graphs.git
cd chromatic-number-random-graphs
./verify_all.sh
```

The script exits `0` only if every step passes:

- **Python checks.** Five deterministic programs in [`scripts/`](scripts/) test the constants and finite identities of the paper, under `python3 -B -W error`.
- **Sources and build.** Lean 4.37.0 is pinned, and no proof file contains `sorry`, `axiom` or `native_decide`. `lake build --wfail` then compiles all 270,621 lines from source, and a single warning fails it.
- **Kernel replay.** `lake env leanchecker` sends every module of the library through the Lean kernel a second time.
- **Axioms.** `ChiGnpE2E/Audit.lean` prints the axioms behind each public theorem, and `AxiomSweep` follows every constant the proofs can reach. Only `[propext, Classical.choice, Quot.sound]` may appear.
- **Statements.** A kernel-level comparator confirms that the 78 proved main theorems are exactly the ones stated in [`lean/PalomarChallenge.lean`](lean/PalomarChallenge.lean), with `0` mismatches.

| Option | Use |
| :--- | :--- |
| `--python-only` | Only the Python checks, about 50 seconds |
| `--lean-only` | Only the Lean proof |
| `--keep-build` | Resume an interrupted Lean build instead of starting again |
| `--skip-build` | Repeat the Lean audit on a finished build |

You need git, Python 3 and [elan](https://github.com/leanprover/elan). Plan for several hours for the Lean build: an earlier version with 90,896 lines took 82 minutes on a GitHub runner, and this one is larger.

### 5-Minute Referee Statement Check

The Lean kernel checks the proofs, so a referee only has to check that the statements say the right thing. All of them are in one file, [`lean/PalomarChallenge.lean`](lean/PalomarChallenge.lean). It imports only Mathlib and leaves every theorem open with `sorry` on purpose. The comparator above ties it to the finished proofs.

**1. The definitions.** A graph is Mathlib's `SimpleGraph (Fin n)`, and $\chi$ is Mathlib's [`SimpleGraph.chromaticNumber`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.html#SimpleGraph.chromaticNumber). The two random graph models are finite sums:

```lean
noncomputable def gnpWeight (n : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  p ^ G.edgeFinset.card * (1 - p) ^ (n.choose 2 - G.edgeFinset.card)
noncomputable def gnpProb (n : ℕ) (p : ℝ) (E : SimpleGraph (Fin n) → Prop) : ℝ :=
  ∑ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter E, gnpWeight n p G
```

```lean
noncomputable def gnmProb (n m : ℕ) (E : SimpleGraph (Fin n) → Prop) : ℝ :=
  (((graphsWithEdges n m).filter E).card : ℝ) / ((n.choose 2).choose m : ℝ)
```

**2. One theorem in full.** With `critP A n` equal to $\frac{1}{\ln n}\left(2 + A\frac{\ln\ln n}{\ln n}\right)$, this says that for every $A < 17$ the chromatic number is $k(n)$ or $k(n)+1$ with probability tending to $1$, in both models and with the same $k(n)$:

```lean
theorem main_thm_1_6b_below_17 {A : ℝ} (hA : A < 17) : ∃ k : ℕ → ℕ,
    Tendsto (fun n : ℕ => gnpProb n (critP A n) (fun G =>
      G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞))) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ => gnmProb n (Nat.floor (critP A n * (n.choose 2 : ℝ))) (fun G =>
      G.chromaticNumber = (k n : ℕ∞) ∨ G.chromaticNumber = ((k n + 1 : ℕ) : ℕ∞))) atTop (nhds 1)
```

**3. Where to look next.**

| Read | It says |
| :--- | :--- |
| [`gnpProb`](lean/PalomarChallenge.lean#L45), [`gnmProb`](lean/PalomarChallenge.lean#L51), [`critP`](lean/PalomarChallenge.lean#L156) | The definitions above, in place |
| [`main_cor_1_2_zero_gap`](lean/PalomarChallenge.lean#L377) | Two consecutive values for every sequence $0 \le p \le (2-\varepsilon)/\ln n$ |
| [`main_thm_1_6b_below_17`](lean/PalomarChallenge.lean#L636), [`main_thm_1_6b_at_17`](lean/PalomarChallenge.lean#L644) | Two values for every $n$ when $A < 17$, and not when $A = 17$ |
| [`main_thm_1_7b_cutoff_52`](lean/PalomarChallenge.lean#L734) | The second cutoff, $A' = 52$ |
| [`main_thm_1_12_threshold_two`](lean/PalomarChallenge.lean#L949) | On $p = c_0/\ln\ln n$ the normal law on the explicit scale holds for every $n$ if and only if $c_0 < 2$ |

The [Lean guide](lean/README.md#from-theorem-to-declaration) lists the declarations for every theorem of the paper.

## Phase Diagram & Theorem Map

![Schematic phase diagram: two values up to 2/ln n, two values or a normal law up to 4/ln n, a normal law for every n up to 2/ln ln n, then crowding up to p* = 0.1535, and open for every n above](assets/phase-diagram.svg)

| Density $p$ | What $\chi$ does | Theorem |
| :--- | :--- | :--- |
| From $0$ to $(2-\varepsilon)/\ln n$ | Two consecutive values, for every $n$ | 1.1, 1.2 |
| $\frac{1}{\ln n}\left(2 + A\frac{\ln\ln n}{\ln n}\right)$ | Two values for every $n$ exactly when $A < 17$ | 1.6 |
| $c/\ln n$ with $2 < c < 4$ | Two values for a proportion $4/c - 1$ of all $n$, a normal law for the other $2 - 4/c$ | 1.6 |
| $\frac{1}{\ln n}\left(4 + A'\frac{\ln\ln n}{\ln n}\right)$ | Two values infinitely often exactly when $A' < 52$; a normal law for every $n$ when $A' > 52$ | 1.7 |
| From there to $c_0/\ln\ln n$ with $c_0 < 2$ | A normal law for every $n$, on the explicit scale $\sigma_{\mathrm{tot}}$ | 1.7, 1.11 |
| $c_0/\ln\ln n$ with $c_0 \ge 2$, and above while $p \to 0$ | The width keeps its exponent for every $n$. On the line $p = c_0/\ln\ln n$ the scale $\sigma_{\mathrm{tot}}$ fails for infinitely many $n$ | 1.10, 1.12 |
| Constant $p \le p_{\ast} = 1 - e^{-1/6} \approx 0.153518$ | The lower bound on the width for every $n$, and a normal law at phases $0.002 < x < 1$ on a corrected scale | 1.10, 1.11 |

The *phase* $x$ records where $n$ lies in the cycle of the independence number. As $n$ grows, $x$ runs through $[0,1]$ again and again, and the exponent of the width zigzags with it: once $p\ln n \to \infty$, it is about $\frac{1}{2}\max(x, 1-x)$, between $\frac{1}{4}$ and $\frac{1}{2}$.

**Why the behaviour changes.** A colouring with few colours wants many independent sets of the largest size. Above $2/\ln n$ there are values of $n$ for which the graph does not have enough of them, and then the random number available moves $\chi$. Near $2/\ln\ln n$ there is a second obstacle: these sets overlap so often that, for some $n$, most of them cannot be used together.

### The theorems

Results hold for $G(n,p)$ and for $G(n,m)$ with $m = \lfloor p\binom{n}{2}\rfloor$ unless a model is named, and "whp" means with probability $1 - o(1)$. The paper gives the full hypotheses.

| Theorem | Statement in brief | In Lean |
| :--- | :--- | :--- |
| **1.1** | For $n^{-2/3}(\ln n)^2 \ll p \le (2-\varepsilon)/\ln n$, whp $\chi \in \lbrace K, K+1\rbrace$ for an explicit $K$. For almost all $m$, and for almost all $n$ along power and logarithmic densities, $\chi = K$ | Proved |
| **1.2** (corollary) | Two consecutive values for every sequence $0 \le p(n) \le (2-\varepsilon)/\ln n$ | Proved |
| **1.3** | Above $2/\ln n$ the first-moment threshold falls below $\chi$ by a power of $n$, and the second moment diverges on every typical set of colourings | Proved |
| **1.4** | The equitable chromatic number $\chi_{\mathrm{eq}}$ (class sizes differ by at most one) takes two explicit values. For $p \gg n^{-1/2}\ln n$, $\chi_{\mathrm{eq}} - \chi \to \infty$ at an explicit rate | Proved |
| **1.5** | Laws of large numbers and a log-normal limit for the number of colourings. A planted colouring becomes undetectable between $K-1$ and $K+1$ colours | Proved for two ranges of the number of colours |
| **1.6** | For $1 \le p\ln n \le 4$ an explicit scale $\sigma_n$ decides: two values if $\sigma_n \to 0$, a normal law if $\sigma_n \to \infty$, a rounded normal law in between. The cutoff is $A = 17$ | (b) proved, (a) in part, (c) not formalized |
| **1.7** | The normal law from $4/\ln n$ upwards while $p\ln\ln n \to 0$, with cutoff $A' = 52$. Anti-concentration up to $p = 1/2$ for selected $n$ | Proved except two clauses |
| **1.8** | $\chi_{\mathrm{eq}}$ keeps two explicit values up to $C/\ln n$ for every fixed $C$ | Proved |
| **1.9** | For $c/\ln\ln n \le p \le p_{\ast}$ in $G(n,p)$, the event $\chi \le k$ is decided, up to a small error, by the sign of an explicit random sum over disjoint independent sets | Proved |
| **1.10** | For every $n$ above the second window, the width of $\chi$ is at least $n^{\varpi_n - \varepsilon}$ up to $p_{\ast}$, and at most $n^{\varpi_n + \varepsilon}$ when $p \to 0$, for an explicit exponent $\varpi_n$ | Proved |
| **1.11** | Normal limits: (a) at phases $0 < x < 1$ when $p \to 0$, (b) for every $n$ up to $c_0/\ln\ln n$ with $c_0 < 2$, (c) at constant $p \le p_{\ast}$ for $0.002 < x < 1$ | Proved |
| **1.12** | On $p = c_0/\ln\ln n$ with $c_0 \ge 2$ there are infinitely many $n$ along which $\chi$, centred and divided by $\sigma_{\mathrm{tot}}$, tends to $0$ in probability. With 1.11(b), the change happens exactly at the constant $2$ | Proved |

### Scope and open questions

**Not formalized in Lean:** Theorem 1.6(a) when the expected number $\mu$ of independent sets of the largest relevant size satisfies $\sqrt{n}/(\ln n)^4 < \mu \le n/(\ln n)^{50}$; Theorem 1.6(c); two clauses of Theorem 1.7 (that both extreme exponents in (a) are attained, and that the normal law in (b) holds on a set of $n$ of density one); and Corollaries 1.13 and 1.14. The paper proves these by ordinary mathematical argument.

**Not settled by the paper either:**

- **$p_{\ast} < p \le 1/2$ for every $n$.** Here the paper proves anti-concentration only for selected $n$ (Theorem 1.7(c)). The constant $p_{\ast}$ is a limit of the method, not a change in the behaviour of $\chi$.
- **Constant $p \le p_{\ast}$ at phases $0 \le x \le 0.002$ and $x = 1$.** The limit law and the matching upper bound on the width are not proved there.
- **The ends of a cycle once $p$ reaches $2/\ln\ln n$.** The explicit scale is too large for infinitely many $n$. The correct smaller scale and the limit law are not known.
- **$\chi_{\mathrm{eq}}$ above $C/\ln n$,** up to the constant densities treated by Heckel and by Heckel and Panagiotou.

All results are asymptotic, and some estimates take effect only for extremely large $n$.

**Earlier work.** Two-point concentration for $p \ll n^{-1/2}$ is due to Alon and Krivelevich and to Coja-Oghlan, Isaev, Kang and Zakharov. Heckel, and Heckel and Riordan, proved non-concentration at constant $p$ for infinitely many $n$. At $p = 1/2$, recent preprints by Howe, Huffman, Kohlmeyer and Kruer and by Chan announce results for every $n$. Section 1 of the paper explains the relation, including two ideas taken up from those preprints.

## Repository Layout

```text
.
├── README.md
├── verify_all.sh                 one-command verification of everything below
├── paper/
│   ├── paper.pdf                 the paper
│   └── paper.tex                 LaTeX source
├── scripts/                      five deterministic Python checks
│   ├── verify_first_moment_and_harvest.py         thresholds, local limit theorem, planting
│   ├── verify_two_1d_engines.py                   identities behind the two second-moment arguments
│   ├── verify_unified_landscape_and_breakdown.py  overlap constants, breakdown at c = 2
│   ├── verify_v3_phase_transition.py              the cutoffs 17 and 52
│   └── verify_v4_corridor.py                      constants and finite cases for Theorems 1.9 to 1.12
├── lean/
│   ├── README.md                 theorem-to-declaration map, scope, module guide
│   ├── verify_all.sh             the Lean part of the verification
│   ├── PalomarChallenge.lean     definitions and main statements, Mathlib only
│   ├── PalomarSolution.lean      the same statements, proved from the library
│   ├── ChiGnpE2E/                the library
│   ├── ChiGnpE2E.lean, Audit.lean             roots of the library and of the axiom audit
│   ├── comparator_chi_gnp_e2e.json            list of main theorems and permitted axioms
│   ├── formalization.yaml                     metadata and known differences from the paper
│   ├── lakefile.toml, lake-manifest.json, lean-toolchain
│   └── tools/                    AxiomSweep.lean and KernelCompare.lean
├── assets/phase-diagram.svg
├── .github/workflows/verify.yml  runs the same scripts on every push
├── CITATION.cff
└── LICENSE
```

The Lean package has 216 files, 270,621 lines and 3,525 public theorems.

## Reproducibility & Verification

**Versions.** Lean and Mathlib are both pinned to 4.37.0 in [`lean/lean-toolchain`](lean/lean-toolchain) and [`lean/lake-manifest.json`](lean/lake-manifest.json). Mathlib is downloaded from its official build cache. If `numpy` or `mpmath` is missing, the script installs them into a temporary environment and deletes it afterwards.

**Single steps.** `./verify_all.sh --help` lists all options. The Lean part prints a table with the result and time of each gate and writes full logs to `lean/.lake/verify/`. To print the axiom report by hand, run `lake env lean ChiGnpE2E/Audit.lean` inside `lean/`.

**What you trust.** For the formalized results: the Lean kernel, the three standard axioms, Mathlib, and your own reading of `PalomarChallenge.lean`. The comparator shows that the statements in that file are the ones that were proved. Whether they say what the paper says is for a reader to judge, and the `fidelity` section of [`lean/formalization.yaml`](lean/formalization.yaml) lists the known differences. The axiom sweep and the comparator are our own short programs. The [Palomar registry](https://palomar-registry.org) runs its own independent kernel and editorial checks (submission in progress; permanent entry ID will be linked here upon registration).

**What the Python checks show.** They test formulas, constants and finite cases. They do not simulate $\chi$, and they cannot certify an asymptotic error term.

## Citation

```bibtex
@misc{Kurz2026ChromaticNumber,
  author    = {Kurz, James},
  title     = {Sharp Concentration and {G}aussian Fluctuations of the Chromatic Number of Random Graphs},
  year      = {2026},
  month     = dec,
  version   = {4.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25688194},
  url       = {https://github.com/jameskurz-personal/chromatic-number-random-graphs}
}
```

GitHub's "Cite this repository" button uses [`CITATION.cff`](CITATION.cff). The Lean and Python code is under the MIT License, and the paper and documentation are under CC BY 4.0. See [`LICENSE`](LICENSE).

## Provenance & AI Disclosure

James Kurz chose the problem and the sequence of goals, designed the workflow, and decided which arguments to pursue and when a result was ready to be included. AI systems did most of the technical work. Claude (Anthropic), Astra (OpenAI), Gemini (Google) and Grok (xAI) produced the proofs, the text, the scripts and the Lean code, with separate instances acting as critics of each other's work.

- **Theorems 1.1 to 1.8** were reviewed by at least one model family that had not written their proofs.
- **Theorems 1.9 to 1.12** were drafted with Astra, went through two rounds of adversarial refereeing by Claude and a separate reading of an earlier version by Grok, and were revised in response.
- **Before release,** Astra and Grok each audited a complete version of the paper. They found errors, including two intermediate statements that were false as printed. Claude corrected them, and Astra checked the corrections. The main results survived. Two small final edits to the scope of statements had no further independent check.

The author has not checked every proof line by line, and the paper has not had external human peer review. That is why this page starts with a verification command. The author takes responsibility for the content, and corrections are welcome at `james.kurz@gmail.com`.
