# Sharp Concentration and Gaussian Fluctuations of the Chromatic Number of Random Graphs

**James Kurz** (`james.kurz@gmail.com` · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

Colour the vertices of a random graph so that no two neighbours share a colour, using as few colours as possible. How widely does that minimum count, the chromatic number $\chi$, vary from one random graph to the next?

This paper determines the fluctuation width, up to factors $n^{o(1)}$, from sparse graphs ($p = 0$) all the way through the classic uniform case $p = \frac{1}{2}$ up to the sufficient ceiling $p_{\max} = 1 - e^{-100/143} \approx 0.503067$, for every vertex count $n$ and in both $G(n, p)$ and $G(n, m)$:

- **Two-sided width exponent from $p = 0$ through $p_{\max} > \frac{1}{2}$:** Prior to this work, two-point concentration stopped at $p \ll n^{-1/2}$ and dense non-concentration held only along subsequences (or specifically at $p = \frac{1}{2}$ in recent preprints). Here we pin down the exact cutoffs where two-point concentration ends ($2/\ln n$, sharp constant $A = 17$) and where Gaussian fluctuations take over for every $n$ ($4/\ln n$, sharp constant $A' = 52$), and we determine both lower and upper fluctuation width exponents for every $n$ and every phase $x \in [0, 1]$ across all $0 \le p \le p_{\max}$ in both $G(n, p)$ and $G(n, m)$.
- **Explicit Gaussian central limit theorem at $p = \frac{1}{2}$ and across constant $p \le p_{\max}$:** For every constant density with $2.86 \le 2H \le 13$ ($1 - e^{-2/13} \le p \le p_{\max}$, overlapping $p_*$ and covering $p = \frac{1}{2}$), $(\chi - z_n)/\hat\sigma_n$ converges to a standard normal distribution $\mathcal{N}(0, 1)$ across the entire strict unpacked interior $(x_c(H), 1)$ of each cycle in both $G(n, p)$ and $G(n, m)$ (while for $2H > 13$ it holds on $(0.002, 1)$). At $p = \frac{1}{2}$ this closes the previously open normal-limit interval $(0.029054\ldots, \frac{1}{3}]$ with one unified discrete normaliser $\hat\sigma_n$ across all of $(x_c, 1)$, and for every constant $p \in (p_*, p_{\max}] \setminus \{\frac{1}{2}\}$ both width and CLT are new.
- **Sharp intra-cycle packing transition in the colour-class profile:** Disjointness of large independent sets creates a unique critical phase $x_c(H)$ inside every cycle ($x_c(1/\ln 2) = 0.02905439186640361859\ldots$ at $p = \frac{1}{2}$). Below $x_c(H)$, packing strictly caps both the typical and worst-case fraction of size-$(\alpha_+ - 1)$ colour classes, every near-optimal colouring freezes to the same constrained distribution with a strict downward slope jump at $x_c(H)$, and the naive linearisation probe fails. At both cycle endpoints $x \in \{0, 1\}$, explicit subsequences collapse on the scale $\hat\sigma_n$ even while keeping width exponent $\frac{1}{2}$.
- **Machine-checked Lean 4.37.0 core + outward-rounded interval certificate:** The Lean 4.37.0 package (`232` files, `283,775` lines, standard axioms only) closes all remaining clauses of Theorems 1.1–1.12 and Corollaries 1.13–1.14 up to $p_* = 1 - e^{-1/6} \approx 0.1535$ (`86` main theorems in `ChiGnpE2E`), and adds `ChiGnpPHalf` (`7` proof modules, `6,657` lines, `59` flagship theorems) formalizing the analytic packing-phase, discrete-Gaussian convex-order, Boolean hypercontractivity/OGP, critical-phase ($x_c(1/\ln 2) \in (0.02905439, 0.02905440)$), equitable-KL, and saddle-barrier core of Section 18. The full graph-level assembly across $p_* < p \le p_{\max} > \frac{1}{2}$ in Section 18 is proved by conventional mathematical argument backed by the deterministic outward-rounded interval-arithmetic certificate (`scripts/verify_p_half_ball.py`).

## Phase Diagram & Main Results

![Schematic phase diagram of the chromatic number from p = 0 past p = 1/2 to p_max = 0.503067](assets/phase-diagram.svg)

| Density $p$ | Behaviour of $\chi$ (both $G(n, p)$ and $G(n, m)$) | Theorem |
| :--- | :--- | :--- |
| $0 \le p \le (2 - \varepsilon)/\ln n$ | Two consecutive explicit values $K, K + 1$ for every $n$ (and one value for almost all $m$ and almost all $n$) | 1.1, 1.2 |
| $\frac{1}{\ln n}\left(2 + A\frac{\ln\ln n}{\ln n}\right)$ | Two values for every $n$ if and only if $A < 17$ | 1.6 |
| $c/\ln n$ with $2 < c < 4$ | Two values on density $4/c - 1$ of $n$; normal law on density $2 - 4/c$ | 1.6 |
| $\frac{1}{\ln n}\left(4 + A'\frac{\ln\ln n}{\ln n}\right)$ | Two values infinitely often if and only if $A' < 52$; normal law for every $n$ when $A' > 52$ | 1.7 |
| Up to $c_0/\ln\ln n$ with $c_0 < 2$ | Normal law for every $n$ on the explicit scale $\sigma_{\mathrm{tot}}$ | 1.7, 1.11 |
| $c_0/\ln\ln n$ ($c_0 \ge 2$) through $p \to 0$ | Width $n^{\varpi_n + o(1)}$ for every $n$; normal law on $(0, 1)$; scale $\sigma_{\mathrm{tot}}$ fails infinitely often at $p = c_0/\ln\ln n$ | 1.10–1.12 |
| Constant $0 < p \le p_{\max} = 1 - e^{-100/143} \approx 0.503067$ (includes $p = \frac{1}{2}$) | Two-sided width $n^{\varpi_n + o(1)}$ for every $n$ and every $x \in [0, 1]$; Gaussian CLT on $\hat\sigma_n$ across $(x_c(H), 1)$ for $2.86 \le 2H \le 13$ ($x_c = 0.029054\ldots$ at $p = \frac{1}{2}$) and $(0.002, 1)$ for $2H > 13$; for $2.86 \le 2H \le 13$ also a profile packing kink at $x_c(H)$, empirical profile freeze for all near-optimal colourings, exact centre to $o(n/(\ln n)^3)$, and equitable gap $\Omega(n/(\ln n)^3)$; collapse on $\hat\sigma_n$ along explicit subsequences at $x \in \{0, 1\}$ | 1.9–1.11, 1.13, Cor. 1.14, Prop. 1.15 |
| $n^{-2/3}(\ln n)^2 \ll p \le C/\ln n$ | Equitable chromatic number $\chi_{\mathrm{eq}}$ takes two explicit values for every $n$ | 1.4, 1.8 |

The *phase* $x_n = \ln\mu_{\alpha_+}/\ln n \in [0, 1]$ tracks where $n$ sits inside each cycle of the independence number $\alpha_+$. Once $p\ln n \to \infty$, the width exponent zigzags as $\varpi_n = \frac{1}{2}\max(x_n, 1 - x_n) + o(1)$ between $\frac{1}{4}$ and $\frac{1}{2}$.

### Relation to Recent Work

Two-point concentration for $p \ll n^{-1/2}$ is due to Alon and Krivelevich and to Coja-Oghlan, Isaev, Kang, and Zakharov; subsequence non-concentration at constant $p$ is due to Heckel and to Heckel and Riordan. At $p = \frac{1}{2}$, recent preprints by Howe, Huffman, Kohlmeyer, and Kruer (`hexagon:2611.00582v1`, anti-concentration on $n^{1/4 - \varepsilon}$ for every $n$, with normal approximations for $x > \frac{1}{3}$ in (4.1) and (5.1)) and by Chan (`hexagon:2612.04864v1`, both zigzag width exponents at $p = \frac{1}{2}$ across every $n$ with a Lean 4 formalisation, plus normal limits for $x > \frac{1}{3}$ in his written proof, eqs. XI(15) and X(4)) independently tackle $G(n, \frac{1}{2})$. Our proof uses no results from either preprint. At $p = \frac{1}{2}$, Chan established both width exponents prior to our extension and both preprints treat normal limits for $x > \frac{1}{3}$; what is new here at $p = \frac{1}{2}$ is the explicit Gaussian CLT on $(x_c(1/\ln 2), \frac{1}{3}]$, the single unified discrete normaliser across all of $(x_c, 1)$, and transfer to $G(n, m)$. For every constant $p \in (p_*, p_{\max}] \setminus \{\frac{1}{2}\}$, both width exponents and the Gaussian CLT on $(x_c(H), 1)$ in both $G(n, p)$ and $G(n, m)$ are new, as are the packed-phase upper width on $(0, 0.002]$ for $p \le p_*$, the packing transition $x_c(H)$ in the colour-class profile of every near-optimal colouring, the exact centre to $o(n/(\ln n)^3)$, quantitative equitable separation $\Omega(n/(\ln n)^3)$, and explicit constant-density endpoint-collapse subsequences.

## Verify in One Command

```bash
git clone https://github.com/jameskurz-personal/chromatic-number-random-graphs.git
cd chromatic-number-random-graphs
./verify_all.sh
```

The script exits `0` only if every check passes:

- **Six deterministic Python programs** (`scripts/`, run under `python3 -B -W error`, about one minute total), including [`scripts/verify_p_half_ball.py`](scripts/verify_p_half_ball.py), which certifies all 264 supply/packing rectangles, 212 uniqueness rectangles, analytic/Fourier/near-pair margins, $p_{\max} = 1 - e^{-100/143} > \frac{1}{2}$, $x_c(1/\ln 2) = 0.02905439186640361859\ldots$, and 524,288 exact rational insertion comparisons using 60-digit outward-rounded interval arithmetic (`mpmath.iv`).
- **Full Lean 4.37.0 build and kernel audit** (`lean/verify_all.sh`), compiling all `283,775` lines (`ChiGnpE2E` + `ChiGnpPHalf`) with `lake build --wfail`, replaying every module through `lake env leanchecker`, verifying standard axioms `[propext, Classical.choice, Quot.sound]` only, and matching all `86` main statements against [`lean/PalomarChallenge.lean`](lean/PalomarChallenge.lean) with 0 mismatches.

Use `./verify_all.sh --python-only` to run only the six Python scripts (about one minute), or `./verify_all.sh --lean-only` for the Lean build and audit.

### 5-Minute Referee Statement Check

Because the Lean kernel checks every formalized proof, a referee can audit the formalized statements directly in one Mathlib-only file, [`lean/PalomarChallenge.lean`](lean/PalomarChallenge.lean) (108 definitions and 86 theorem statements, tied to the proofs by a kernel-level comparator), plus the 59 analytic-core theorems in [`lean/ChiGnpPHalf/`](lean/ChiGnpPHalf/). Graphs are Mathlib's `SimpleGraph (Fin n)` and $\chi$ is Mathlib's `SimpleGraph.chromaticNumber`; `gnpProb` and `gnmProb` are exact finite sums over all graphs on `Fin n`. The [Lean guide](lean/README.md#from-theorem-to-declaration) maps each theorem to its Lean declaration.

## Scope & Open Questions

**Formalization scope:** The Lean 4.37.0 package (v5.1, `232` files, `283,775` lines) formally verifies Theorems 1.1–1.12 and Corollaries 1.13–1.14 in full across $0 \le p \le p_* = 1 - e^{-1/6}$ (`ChiGnpE2E`, `86` main theorems, including the full middle supply band of Theorem 1.6(a), Theorem 1.6(c), exponent attainment in Theorem 1.7(a), natural-density-one normality in Theorem 1.7(b), and Corollaries 1.13–1.14, with only the explicit Theorem 1.5 $k$-window scope documented in Section 21.1), together with the `ChiGnpPHalf` analytic core (`7` modules, `6,657` lines, `59` flagship theorems) covering the packing phase, discrete-Gaussian convex ordering, Boolean noise hypercontractivity/OGP, critical phase $x_c(1/\ln 2)$, equitable KL separation, and saddle barriers of Section 18. The end-to-end graph-level assembly across $p_* < p \le p_{\max} = 1 - e^{-100/143}$ in Section 18 is proved by conventional mathematical argument accompanied by the outward-rounded interval-arithmetic certificate `scripts/verify_p_half_ball.py`.

**Open mathematical questions:**
- **Limit law in the packed regime $0 < x \le x_c(H)$:** Theorem 1.10 settles the two-sided width exponent $\varpi_n = (1 - x)/2 + o(1)$ throughout $(0, x_c(H)]$, but the exact subpolynomial scale and limiting distribution there remain open.
- **Densities above $p_{\max} \approx 0.5031$:** Extending the matching-sum theory across $(p_{\max}, 1 - 1/e)$ (where the two-layer saddle stays positive) and finding the right centring above $1 - e^{-2} \approx 0.8647$.
- **Endpoint collapse windows:** Identifying the true smaller scale and limit law along the collapse subsequences at $p = c_0/\ln\ln n$ ($c_0 \ge 2$) and at $x \in \{0, 1\}$ for constant $p$.
- **Equitable colourings above $C/\ln n$:** Bridging from $C/\ln n$ to the constant-density results of Heckel and of Heckel and Panagiotou.

## Repository Layout

```text
.
├── README.md
├── verify_all.sh                 one-command verification (6 Python scripts + Lean 4.37.0)
├── paper/
│   ├── paper.pdf                 full manuscript
│   └── paper.tex                 LaTeX source
├── scripts/                      six deterministic Python verifiers
│   ├── verify_first_moment_and_harvest.py         thresholds, local limit theorem, planting
│   ├── verify_two_1d_engines.py                   identities behind the two second-moment arguments
│   ├── verify_unified_landscape_and_breakdown.py  overlap constants, breakdown at c = 2
│   ├── verify_v3_phase_transition.py              the cutoffs 17 and 52
│   ├── verify_v4_corridor.py                      constants and finite cases for Theorems 1.9 to 1.12
│   └── verify_p_half_ball.py                      outward-rounded interval certificate for Section 18 (past p = 1/2)
├── lean/                         Lean 4.37.0 libraries: ChiGnpE2E + ChiGnpPHalf (232 files, 283,775 lines, 86 + 59 main theorems)
├── assets/phase-diagram.svg      updated phase diagram
├── .github/workflows/verify.yml  CI running the same checks on every push
├── CITATION.cff
└── LICENSE                       MIT (code & Lean), CC BY 4.0 (manuscript & docs)
```

## About, Provenance & Links

James Kurz chose the problem and sequence of goals, designed the adversarial multi-model workflow, and made all decisions on mathematical scope and verification standards. AI systems (Claude, Astra, Gemini, and Grok) produced most of the proofs, exposition, verification scripts, and Lean code, with separate model families serving as hostile referees and literature auditors. The author has not checked every line of every written proof by hand, and the paper has not yet undergone external human peer review; corrections are welcome at `james.kurz@gmail.com`.

- [Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)
- [Lean 4 statements](lean/PalomarChallenge.lean) · [Lean guide](lean/README.md)
- [Zenodo (concept DOI — all versions)](https://doi.org/10.5281/zenodo.25644192) · [Hexagon](https://hexagonmath.org/2612.08071) · [Palomar](https://palomar-registry.org)
- Citation metadata: [`CITATION.cff`](CITATION.cff) (MIT License for code and Lean; CC BY 4.0 for manuscript and documentation).
