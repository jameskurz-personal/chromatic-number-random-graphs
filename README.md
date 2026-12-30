# Sharp Concentration and Gaussian Fluctuations of the Chromatic Number of Random Graphs

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

The chromatic number of a sparse random graph locks onto just two consecutive integers. Once edge density crosses a sharp threshold, it widens into a bell curve whose spread swings by powers of the graph size as the largest conflict-free groups grow. This paper follows that progression from the sparse two-value regime through uniform random graphs ($p = 1/2$) up to density $p_{\max} = 1 - e^{-100/143} \approx 0.503$, proving the Gaussian limit law at every interior phase on both sides of the packing transition in both random-edge models, with 86 Lean 4 statements covering the results up to $p = 1 - e^{-1/6}$.

[Read Paper I (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Lean 4 statements](lean/PalomarChallenge.lean) · [Companion Paper II (all fixed $p \in (0, 1)$)](https://github.com/jameskurz-personal/chromatic-number-dense-random-graphs) · [Sparse ER independent sets](https://github.com/jameskurz-personal/independent-set-fluctuations-sparse-random-graphs)

> **Companion note:** Version 4 (`2612.08071v4`) retains all numbered statements `1.1–1.18` from Version 3 while closing the Gaussian limit law across the packed phase $(0, x_c(H)]$ and at $x_c(H)$ itself for all fixed $p \le p_{\max}$ (Theorem 1.19), alongside a purely analytic proof of the uniqueness of $x_c(H)$ (Proposition 19.1). Fixed densities above $p_{\max}$ and the endpoint-phase limit laws across all fixed $p \in (0, 1)$ live in the standalone companion repository [`chromatic-number-dense-random-graphs`](https://github.com/jameskurz-personal/chromatic-number-dense-random-graphs); related sparse random-graph work on independent-set fluctuations lives in [`independent-set-fluctuations-sparse-random-graphs`](https://github.com/jameskurz-personal/independent-set-fluctuations-sparse-random-graphs). The archived 241-page monograph remains permanently available at [Zenodo `10.5281/zenodo.25776653`](https://zenodo.org/records/25776653).

## Main results

Unless noted, the results below hold in both the binomial random graph $G(n, p)$ and the uniform random graph $G(n, m)$ ($m = \lfloor p\binom{n}{2}\rfloor$) with common deterministic centres. Put $H = -1/\ln(1 - p)$, let $\alpha_+$ be the largest integer with expected independent-set count $\mu_{\alpha_+} \ge 1/\ln\ln n$, and let $x_n = \ln\mu_{\alpha_+}/\ln n$, which lies in $[-o(1), 1 + o(1)]$, track the independent-set supply cycle.

| Density $p$ | Behaviour of $\chi$ (and $\chi_{\mathrm{eq}}$) | Theorems |
| :--- | :--- | :--- |
| $n^{-2/3}(\ln n)^2 \ll p \le (2 - \varepsilon)/\ln n$ | Two consecutive explicit values $K, K + 1$ for every $n$ (and two consecutive values for all $p \le (2 - \varepsilon)/\ln n$); one value for almost all $m$ and almost all $n$ on the Theorem 1.1(c) ranges; log-normal colouring count and quiet planting | Thms. 1.1, 1.5; Cor. 1.2 |
| $\frac{1}{\ln n}\bigl(2 + A\frac{\ln\ln n}{\ln n}\bigr)$ | Two values for every $n$ if and only if $A < 17$ (moment methods break down above $2/\ln n$) | Thms. 1.3, 1.6(b); Cor. 1.17 |
| $p = c/\ln n$, $2 < c < 4$ | Gaussian CLT on natural density $2 - 4/c$ of $n$; two consecutive values on complementary density $4/c - 1$ | Thm. 1.6(c) |
| $\frac{1}{\ln n}\bigl(4 + A'\frac{\ln\ln n}{\ln n}\bigr)$ | Two values infinitely often iff $A' < 52$; Gaussian CLT for every $n$ if $A' > 52$ | Thm. 1.7(b) |
| $\frac{1}{\ln n}\bigl(4 + A'\frac{\ln\ln n}{\ln n}\bigr)$ to $\frac{c_0}{\ln\ln n}$ ($c_0 < 2$) | Gaussian CLT for every $n$ on explicit scale $\sigma_{\mathrm{tot}} = n^{\varpi_n + o(1)}$ | Thms. 1.7(a), 1.11(b) |
| $p = c_0/\ln\ln n$ ($c_0 \ge 2$) and above, $p \to 0$ | Matching width $n^{\varpi_n + o(1)}$ for every $n$; Gaussian CLT on interior phases $(0, 1)$; crowding breaks $\sigma_{\mathrm{tot}}$ infinitely often at $c_0/\ln\ln n$ | Thms. 1.9–1.12 |
| $\frac{1}{\ln n}\bigl(4 + A'\frac{\ln\ln n}{\ln n}\bigr) \le p(n) \le p_{\max}$ ($A' > 52$) | Matching fluctuation width $n^{\varpi_n + o(1)}$ along every integer $n$ ($\varpi_n = \frac{1}{2}\max(x_n, 1 - x_n) + o(1)$ for $p\ln n \to \infty$); matching-sum comparison in $G(n, p)$ | Thms. 1.9, 1.10 |
| Fixed $p \in (0, p_{\max}]$ (including $p = 1/2$) | Unique packing transition $x_c(H) \in (0, 0.04)$ ($x_c(1/\ln 2) \approx 0.029054$); Gaussian CLT at every interior phase $x \in (0, 1)$ (scale $\hat\sigma_n$ on $(x_c, 1)$, attenuated scale $\widetilde\sigma_n$ with exact $L^2$ linear representation on $(0, x_c]$) | Thms. 1.11(c), 1.13, 1.19; Prop. 19.1 |
| Fixed $p \in [1 - e^{-2/13}, p_{\max}]$ | Universal class-size profile concentration for all near-optimal colourings (first-order kink at $x_c(H)$), centre to $o(n/\ln^3 n)$, and $\chi_{\mathrm{eq}} - \chi = \Omega(n/\ln^3 n)$ whp | Thm. 1.13; Cor. 1.14; Props. 1.15–1.16 |
| $n^{-2/3}(\ln n)^2 \ll p \le C/\ln n$ | Equitable chromatic number $\chi_{\mathrm{eq}}$ takes two explicit values for every $n$, with no transition at $2/\ln n$ or $4/\ln n$ | Thms. 1.4, 1.8; Cor. 1.18 |

<details>
<summary>What changed from Version 3 (2612.08071v3) to Version 4</summary>

Version 3 proved the Gaussian limit law at $p = 1/2$ only above the packing transition $x_c(1/\ln 2) \approx 0.029054$ (and only above $0.002$ when $p < 1 - e^{-2/13}$). Version 4 proves the Gaussian limit law at every interior phase $x \in (0, 1)$, on both sides of $x_c(H)$ and at $x_c(H)$ itself, for every fixed $p \le p_{\max}$ in both $G(n, p)$ and $G(n, m)$ (Theorem 1.19), replaces the interval-cover uniqueness check of $x_c(H)$ with a purely analytic proof (Proposition 19.1), and deduces Theorem 1.7(c) directly from Theorem 1.10 (with the independent planting-only proof archived at [Zenodo `10.5281/zenodo.25776653`](https://zenodo.org/records/25776653)). Every statement of Version 3 keeps its exact numbering (`1.1–1.18`). The Lean names `main_cor_1_13_*` and `main_cor_1_14_*` keep an earlier numbering and refer to Corollaries 1.17 and 1.18.

</details>

## Repository layout

- `paper/paper.pdf` and `paper/paper.tex`: Paper I manuscript (Version 4 / `2612.08071v4`).
- `lean/`: Lean 4.37.0 formalisation (`ChiGnpE2E`, `ChiGnpPHalf`, `ChiGnp`, `PalomarChallenge.lean`, `PalomarSolution.lean`, `tools/`, `verify_all.sh`, and [`lean/README.md`](lean/README.md)).
- `scripts/`: six deterministic Python verification suites (`verify_first_moment_and_harvest.py`, `verify_two_1d_engines.py`, `verify_unified_landscape_and_breakdown.py`, `verify_v3_phase_transition.py`, `verify_v4_corridor.py`, `verify_p_half_ball.py`).
- `verify/verify_v6_intervals.py`: 115-digit outward-rounded `mpmath.iv` interval certificate for $x_c(1/\ln 2)$ and the packed-phase attenuation curve.
- `verify_all.sh`: one-command runner for Paper I Python checks and Lean 4.37.0 verification.

## Verification and reproducibility

Run the deterministic Python and interval-arithmetic checks, or build the fast Lean 4 analytic core, from the repository root:

```bash
./verify_all.sh                # All 7 Paper I Python/interval checks (+ fast Lean check if lake is installed)
./verify_all.sh --python-only  # All 7 Paper I Python/interval checks only
./verify_all.sh --lean-fast    # Fast Lean 4.37.0 build, kernel replay & axiom check (ChiGnp targets)
./verify_all.sh --lean-only    # Full Lean 4.37.0 build, kernel replay & axiom check across all modules
```

- **Lean 4.37.0 formalisation (`lean/`):**
  - `ChiGnpE2E` (`lean/PalomarChallenge.lean` and `lean/PalomarSolution.lean`): end-to-end formalisation of 86 declarations covering Theorems 1.1–1.12 and Corollaries 1.2, 1.17, and 1.18 up to $p_* = 1 - e^{-1/6}$ (84 corresponding to numbered results plus 2 auxiliary statements), subject to the explicit technical scope notes in Section 23.1 and [`lean/README.md`](lean/README.md). Compatible with the [Palomar Registry](https://palomar-registry.org) (`module` headers on every Lean file, Mathlib-only `PalomarChallenge.lean`, zero `sorry` in proofs, zero custom axioms).
  - `ChiGnpPHalf`: 59 analytic-core theorems for Section 18 (packing root, two-branch bounds, discrete-Gaussian convex order, $x_c(1/\ln 2)$, hypercontractivity, equitable KL gap, saddle barriers).
  - `ChiGnp/PhaseDiagramAllP.lean`: 25 theorems for Section 19 (analytic uniqueness and bounds of $x_c(H)$ and $x_-(H)$ and small-$H$ asymptotics). The `ChiGnp` library also ships the shared companion-paper modules `V62AllPBounds` and `V7BoundaryBounds`.
  - All Lean proof files begin with `module`, compile with zero warnings under `lake build --wfail` with zero `sorry` and zero `native_decide`, and depend only on the standard axioms `[propext, Classical.choice, Quot.sound]`.
- **Deterministic Python and outward-rounded interval certificates (`scripts/`, `verify/`):**
  - Seven scripts cover Paper I under `python3 -B -W error`, including `scripts/verify_p_half_ball.py` (60-digit `mpmath.iv`, 264 rational rectangles for Lemma 18.2, 524,288 exact rational insertion-domination checks) and `verify/verify_v6_intervals.py` (115-digit `mpmath.iv`, 80-digit enclosure of $x_c(1/\ln 2)$, packed-phase attenuation curve).
- **Explicit verification boundary:** The graph-level probabilistic assemblies of Sections 18 and 20 (above $p_*$ through $p_{\max}$ and the packed-phase CLT of Theorem 1.19) rest on conventional mathematical proof in `paper/paper.pdf`, cross-family adversarial audits, and the interval certificates and Lean analytic cores above; they are not yet formalised end-to-end at the graph level in Lean 4.

## Open questions (within $p \le p_{\max}$)

- Determining the exact smaller fluctuation scale and limiting distribution in the intermediate crowding window at $p = c_0/\ln\ln n$ ($c_0 \ge 2$) and along $2H = \ln\ln n + \frac{1}{2}\ln H + O(1)$.
- Bridging two-point concentration of $\chi_{\mathrm{eq}}$ across densities between $C/\ln n$ and the constant-density regime, and deciding one-point concentration of $\chi_{\mathrm{eq}}$ for almost all $n$ at $p = c/\ln n$ ($c \ge 2$).
- Extending the end-to-end graph-level Lean 4 proofs beyond $p_* = 1 - e^{-1/6}$ to cover Sections 18 and 20.

For fixed $p \in (0, 1)$, including densities above $p_{\max}$ and the limit laws at the endpoint phases $x_n \to 0$ and $x_n \to 1$, see [`chromatic-number-dense-random-graphs`](https://github.com/jameskurz-personal/chromatic-number-dense-random-graphs).

## Program Context

This is Paper I of the two-paper binomial coloring series in **Program I (Random-Graph Coloring & Independent Sets)** ([`program-random-graph-coloring`](https://github.com/jameskurz-personal?tab=repositories&q=topic:program-random-graph-coloring)), covering densities from the sparse threshold through $p_{\max} \approx 0.503$ and the packing transition at $p = 1/2$.

Paper II ([`chromatic-number-dense-random-graphs`](https://github.com/jameskurz-personal/chromatic-number-dense-random-graphs)) takes over across all fixed $p \in (0, 1)$ with the full four-phase diagram and exact integer formulas. At constant average degree, [`independent-set-fluctuations-sparse-random-graphs`](https://github.com/jameskurz-personal/independent-set-fluctuations-sparse-random-graphs) treats $G(N, d/N)$, while [`chromatic-number-random-regular-graphs`](https://github.com/jameskurz-personal/chromatic-number-random-regular-graphs), [`fractional-chromatic-number-random-graphs`](https://github.com/jameskurz-personal/fractional-chromatic-number-random-graphs), [`list-chromatic-gap-random-graphs`](https://github.com/jameskurz-personal/list-chromatic-gap-random-graphs), and [`chromatic-number-random-hypergraphs`](https://github.com/jameskurz-personal/chromatic-number-random-hypergraphs) study the regular, fractional, list, and hypergraph variants. The full index of all seven research programs is at [`jameskurz-personal`](https://github.com/jameskurz-personal/jameskurz-personal).

## About and links

James Kurz selected the research program, sequence of goals, verification standards, and multi-model adversarial refereeing workflow. AI systems from Anthropic, OpenAI, Google, and xAI produced most of the written proofs, exposition, verification scripts, and Lean 4 code, with separate model families acting as independent adversarial referees and literature auditors. The author has not checked every line of every proof by hand, and the manuscript has not undergone external human peer review; corrections are welcome at `james.kurz@gmail.com`.

- [Paper I (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)
- [Companion Paper II (`chromatic-number-dense-random-graphs`)](https://github.com/jameskurz-personal/chromatic-number-dense-random-graphs) ([Hexagon `2612.12242`](https://hexagonmath.org/abs/2612.12242)) · [Sparse ER independent sets (`independent-set-fluctuations-sparse-random-graphs`)](https://github.com/jameskurz-personal/independent-set-fluctuations-sparse-random-graphs)
- [Lean 4 statements](lean/PalomarChallenge.lean) · [Lean guide](lean/README.md)
- [Zenodo concept DOI (all versions)](https://doi.org/10.5281/zenodo.25644192) · [Archived monograph (Zenodo v7.0.0)](https://doi.org/10.5281/zenodo.25776653) · [Hexagon `2612.08071`](https://hexagonmath.org/2612.08071) · [Palomar Registry](https://palomar-registry.org)
- Licences: [MIT License](LICENSE) for code, Lean 4 libraries, scripts, and CI; [CC BY 4.0](paper/LICENSE.md) for manuscript, figures, and documentation. Citation metadata: [`CITATION.cff`](CITATION.cff).
