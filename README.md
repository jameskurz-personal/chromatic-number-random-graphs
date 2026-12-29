# The Chromatic Number of Random Graphs: Fluctuations, Normal Limits, and the Complete Phase Diagram

**James Kurz** (`james.kurz@gmail.com` · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

Imagine assigning time slots to events. Two events that share a participant need different slots. If conflicts occur at random, how many slots will you need, and how much can that number change between two schedules with the same number of events?

The minimum is the graph’s **chromatic number**. Even when each pair has the same fixed chance of a conflict, the size of the fluctuations can change sharply as the number of events grows. The paper studies both independent edges and a fixed total number of edges. It identifies when large groups of compatible events are plentiful but too difficult to fit together.

At edge probability $1/2$, [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/2611.00582v1) established anti-concentration at radius $n^d$ for $0<d<1/4$. [Chan Tin Ping](https://hexagonmath.org/2612.04864v1) established the zigzag width bounds for the full sequence. Both written papers also give Gaussian comparisons in part of the cycle. This paper treats the packing transition and both graph models.

## Quick Verification

From the repository root, choose one command. The first needs Python 3 with venv support. The second also needs Git and [elan](https://github.com/leanprover/elan), and downloads the Mathlib cache.

```bash
./verify_all.sh --python-only
./verify_all.sh --lean-fast
```

The Python check runs ten programs and compares three certificates byte for byte. The fast Lean check builds and replays four modules and checks 65 named axiom reports. The full audit below can take several hours.

## What Is New

For fixed $0<p<1$, put $H=-1/\ln(1-p)$ and let $a$ be the largest size at which the expected number $\mu_a$ of independent sets is at least $1/\ln\ln n$ in $G(n,p)$. Write $b=a-1$. The phase $x_n=\ln\mu_a/\ln n$ tracks the supply of these sets. Its subsequential limits $x$ lie in $[0,1]$.

- Theorem 24.1 gives matching width and a normal limit on compact subsets of the packed and free band $(x_-(H),\min(1,2H))$ in both models. Here $x_-=0$ when $2H\ge1$. For $2H>1$ the width bounds also hold along the full sequence.
- Above $1-e^{-2}$, the two outer phases have different packing formulas. In the table, $\nu_a$ is the maximum number of disjoint independent $a$-sets. The quantity $w^*$ maximises twice the number of $a$-sets plus the number of $b$-sets in one disjoint family of independent sets.
- For fixed $0<p\le p_1=1-e^{-400/347}$, Theorems 26.1 and 1.18(c) give normal limits when $x_n\to0$, and when $x_n\to1$ with $(1-x_n)\ln n-2\ln\ln n\to+\infty$.
- On compact subsets of the packed and free band, Theorem 27.1 locates the chromatic number to error $n^{1-\delta}$ and determines the profile of every colouring within $o(n/\ln^3 n)$ colours of optimal. The constants depend on the density and phase range.

## Phase Diagram and Summary of Regimes

![Complete two-dimensional (p, x) four-phase diagram of the chromatic number across (0, 1)^2](assets/phase-diagram.svg)

| Density $p$ | Phase $x_n = \ln\mu_{\alpha_+}/\ln n$ | Behaviour of $\chi$ (both $G(n, p)$ and $G(n, m)$ unless noted) |
| :--- | :--- | :--- |
| $0 \le p \le (2 - \varepsilon)/\ln n$ | All $n$ | Two consecutive explicit values $K, K + 1$ |
| $\frac{1}{\ln n}\bigl(2 + A\frac{\ln\ln n}{\ln n}\bigr)$ | All $n$ | Two values for every $n$ iff $A < 17$ |
| $\frac{1}{\ln n}\bigl(4 + A'\frac{\ln\ln n}{\ln n}\bigr)$ to $\frac{c_0}{\ln\ln n}$ ($c_0 < 2$) | All $n$ | Normal law for every $n$ on explicit scale $\sigma_{\mathrm{tot}}$ (for $A' > 52$) |
| Fixed $0<p<1-e^{-2}$ | All $n$ for width, $0<x<1$ for normality | Width $n^{\max(x_n,1-x_n)/2+o(1)}$ and an interior normal limit including the packing transition. See the endpoint conditions above. |
| Critical $p = 1 - e^{-2} \approx 0.8647$ | Compact $X \subset (0, 1)$ | Matching width $n^{\frac{1}{2}\max(x_n, 1 - x_n) + o(1)}$ and Gaussian CLT across all compact $X \subset (0, 1)$ |
| Fixed $1 - e^{-2} < p < 1$, Jammed | Compact $X \subset (0, x_-(H))$ | Exact $\chi(G(n, p)) = \lceil(n - w^*)/(a - 2)\rceil$ whp; matching width $n^{(1 - x_n)/2 + o(1)}$ in both models |
| Fixed $1 - e^{-2} < p < 1$, Packed & Free | Compact $X \subset (x_-(H), 2H)$ | Matching width $n^{\frac{1}{2}\max(x_n, 1 - x_n) + o(1)}$ and Gaussian CLT across both packed and free phases |
| Fixed $1 - e^{-2} < p < 1$, Saturated | Compact $X \subset (2H, 1)$ | Exact $\chi(G) = \lceil(n - \nu_a)/(a - 1)\rceil$ whp + Gaussian CLT of width $n^{x_n/2 + o(1)}$ (below $n^{1/4}$ for $2H<x<1/2$ past $1 - e^{-4} \approx 0.9817$) |
| All fixed $p \in (0, 1)$, Feasible band | Compact $X \subset (x_-(H), \min(1, 2H))$ | Universal profile concentration for all colourings within $o(n/\ln^3 n)$ of $\chi$; $\chi_{\mathrm{eq}}(G) - \chi(G) \ge c\,n/\ln^3 n$ whp |
| $n^{-2/3}(\ln n)^2 \ll p \le C/\ln n$ | All $n$ | Equitable chromatic number $\chi_{\mathrm{eq}}$ takes two explicit values for every $n$ |

## Verification and Reproducibility

```bash
git clone https://github.com/jameskurz-personal/chromatic-number-random-graphs.git
cd chromatic-number-random-graphs
./verify_all.sh
```

- **Outward-rounded interval certificates (`./verify_all.sh --python-only`):** Ten deterministic Python programs (`python3 -B -W error`) using `mpmath.iv` outward-rounded arithmetic and exact rational checks, led by [`verify/verify_v62_allp_100d_iv.py`](verify/verify_v62_allp_100d_iv.py) + [`verify/certificate_v62_allp_100d.json`](verify/certificate_v62_allp_100d.json) (`9,271` closed interval boxes, `4,366` scalar checks, `37` phase-root enclosures at 26 densities to width $\le 10^{-112}$, `141` left-endpoint roots, full continuum covers across $A \in [1/20, 20]$ and jammed margins across $A \in [1/20, 99/100]$) and [`verify/verify_v62_allp_iv.py`](verify/verify_v62_allp_iv.py) (80-digit two-layer price table, equitable total-variation gaps, and `1,500` exact rational tangent identities), alongside the earlier 60-digit, 100-digit, and 115-digit certificates.
- **Lean 4.37.0** covers the sparse core subject to the [scope restrictions](lean/README.md), the Section 18 analytic core, selected results in Section 19 and 40 bounds for Sections 24–26. There are 239 Lean files with 287,687 lines, including two standalone tools. The other 237 files have 287,529 lines. The audit targets 4,475 distinct declarations. The proof modules have no `sorry`. The separate specification has 86 intentional stubs. The full audit checks 86 theorem types and 108 definitions against the solution.
- **Scope boundary:** The graph-level dense extensions (Sections 18 and 20–27) are proved analytically, reviewed by AI systems, and supported by the outward-rounded interval certificates above together with the Lean 4 analytic/counting modules `ChiGnpPHalf` and `ChiGnp.V62AllPBounds`; their full graph-level probabilistic assemblies are not yet formalized in Lean 4.

## Open Questions

- Determining the limiting distribution (and sharp variance constant) of $\nu_b$ and $\chi$ in the jammed phase $(0, x_-(H))$ for $p > 1 - e^{-2}$, and establishing the $0$-error jammed identity in $G(n, m)$.
- Extending the left-endpoint ($x_n \to 0$) and right-endpoint normal laws across $p_1 < p < 1 - e^{-2}$, and resolving the degenerate endpoints $x \in \{0, 1\}$ at the critical density $p = 1 - e^{-2}$.
- Determining the exact fluctuation law along the remaining right-endpoint collapse window $(1 - x_n)\ln n \le 2\ln\ln n + O(1)$ and at $p = c_0/\ln\ln n$ ($c_0 \ge 2$).
- Closing the gap for two-point concentration of $\chi_{\mathrm{eq}}$ between $C/\ln n$ and constant densities.
- Determining the boundary laws at $x_-(H)$ and $2H$ above $1-e^{-2}$ and the transition $\mu_a a^2/n\asymp1$ near the right endpoint.

A separate goal is to formalize the graph-level arguments in Sections 18 and 20–27.

## About and Links

James Kurz set the research program and sequence of goals, designed the adversarial multi-model verification workflow, and made all decisions on mathematical scope and standards. AI systems across independent model families (Anthropic, OpenAI, Google, and xAI) produced most of the written proofs, exposition, interval-arithmetic verifiers, and Lean code, with separate model families acting as adversarial referees and literature auditors. The author has not checked every line of every written proof by hand, and the paper has not yet undergone external human peer review; corrections are welcome at `james.kurz@gmail.com`.

- [Paper (PDF)](paper/paper.pdf) · [LaTeX source (self-contained)](paper/paper.tex)
- [Lean 4 statements](lean/PalomarChallenge.lean) · [Lean guide](lean/README.md)
- [Zenodo (concept DOI, all versions)](https://doi.org/10.5281/zenodo.25644192) · [Hexagon](https://hexagonmath.org/2612.08071) · [Palomar](https://palomar-registry.org)
- Citation metadata: [`CITATION.cff`](CITATION.cff) (MIT License for code and Lean; CC BY 4.0 for manuscript and documentation).
