# Fluctuations, Phase Transitions, and Limit Laws for the Chromatic Number of Random Graphs

**James Kurz** · Independent Researcher (`james.kurz@gmail.com` · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

Assigning conflict-free time slots to $n$ events when pairs conflict independently with probability $p$ (or with a fixed total of $m = \lfloor p\binom{n}{2}\rfloor$ conflicts) is measured by the **chromatic number** $\chi$. Even at a fixed conflict probability $p$, the random spread of $\chi$ swings by powers of $n$ as $n$ crosses each transition in the size of the largest conflict-free groups.

This paper determines the exact fluctuation scales and normal limit laws across all four dense phase interiors (free, packed, saturated, and jammed) in both $G(n, p)$ and $G(n, m)$, resolves the right-endpoint collapse window up to bounded collision degree $D \le e$ via a Lambert-$W$ tree-martingale CLT and at diverging collision degree $D \to \infty$ via bipartite component repair, and settles the critical density $p = 1 - e^{-2}$ together with the non-zero-score sides of the high-density phase boundaries. Two narrow regimes remain explicitly open: the limiting distribution for finite collision degree $D > e$, and the zero-score boundary strips at $x_-(H)$ and $x = 2H$.

- **Full Monograph (241 pages):** [`paper/paper.pdf`](paper/paper.pdf) · [`paper/paper.tex`](paper/paper.tex)
- **Reader's Edition (24 pages):** [`paper/readers_edition.pdf`](paper/readers_edition.pdf) · [`paper/readers_edition.tex`](paper/readers_edition.tex) (self-contained overview, main theorem statements, blueprints of the five proof mechanisms, benchmark tables, and a 34-section index)

At edge probability $p = 1/2$, [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/2611.00582v1) proved anti-concentration at radius $n^d$ for $0 < d < 1/4$, and [Chan Tin Ping](https://hexagonmath.org/2612.04864v1) established the zigzag width bounds along the full sequence, with Gaussian comparisons in part of the cycle. The present monograph treats all densities $p \in (0, 1)$, all four dense phases, both graph models, and the transition windows at the endpoints and phase boundaries.

## What Is New in Version 7.0

Version 7.0 extends Version 6.2 (`10.5281/zenodo.25772324`) with four new sections (Sections 30–33 of [`paper/paper.pdf`](paper/paper.pdf)) and a companion Lean 4 module (`ChiGnp/V7BoundaryBounds.lean`):

1. **Jammed-phase exact identity, Gaussian CLT, and saturated integer round-up (Sections 22 and 30):** For every fixed $p > 1 - e^{-2}$ ($A = 2H < 1$) and every compact subset of the jammed interior $(0, x_-(H))$ (and along $x_n \to 0$ with $C_n + 1 \ge \varepsilon$), the chromatic number satisfies $\chi = \lceil(n - w^*)/(a - 2)\rceil$ whp in both $G(n, p)$ and $G(n, m)$ and obeys a Gaussian CLT with explicit standard deviation $s_n/(a - 2)$. In the saturated phase $(2H, 1)$, combining Theorem 1.20 with Berge-acyclicity of the $a$-set hypergraph yields the exact integer round-up identity $\chi(G) = \lceil\chi_f(G)\rceil$ whp in both models (Corollary 22.1, so $\chi - \chi_f < 1$ whp, contrasting with the $\Theta(n/\ln^2 n)$ integrality gap below $1 - e^{-2}$). Section 30 also proves that no single-residual $b$-completion works at $p = 1/2$ and that the jammed packing LP has no cheap fractional dual prices.
2. **Endpoint collapse windows and Lambert-$W$ tree-martingale CLT (Section 31):** For $p < 1 - e^{-2}$ ($A > 1$) in the right-endpoint collapse window where the collision degree $D = \mu_r r^2/n \to d_0 \in (0, \infty)$, the fluctuation scale is $\Theta(\sqrt{n}/r)$ for all bounded $d_0 > 0$, and for $0 \le d_0 \le e$ the centred chromatic number is asymptotically normal with explicit variance factor $v(d_0) = w - \frac{1}{2} d_0 w^2$, where $w = e^{-d_0 w} = W(d_0)/d_0$. When $D \to \infty$ with $\ln D = o(\ln n)$, a bipartite component-repair argument gives a Gaussian CLT across both sides of the wrap in $G(n, p)$ and $G(n, m)$.
3. **Critical density $p = 1 - e^{-2}$ and high-density phase boundaries (Sections 32–33):** Unified residual-entropy location gives the exact deterministic excess $n(\ell + |\ln D|)/L^3$ at $A = 1$, proves that any fixed-depth residual truncation fails on the negative side of $x_-(H)$, and establishes a small-pool two-denominator second moment that yields the critical $A = 1$ lower width and CLTs together with normal limits on both sides of $x_-(H)$ and $x = 2H$ away from the zero-score boundary strips.
4. **Reader's Edition and Lean 4.37.0 v7 bounds:** A self-contained 24-page guide ([`paper/readers_edition.pdf`](paper/readers_edition.pdf)), two new deterministic Python verifiers (`scripts/verify_v7_jammed.py` and `scripts/verify_v7_boundaries.py`), and 23 new audited Lean 4 theorems in [`lean/ChiGnp/V7BoundaryBounds.lean`](lean/ChiGnp/V7BoundaryBounds.lean).

## Quick Verification

From the repository root, choose one command. The first needs Python 3 with `venv` support. The second also needs Git and [elan](https://github.com/leanprover/elan) and downloads the prebuilt Mathlib cache.

```bash
./verify_all.sh --python-only
./verify_all.sh --lean-fast
```

The Python check runs twelve deterministic programs (`python3 -B -W error`) and compares three JSON interval certificates byte for byte. The fast Lean check builds and replays six modules (`PhaseDiagramAllP`, `Audit`, `V62AllPBounds`, `V62Audit`, `V7BoundaryBounds`, `V7Audit`) and verifies 88 named axiom reports. Running `./verify_all.sh` without flags runs the full five-gate Lean audit, which takes several hours.

## Phase Diagram and Summary of Regimes

For fixed $0 < p < 1$, put $H = -1/\ln(1 - p)$, $A = 2H$, and let $a$ be the largest size at which the expected number $\mu_a$ of independent sets in $G(n, p)$ is at least $1/\ln\ln n$. The cycle phase $x_n = \ln\mu_a/\ln n \in [0, 1]$ tracks the supply of $a$-sets.

![Four-phase diagram of the chromatic number across (p, x) in (0, 1)^2](assets/phase-diagram.svg)

| Density $p$ | Phase / Window | Behaviour of $\chi$ (both $G(n, p)$ and $G(n, m)$ unless noted) |
| :--- | :--- | :--- |
| $0 \le p \le (2 - \varepsilon)/\ln n$ | All $n$ | Two consecutive explicit values $K, K + 1$ |
| $\frac{1}{\ln n}\bigl(2 + \Lambda\frac{\ln\ln n}{\ln n}\bigr)$ | All $n$ | Two values for every $n$ iff $\Lambda < 17$ |
| $\frac{1}{\ln n}\bigl(4 + \Lambda'\frac{\ln\ln n}{\ln n}\bigr)$ to $\frac{c_0}{\ln\ln n}$ ($c_0 < 2$) | All $n$ | Normal law for every $n$ on explicit scale $\sigma_{\mathrm{tot}}$ (for $\Lambda' > 52$) |
| Fixed $0 < p < 1 - e^{-2}$ ($A > 1$) | Packed & Free, $(0, 1)$ | Matching width $n^{\max(x_n, 1-x_n)/2 + o(1)}$ along all $n$; Gaussian CLT on $(0, 1)$ and at $x_n \to 0$ for $p \le p_1 \approx 0.684$ |
| Fixed $0 < p < 1 - e^{-2}$ ($A > 1$) | Collapse $D = \mu_r r^2/n \to d_0 \in [0, e]$ | Exact width $\Theta(\sqrt{n}/r)$ (all bounded $d_0 > 0$); Lambert-$W$ tree-martingale CLT with $v(d_0) = w - \frac{1}{2} d_0 w^2$ ($0 \le d_0 \le e$) |
| Fixed $0 < p < 1 - e^{-2}$ ($A > 1$) | Wrap $D \to \infty$, $\ln D = o(\ln n)$ | Gaussian CLT across both sides of the wrap via bipartite component repair |
| Critical $p = 1 - e^{-2} \approx 0.8647$ ($A = 1$) | Interior & critical endpoints | Exact deterministic excess $n(\ell + |\ln D|)/L^3$; matching lower width and Gaussian CLTs up to the endpoint windows |
| Fixed $1 - e^{-2} < p < 1$ ($A < 1$), Jammed | $(0, x_-(H))$ & $x_n \to 0$ | Exact $\chi = \lceil(n - w^*)/(a - 2)\rceil$ whp and Gaussian CLT on scale $s_n/(a - 2)$ in both $G(n, p)$ and $G(n, m)$ |
| Fixed $1 - e^{-2} < p < 1$ ($A < 1$), Packed & Free | $(x_-(H), 2H)$ | Matching width $n^{\max(x_n, 1-x_n)/2 + o(1)}$ and Gaussian CLT across both phases; shrinking-margin CLTs toward $x_-$ and $2H$ |
| Fixed $1 - e^{-2} < p < 1$ ($A < 1$), Saturated | $(2H, 1)$ | Exact $\chi(G) = \lceil(n - \nu_a)/(a - 1)\rceil = \lceil\chi_f(G)\rceil$ whp + Gaussian CLT of width $n^{x_n/2 + o(1)}$ (below $n^{1/4}$ past $1 - e^{-4} \approx 0.9817$) |
| All fixed $p \in (0, 1)$, Feasible band | $(x_-(H), \min(1, 2H))$ | Universal profile concentration for all colourings within $o(n/\ln^3 n)$ of $\chi$; $\chi_{\mathrm{eq}}(G) - \chi(G) \ge c\,n/\ln^3 n$ whp |
| $n^{-2/3}(\ln n)^2 \ll p \le C/\ln n$ | All $n$ | Equitable chromatic number $\chi_{\mathrm{eq}}$ takes two explicit values for every $n$ |

## Verification and Reproducibility

- **Deterministic Python and outward-rounded interval certificates (`./verify_all.sh --python-only`):** Twelve deterministic scripts run under `python3 -B -W error`, combining `mpmath.iv` outward-rounded interval arithmetic, exact rational checks, and exact enumeration:
  - [`verify/verify_v62_allp_100d_iv.py`](verify/verify_v62_allp_100d_iv.py) + [`verify/certificate_v62_allp_100d.json`](verify/certificate_v62_allp_100d.json) (`9,271` closed boxes, `4,366` scalar checks, `37` phase-root enclosures to width $\le 10^{-112}$, continuum covers over $A \in [1/20, 20]$).
  - [`scripts/verify_v7_jammed.py`](scripts/verify_v7_jammed.py): jammed-phase batch slope, exact matchings, LP dual obstruction, and $p = 1/2$ residual check.
  - [`scripts/verify_v7_boundaries.py`](scripts/verify_v7_boundaries.py): Lambert-$W$ variance identity $v(d) = w - \frac{1}{2} d w^2$ and two-cycle obstruction above $e$, exact finite-tree recursion, boundary score slope $P_* > 0$, scale jump $1/(1 - A)$ at $x_-$, and global overlap rate bounds.
- **Lean 4.37.0 formalisation (`lean/`):** Covers the sparse core subject to the [scope restrictions](lean/README.md), the Section 18 analytic core (`ChiGnpPHalf`), the Section 19 global four-phase portrait (`ChiGnp.PhaseDiagramAllP`, 25 theorems), the v6.2 bounds (`ChiGnp.V62AllPBounds`, 40 theorems), and the v7.0 boundary and Lambert-$W$ bounds (`ChiGnp.V7BoundaryBounds`, 23 theorems). The `lean/` tree contains 239 library/audit files (288,233 lines; 241 files and 288,391 lines including the two standalone runners in `lean/tools/`), all starting with `module`, targeting 4,498 audited named declarations under standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` in proof files.
- **Scope boundary:** The graph-level probabilistic assemblies in Sections 18, 20–27, and 30–33 rest on conventional mathematical proof, adversarial cross-model audits, and the interval/deterministic verifiers above together with the Lean 4 analytic modules `ChiGnpPHalf`, `ChiGnp.V62AllPBounds`, and `ChiGnp.V7BoundaryBounds`; their full graph-level probabilistic assemblies are not yet formalised in Lean 4.

## Open Questions

- Determining the limiting distribution of $\chi$ in the right-endpoint collapse window when the collision degree $D = \mu_r r^2/n \to d_0 \in (e, \infty)$ (above the local tree-uniqueness threshold $e$, where the exact width order $\Theta(\sqrt{n}/r)$ is established in Section 31).
- Determining the exact crossover distribution inside the narrow zero-score boundary strips $|S_N| = o(L^{-C_0})$ around $x_-(H)$ (where the standard deviation jumps by the factor $1/(1 - A)$) and around $x = 2H$ for $p > 1 - e^{-2}$.
- Extending the left-endpoint CLT ($x_n \to 0$) across $p_1 < p < 1 - e^{-2}$, and settling the intermediate crowding regime $p = c_0/\ln\ln n$ ($c_0 \ge 2$).
- Closing the gap for two-point concentration of $\chi_{\mathrm{eq}}$ between $C/\ln n$ and constant densities.
- Formalising the graph-level dense assemblies of Sections 18, 20–27, and 30–33 in Lean 4.

## About and Links

James Kurz set the research program and sequence of goals, designed the adversarial multi-model verification workflow, and made all decisions on mathematical scope and standards. AI systems across independent model families produced most of the written proofs, exposition, interval-arithmetic verifiers, and Lean code, with separate model families acting as adversarial referees and literature auditors. The author has not checked every line of every written proof by hand, and the paper has not yet undergone external human peer review; corrections are welcome at `james.kurz@gmail.com`.

- [Full Monograph (PDF, 241 pp.)](paper/paper.pdf) · [Monograph LaTeX source](paper/paper.tex)
- [Reader's Edition (PDF, 24 pp.)](paper/readers_edition.pdf) · [Reader's Edition LaTeX source](paper/readers_edition.tex)
- [Lean 4 statements](lean/PalomarChallenge.lean) · [Lean guide](lean/README.md)
- [Zenodo (concept DOI, all versions)](https://doi.org/10.5281/zenodo.25644192) · [Hexagon](https://hexagonmath.org/2612.08071) · [Palomar](https://palomar-registry.org)
- Citation metadata: [`CITATION.cff`](CITATION.cff) (MIT License for code and Lean; CC BY 4.0 for manuscript and documentation).
