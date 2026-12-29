# Sharp Fluctuations, Phase Transitions, and Exact Asymptotics for the Chromatic Number of Random Graphs

**James Kurz** (`james.kurz@gmail.com` · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

How many colours does a random graph need if neighbours must have different colours? Even at the same size and edge density, two graphs can give different answers. The [paper](paper/paper.pdf) asks how far apart those answers typically are.

Bollobás determined the classical first-order asymptotic of the chromatic number $\chi(G(n, p))$ at constant edge density, while later work settled two-point concentration in the sparse regime and non-concentration along subsequences at constant density. At a fixed edge probability up to $p_1 = 1 - e^{-400/347} \approx 0.68423$ (including $p = \frac{1}{2}$), the spread repeatedly grows and shrinks as the graph gets larger. We determine its exponent for every graph size in the asymptotic limit. Inside each cycle the fluctuations, after centring and scaling, approach a bell curve. Both results hold whether edges are chosen independently ($G(n, p)$) or their total number is fixed ($G(n, m)$).

Above $1 - e^{-2} \approx 0.86466$, two outer parts of each cycle admit exact formulas with high probability. The saturated formula holds in both models (and above $1 - e^{-4} \approx 0.98168$, the width drops below $n^{1/4}$ on $(2H, \frac{1}{2})$). The jammed formula is proved for independent edges, and the size of the jammed fluctuations remains open.

A result covering every phase remains open for $p_1 < p \le 1 - e^{-2}$. Above $1 - e^{-2}$ the width and limiting law remain open on the middle interval $(x_-(H), 2H)$. The general left endpoint $x_n \to 0^+$ and the right endpoint outside Theorem 1.18(c) also remain open.

## Phase Diagram and Main Results

![Two-dimensional (p, x) four-phase diagram of the chromatic number across (0, 1)^2](assets/phase-diagram.svg)

| Density $p$ | Behaviour of $\chi$ | Source |
| :--- | :--- | :--- |
| $0 \le p \le (2 - \varepsilon)/\ln n$ | Two consecutive values in both models. The common explicit pair $K, K + 1$ requires $n^{-2/3}(\ln n)^2 \ll p$. See Theorem 1.1(b,c) for the one-value cases. | Thm. 1.1, Cor. 1.2 |
| $\frac{1}{\ln n}\left(2 + A\frac{\ln\ln n}{\ln n}\right)$ | Two values for every $n$ if and only if $A < 17$ (both models) | Thm. 1.6 |
| $c/\ln n$ with $2 < c < 4$ | Two values on density $4/c - 1$ of $n$; normal law on density $2 - 4/c$ (both models) | Thm. 1.6 |
| $\frac{1}{\ln n}\left(4 + A'\frac{\ln\ln n}{\ln n}\right)$ | Two values infinitely often if and only if $A' < 52$; normal law for every $n$ when $A' > 52$ (both models) | Thm. 1.7 |
| $(4 + A'\ln\ln n/\ln n)/\ln n \le p \le c_0/\ln\ln n$, fixed $A' > 52$, $c_0 < 2$ | Normal law for every $n$ on the explicit scale $\sigma_{\mathrm{tot}}$ (both models) | Thms. 1.7, 1.11 |
| $c_0/\ln\ln n$ ($c_0 \ge 2$) through $p \to 0$ | Width $n^{\varpi_n + o(1)}$ for every $n$; normal law on $(0, 1)$; scale $\sigma_{\mathrm{tot}}$ fails infinitely often at $c_0/\ln\ln n$ | Thms. 1.10–1.12 |
| Fixed $0 < p \le p_{\max} = 1 - e^{-100/143} \approx 0.5031$ (includes $p = \frac{1}{2}$) | Width $n^{\varpi_n + o(1)}$ for every $n$ across $[0, 1]$; normal limit for $x_n \to x \in (0, 1)$ plus sharp right-endpoint CLT ($L^2$ representation of the log matching sum on $(0, x_c(H)]$); profile kink at $x_c(H)$; collapse along selected endpoint subsequences on $\hat\sigma_n$ at $x \in \{0, 1\}$ (both models) | Thms. 1.9–1.11, 1.13, 1.17, 1.18, Cor. 1.14, Prop. 1.15 |
| Fixed $p_{\max} < p \le p_1 = 1 - e^{-400/347} \approx 0.6842$ | Width $n^{\varpi_n + o(1)}$ for every $n$ across $[0, 1]$; normal limit for $x_n \to x \in (0, 1)$ (both packed $\widetilde\sigma_n$ and free $\hat\sigma_n$) plus sharp right-endpoint CLT in both models; separate certified two-layer windows at $p = 0.70$ ($[0.4, 0.8]$) and $p = 0.74$ ($[0.5, 0.6]$) | Thms. 1.17, 1.18 |
| All fixed $p \in (0, 1)$ | Unique $x_c(H), x_-(H)$; four-phase portrait; no deeper cascade; no macroscopic second-moment wall in free phase (key phase-diagram properties Lean 4 verified); second-order maximum packing $\nu_b$ on $(0, \min(2H, \frac{1}{3}))$ | Thms. 1.17(b), 1.19 |
| Fixed $p \in (1 - e^{-2}, 1)$ ($p > 0.8647$), outer phases (fraction $1 - m_* \to 1$) | Exact formulas on both outer phases: saturated $(2H, 1)$ has $\chi = \lceil(n - \nu_a)/(a - 1)\rceil$ whp + Gaussian CLT in both models (width drops below $n^{1/4}$ above $1 - e^{-4} \approx 0.9817$); jammed $(0, x_-(H))$ has $\chi(G(n, p)) = \lceil(n - w^*)/(a - 2)\rceil$ whp + second-order $w^*$ | Thms. 1.20, 1.22, Cor. 1.21 |
| $n^{-2/3}(\ln n)^2 \ll p \le C/\ln n$ | Equitable chromatic number $\chi_{\mathrm{eq}}$ takes two explicit values for every $n$ (both models) | Thms. 1.4, 1.8 |

Here $H = -1/\ln(1 - p)$, $\mu_j = \binom{n}{j}(1 - p)^{\binom{j}{2}}$, $a = \max\{j : \mu_j \ge 1/\ln\ln n\}$ and $b = a - 1$. The phase $x_n = \ln\mu_a/\ln n$ has limits in $[0, 1]$. For fixed $0 < p \le p_1$, the width exponent is $\varpi_n = \frac{1}{2}\max(x_n, 1 - x_n) + o(1)$. The certificate calls $x_-(H)$ `x_1`. The number $\nu_j$ counts a maximum disjoint family of independent $j$-sets. The maximum $w^*$ allows both sizes $a, b$ together, with weights 2 and 1 respectively.

## Verification and Scope

```bash
git clone https://github.com/jameskurz-personal/chromatic-number-random-graphs.git
cd chromatic-number-random-graphs
./verify_all.sh
```

The local runner and CI execute seven Python checks under `python3 -B -W error`. The first two entries below describe checks in that suite. The third is a separate byte-for-byte replay with `mpmath 1.3.0`:

- [`scripts/verify_p_half_ball.py`](scripts/verify_p_half_ball.py): 60-digit outward-rounded interval-arithmetic certificate (`mpmath.iv`) covering the Section 18 supply/packing rectangles, uniqueness boxes, analytic margins, and 524,288 exact rational insertion comparisons.
- [`verify/verify_v6_intervals.py`](verify/verify_v6_intervals.py): 115-digit outward-rounded interval-arithmetic certificate (`mpmath.iv`) covering 80-digit enclosures of $x_c(H)$ and $x_-(H)$ across 20 densities in $(0, 1)$ (including $p_1 = 1 - e^{-400/347}$), the packed-phase attenuation curve at $p = \frac{1}{2}$, the exact strict-template boundary $2H_\dagger$ and $p_\dagger$ (904 derivative boxes), continuum covers across $[2.1364, 2.86]$, $[2.08, 2.14]$, and $[1.735, 2.08]$, the two-layer windows at $p = 0.70$ and $p = 0.74$, the all-$H$ near-pair ratio, exact finite-menu identities, jammed-phase feasibility windows, and 6,573 exact dummy-vertex identities.
- **Separate replay.** [`verify/verify_v61_100d_iv.py`](verify/verify_v61_100d_iv.py) and [`verify/certificate_v61_100d.json`](verify/certificate_v61_100d.json): standalone 100-digit outward-rounded interval certificate (1,888 closed boxes across 25 continuum covers, 236 strict scalar comparisons, 154 exact exponent bounds, and 16 benchmark roots enclosed to width $\le 10^{-110}$; replayable byte-for-byte via `python3 -B verify/verify_v61_100d_iv.py > replay.json && cmp verify/certificate_v61_100d.json replay.json`).

Running `./verify_all.sh --lean-only` builds and audits the Lean 4.37.0 formalization (`235` library and audit files, `286,932` lines, excluding the 2 standalone runners in `lean/tools/`; `237` Lean files and `287,090` lines total; `4,435` audited theorems, standard axioms `[propext, Classical.choice, Quot.sound]` only, zero `sorry` in proof modules) across five gates: source hygiene and toolchain, strict build (`lake build --wfail`), full kernel replay (`leanchecker`), axiom sweep (`tools/AxiomSweep.lean`), and statement matching (`tools/KernelCompare.lean`) against [`lean/PalomarChallenge.lean`](lean/PalomarChallenge.lean). It comprises `ChiGnpE2E` (`86` main theorems covering Theorems 1.1–1.12 and Corollaries 1.23–1.24 up to $p_* = 1 - e^{-1/6}$), `ChiGnpPHalf` (`59` flagship analytic-core theorems for Section 18), and `ChiGnp.PhaseDiagramAllP` (`25` flagship theorems, `183` declarations verifying uniqueness, $0 < x_c < \min(1, 2H)$, the jammed boundary and small-$2H$ asymptotics, the prefix inequalities, and the free-phase macroscopic bound of Section 19).

The graph-level assembly across $p_* < p \le p_{\max}$ (Section 18) and the dense graph-level v6.1 extensions in Sections 20–23 (Theorems 1.17–1.18, 1.20, 1.22, and Corollary 1.21) are proved analytically and supported by the outward-rounded interval certificates above; they are not yet formalized in Lean 4.

## Repository Layout

```text
.
├── README.md
├── verify_all.sh                  one-command verification (7 Python scripts + Lean 4.37.0)
├── paper/
│   ├── paper.pdf                  full manuscript
│   └── paper.tex                  LaTeX source
├── scripts/                       six deterministic Python verifiers (v1–v5.1)
│   ├── verify_first_moment_and_harvest.py
│   ├── verify_two_1d_engines.py
│   ├── verify_unified_landscape_and_breakdown.py
│   ├── verify_v3_phase_transition.py
│   ├── verify_v4_corridor.py
│   └── verify_p_half_ball.py
├── verify/
│   ├── verify_v6_intervals.py     115-digit outward-rounded interval certificate (Sections 19–23)
│   ├── verify_v61_100d_iv.py      100-digit outward-rounded interval verifier (1,888 boxes, width <= 10^-110)
│   └── certificate_v61_100d.json  byte-identical 100-digit certificate receipt
├── lean/                          Lean 4.37.0: ChiGnpE2E + ChiGnpPHalf + ChiGnp (235 library/audit files, 286,932 lines; 237 Lean files total incl. tools/)
├── assets/
│   ├── phase-diagram.svg          2D (p, x) four-phase diagram
│   └── social-preview.png         GitHub social preview card (1280x640)
├── .github/workflows/verify.yml   CI running Python checks and Lean audit
├── CITATION.cff
└── LICENSE                        MIT (code & Lean), CC BY 4.0 (manuscript & docs)
```

## Open Questions

- Pushing all-phase width and the interior $(0, 1)$ normal limit past $p_1 = 1 - e^{-400/347} \approx 0.6842$ across $(p_1, 1 - e^{-2}]$ and onto the middle packed and free phases $(x_-(H), 2H)$ above $1 - e^{-2}$.
- Determining the fluctuation scale and limiting law of $w^*$ in the jammed phase ($p > 1 - e^{-2}$, $0 < x < x_-(H)$), and establishing the $0$-error jammed identity in $G(n, m)$.
- Identifying the exact smaller scale and limit law along the remaining endpoint collapse subsequences at $p = c_0/\ln\ln n$ ($c_0 \ge 2$) and at $x \in \{0, 1\}$ (outside the sharp right-endpoint window $(1 - x_n)\ln n - 2\ln\ln n \to +\infty$).
- Bridging two-point concentration of the equitable chromatic number $\chi_{\mathrm{eq}}$ from $C/\ln n$ to constant densities.

## About and Links

James Kurz chose the research program and sequence of goals, designed the adversarial multi-model workflow, and made all decisions on mathematical scope and verification standards. AI systems across independent model families (Anthropic, OpenAI, Google, and xAI) produced most of the proofs, exposition, verification scripts, and Lean code, with separate model families serving as adversarial referees and literature auditors. The author has not checked every line of every written proof by hand, and the paper has not yet undergone external human peer review; corrections are welcome at `james.kurz@gmail.com`.

- [Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)
- [Lean 4 statements](lean/PalomarChallenge.lean) · [Lean guide](lean/README.md)
- [Zenodo (concept DOI, all versions)](https://doi.org/10.5281/zenodo.25644192) · [Hexagon](https://hexagonmath.org/2612.08071) · [Palomar](https://palomar-registry.org)
- Citation metadata: [`CITATION.cff`](CITATION.cff) (MIT License for code and Lean; CC BY 4.0 for manuscript and documentation).
