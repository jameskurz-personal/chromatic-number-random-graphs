module

public import ChiGnp.PhaseDiagramAllP
public import ChiGnp.V62AllPBounds
public import ChiGnp.V7BoundaryBounds

/-!
# Root Entrypoint for `ChiGnp` (Global All-$p$ Phase Diagram, v6.2, and v7.0 Analytic Bounds)

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Re-exports:
- `ChiGnp.PhaseDiagramAllP`: the global all-$p \in (0, 1)$ four-phase portrait, uniqueness of
  $x_c(H)$ and $x_-(H)$, absence of deeper packing cascades, and absence of a macroscopic
  second-moment wall throughout the free phase (Section 19).
- `ChiGnp.V62AllPBounds`: 40 audited theorems formalizing key analytic and counting bounds for
  Sections 24--26 (jammed endpoint $x_- < 3/10 < 1/3$, jammed margins and exchange loss,
  all-$p$ critical price $K(B) < 1$, record and planting bounds, group logarithmic tangent
  and tangent gap, and the left-boundary multiplier identity and bracket).
- `ChiGnp.V7BoundaryBounds`: 23 audited theorems formalizing key analytic and combinatorial
  bounds for Sections 30--33 (Lambert-W fixed point, uniqueness threshold $d \le e$, exact
  tree-martingale variance $v(d) = w - d w^2 / 2 > w^2$, non-extrapolation above $2e^2$,
  two-cycle construction for $d > e$, coupled integral identity, jammed/saturated ceiling
  bounds, boundary score slope positivity, jammed-to-packed scale jump, global overlap rate,
  bipartite component repair gain, Jensen loss, and Lipschitz-ratio log bound).
-/
