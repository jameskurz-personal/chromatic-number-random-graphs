module

public import ChiGnpE2E.Audit
public import ChiGnpPHalf.Audit
public import ChiGnp.Audit

/-!
# Root Axiom & Signature Audit Entrypoint (`Audit`)

Re-exports `ChiGnpE2E.Audit`, `ChiGnpPHalf.Audit`, and `ChiGnp.Audit`, which check the signatures
and kernel axiom dependencies of every public theorem in `ChiGnpE2E`, every flagship theorem in
`ChiGnpPHalf` and `ChiGnp.PhaseDiagramAllP`, and every wrapper in `PalomarSolution`.
-/
