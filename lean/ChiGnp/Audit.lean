module

public import ChiGnp

/-!
# Axiom and Signature Audit for `ChiGnp`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Checks the type signature (`#check`) and kernel axiom dependencies (`#print axioms`) of all
25 flagship theorems in `ChiGnp.PhaseDiagramAllP`.
-/

@[expose] public section

#check @ChiGnp.PhaseDiagramAllP.psi_eq_one_sub_packI_div
#print axioms ChiGnp.PhaseDiagramAllP.psi_eq_one_sub_packI_div
#check @ChiGnp.PhaseDiagramAllP.sub_packJ_dgB_eq_phaseH
#print axioms ChiGnp.PhaseDiagramAllP.sub_packJ_dgB_eq_phaseH
#check @ChiGnp.PhaseDiagramAllP.dgP_zero_strictConvexOn
#print axioms ChiGnp.PhaseDiagramAllP.dgP_zero_strictConvexOn
#check @ChiGnp.PhaseDiagramAllP.tailT_strictConcaveOn
#print axioms ChiGnp.PhaseDiagramAllP.tailT_strictConcaveOn
#check @ChiGnp.PhaseDiagramAllP.phaseH_strictConcaveOn
#print axioms ChiGnp.PhaseDiagramAllP.phaseH_strictConcaveOn
#check @ChiGnp.PhaseDiagramAllP.tailT_geometric_sandwich
#print axioms ChiGnp.PhaseDiagramAllP.tailT_geometric_sandwich
#check @ChiGnp.PhaseDiagramAllP.dgB_one_lt_inv
#print axioms ChiGnp.PhaseDiagramAllP.dgB_one_lt_inv
#check @ChiGnp.PhaseDiagramAllP.existsUnique_critMean
#print axioms ChiGnp.PhaseDiagramAllP.existsUnique_critMean
#check @ChiGnp.PhaseDiagramAllP.existsUnique_critPhase
#print axioms ChiGnp.PhaseDiagramAllP.existsUnique_critPhase
#check @ChiGnp.PhaseDiagramAllP.critPhase_bounds
#print axioms ChiGnp.PhaseDiagramAllP.critPhase_bounds
#check @ChiGnp.PhaseDiagramAllP.phaseH_pos_of_lt_critMean
#print axioms ChiGnp.PhaseDiagramAllP.phaseH_pos_of_lt_critMean
#check @ChiGnp.PhaseDiagramAllP.phaseH_neg_of_gt_critMean
#print axioms ChiGnp.PhaseDiagramAllP.phaseH_neg_of_gt_critMean
#check @ChiGnp.PhaseDiagramAllP.existsUnique_jamMean
#print axioms ChiGnp.PhaseDiagramAllP.existsUnique_jamMean
#check @ChiGnp.PhaseDiagramAllP.jamPhase_bounds
#print axioms ChiGnp.PhaseDiagramAllP.jamPhase_bounds
#check @ChiGnp.PhaseDiagramAllP.tendsto_jamMean_div_exp
#print axioms ChiGnp.PhaseDiagramAllP.tendsto_jamMean_div_exp
#check @ChiGnp.PhaseDiagramAllP.tendsto_critMean_div_exp
#print axioms ChiGnp.PhaseDiagramAllP.tendsto_critMean_div_exp
#check @ChiGnp.PhaseDiagramAllP.prefixSlack_eq_tailMass_mul_prefixA
#print axioms ChiGnp.PhaseDiagramAllP.prefixSlack_eq_tailMass_mul_prefixA
#check @ChiGnp.PhaseDiagramAllP.dgP_prefixA_succ_sub
#print axioms ChiGnp.PhaseDiagramAllP.dgP_prefixA_succ_sub
#check @ChiGnp.PhaseDiagramAllP.free_phase_all_prefixes_pos
#print axioms ChiGnp.PhaseDiagramAllP.free_phase_all_prefixes_pos
#check @ChiGnp.PhaseDiagramAllP.remPhase_in_free_phase
#print axioms ChiGnp.PhaseDiagramAllP.remPhase_in_free_phase
#check @ChiGnp.PhaseDiagramAllP.packed_phase_no_cascade
#print axioms ChiGnp.PhaseDiagramAllP.packed_phase_no_cascade
#check @ChiGnp.PhaseDiagramAllP.intervalIntegral_quantileF
#print axioms ChiGnp.PhaseDiagramAllP.intervalIntegral_quantileF
#check @ChiGnp.PhaseDiagramAllP.bathtub_le_tsum
#print axioms ChiGnp.PhaseDiagramAllP.bathtub_le_tsum
#check @ChiGnp.PhaseDiagramAllP.free_phase_macroPairExp_neg
#print axioms ChiGnp.PhaseDiagramAllP.free_phase_macroPairExp_neg
#check @ChiGnp.PhaseDiagramAllP.free_phase_any_overlap_pattern_neg
#print axioms ChiGnp.PhaseDiagramAllP.free_phase_any_overlap_pattern_neg
