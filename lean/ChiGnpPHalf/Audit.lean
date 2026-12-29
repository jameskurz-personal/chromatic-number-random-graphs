module

public import ChiGnpPHalf

/-!
# Axiom and Signature Audit for `ChiGnpPHalf`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Checks the type signature (`#check`) and kernel axiom dependencies (`#print axioms`) of all
59 flagship theorems in `ChiGnpPHalf`.
-/

@[expose] public section

#check @ChiGnpPHalf.pMax_gt_half
#print axioms ChiGnpPHalf.pMax_gt_half
#check @ChiGnpPHalf.vMin_gt_0849
#print axioms ChiGnpPHalf.vMin_gt_0849
#check @ChiGnpPHalf.packJ_strictMono
#print axioms ChiGnpPHalf.packJ_strictMono
#check @ChiGnpPHalf.existsUnique_packingRoot
#print axioms ChiGnpPHalf.existsUnique_packingRoot
#check @ChiGnpPHalf.packJ_typicalFrac_le
#print axioms ChiGnpPHalf.packJ_typicalFrac_le
#check @ChiGnpPHalf.two_mul_branchK_lt_creation
#print axioms ChiGnpPHalf.two_mul_branchK_lt_creation
#check @ChiGnpPHalf.three_mul_branchK_sub_one_lt_nu
#print axioms ChiGnpPHalf.three_mul_branchK_sub_one_lt_nu
#check @ChiGnpPHalf.intermediate_overlap_margin
#print axioms ChiGnpPHalf.intermediate_overlap_margin
#check @ChiGnpPHalf.macro_far_pair_cauchy_gt_1002
#print axioms ChiGnpPHalf.macro_far_pair_cauchy_gt_1002
#check @ChiGnpPHalf.macro_far_pair_jensen_tilt_lt_ten
#print axioms ChiGnpPHalf.macro_far_pair_jensen_tilt_lt_ten
#check @ChiGnpPHalf.macro_far_pair_jensen_bound
#print axioms ChiGnpPHalf.macro_far_pair_jensen_bound
#check @ChiGnpPHalf.near_pair_four_q_lt_ten
#print axioms ChiGnpPHalf.near_pair_four_q_lt_ten
#check @ChiGnpPHalf.near_pair_heavy_column_lt_neg_twenty
#print axioms ChiGnpPHalf.near_pair_heavy_column_lt_neg_twenty
#check @ChiGnpPHalf.near_pair_entropy_budget_lt
#print axioms ChiGnpPHalf.near_pair_entropy_budget_lt
#check @ChiGnpPHalf.dgMean_strictMono_z
#print axioms ChiGnpPHalf.dgMean_strictMono_z
#check @ChiGnpPHalf.dgMean_strictMono_A
#print axioms ChiGnpPHalf.dgMean_strictMono_A
#check @ChiGnpPHalf.existsUnique_dgTilt
#print axioms ChiGnpPHalf.existsUnique_dgTilt
#check @ChiGnpPHalf.dgUnrestZ_eq_theta
#print axioms ChiGnpPHalf.dgUnrestZ_eq_theta
#check @ChiGnpPHalf.dgUnrestVar_le
#print axioms ChiGnpPHalf.dgUnrestVar_le
#check @ChiGnpPHalf.dgUnrestMGF_le
#print axioms ChiGnpPHalf.dgUnrestMGF_le
#check @ChiGnpPHalf.convexOrder_of_single_interval
#print axioms ChiGnpPHalf.convexOrder_of_single_interval
#check @ChiGnpPHalf.ft_convexOrder_dgUnrest
#print axioms ChiGnpPHalf.ft_convexOrder_dgUnrest
#check @ChiGnpPHalf.ftVar_le
#print axioms ChiGnpPHalf.ftVar_le
#check @ChiGnpPHalf.ftMGF_le
#print axioms ChiGnpPHalf.ftMGF_le
#check @ChiGnpPHalf.coord_decrement_le_prob
#print axioms ChiGnpPHalf.coord_decrement_le_prob
#check @ChiGnpPHalf.entropy_inc_le_quad
#print axioms ChiGnpPHalf.entropy_inc_le_quad
#check @ChiGnpPHalf.vW_increment_bound
#print axioms ChiGnpPHalf.vW_increment_bound
#check @ChiGnpPHalf.log_one_add_diff_le_two_mul_min
#print axioms ChiGnpPHalf.log_one_add_diff_le_two_mul_min
#check @ChiGnpPHalf.probeBext_gt_t
#print axioms ChiGnpPHalf.probeBext_gt_t
#check @ChiGnpPHalf.probe_convergence_obstruction
#print axioms ChiGnpPHalf.probe_convergence_obstruction
#check @ChiGnpPHalf.packGap_pos_at_lo
#print axioms ChiGnpPHalf.packGap_pos_at_lo
#check @ChiGnpPHalf.packGap_neg_at_hi
#print axioms ChiGnpPHalf.packGap_neg_at_hi
#check @ChiGnpPHalf.packGap_strictAnti_halfA
#print axioms ChiGnpPHalf.packGap_strictAnti_halfA
#check @ChiGnpPHalf.existsUnique_criticalPhase_halfA
#print axioms ChiGnpPHalf.existsUnique_criticalPhase_halfA
#check @ChiGnpPHalf.packingRoot_lt_dgB_halfA
#print axioms ChiGnpPHalf.packingRoot_lt_dgB_halfA
#check @ChiGnpPHalf.one_bit_hypercontractivity
#print axioms ChiGnpPHalf.one_bit_hypercontractivity
#check @ChiGnpPHalf.boolNoiseForm_eq_walsh
#print axioms ChiGnpPHalf.boolNoiseForm_eq_walsh
#check @ChiGnpPHalf.boolNoiseForm_cauchy_schwarz
#print axioms ChiGnpPHalf.boolNoiseForm_cauchy_schwarz
#check @ChiGnpPHalf.boolean_noise_hypercontractivity
#print axioms ChiGnpPHalf.boolean_noise_hypercontractivity
#check @ChiGnpPHalf.hypercontractive_class_sum_bound
#print axioms ChiGnpPHalf.hypercontractive_class_sum_bound
#check @ChiGnpPHalf.ogpPhi_le_near_t
#print axioms ChiGnpPHalf.ogpPhi_le_near_t
#check @ChiGnpPHalf.ogpPhi_ge_quad
#print axioms ChiGnpPHalf.ogpPhi_ge_quad
#check @ChiGnpPHalf.ogp_rate_neg_explicit
#print axioms ChiGnpPHalf.ogp_rate_neg_explicit
#check @ChiGnpPHalf.ogp_overlap_trans
#print axioms ChiGnpPHalf.ogp_overlap_trans
#check @ChiGnpPHalf.sign_base_coupling_law
#print axioms ChiGnpPHalf.sign_base_coupling_law
#check @ChiGnpPHalf.pNoiseForm_eq_fourier
#print axioms ChiGnpPHalf.pNoiseForm_eq_fourier
#check @ChiGnpPHalf.hasDerivAt_pNoiseForm
#print axioms ChiGnpPHalf.hasDerivAt_pNoiseForm
#check @ChiGnpPHalf.ou_variance_interpolation
#print axioms ChiGnpPHalf.ou_variance_interpolation
#check @ChiGnpPHalf.ou_variance_le_two_mul_half_integral
#print axioms ChiGnpPHalf.ou_variance_le_two_mul_half_integral
#check @ChiGnpPHalf.klDiv_nonneg
#print axioms ChiGnpPHalf.klDiv_nonneg
#check @ChiGnpPHalf.klDiv_pos_of_ne
#print axioms ChiGnpPHalf.klDiv_pos_of_ne
#check @ChiGnpPHalf.klDiv_pythagorean_fNat
#print axioms ChiGnpPHalf.klDiv_pythagorean_fNat
#check @ChiGnpPHalf.klDiv_fNat_le_zero
#print axioms ChiGnpPHalf.klDiv_fNat_le_zero
#check @ChiGnpPHalf.equitable_kl_gap_pos
#print axioms ChiGnpPHalf.equitable_kl_gap_pos
#check @ChiGnpPHalf.critical_slope_jump_halfA
#print axioms ChiGnpPHalf.critical_slope_jump_halfA
#check @ChiGnpPHalf.saddleBarrier_iff
#print axioms ChiGnpPHalf.saddleBarrier_iff
#check @ChiGnpPHalf.uniform_saddle_slack_iff
#print axioms ChiGnpPHalf.uniform_saddle_slack_iff
#check @ChiGnpPHalf.saddleBarrier_ordering
#print axioms ChiGnpPHalf.saddleBarrier_ordering
#check @ChiGnpPHalf.half_density_saddle_diagnostics
#print axioms ChiGnpPHalf.half_density_saddle_diagnostics
