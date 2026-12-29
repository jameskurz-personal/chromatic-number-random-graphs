module

public import ChiGnpE2E
public import PalomarSolution

/-! # Axiom and Signature Audit, part 5 of 5 (v5.1 closure modules & Palomar wrappers). See `ChiGnpE2E.Audit`. -/

@[expose] public section

-- `ChiGnpE2E.Theorem16aFull` (8 theorems)
#check @ChiGnpE2E.stdNormalCDF_strictMono
#print axioms ChiGnpE2E.stdNormalCDF_strictMono
#check @ChiGnpE2E.v3Range_of_narrow
#print axioms ChiGnpE2E.v3Range_of_narrow
#check @ChiGnpE2E.tendsto_of_split_strictMono
#print axioms ChiGnpE2E.tendsto_of_split_strictMono
#check @ChiGnpE2E.integral_rounded_eq_stdNormalCDF
#print axioms ChiGnpE2E.integral_rounded_eq_stdNormalCDF
#check @ChiGnpE2E.v3_narrow_sigmaTot_sub_sigmaOne_zero
#print axioms ChiGnpE2E.v3_narrow_sigmaTot_sub_sigmaOne_zero
#check @ChiGnpE2E.v3_narrow_H_gt_half_Ra_and_sigma_zero
#print axioms ChiGnpE2E.v3_narrow_H_gt_half_Ra_and_sigma_zero
#check @ChiGnpE2E.main_thm_1_6a_full_trichotomy
#print axioms ChiGnpE2E.main_thm_1_6a_full_trichotomy
#check @ChiGnpE2E.main_thm_1_6a_full_concentration_iff
#print axioms ChiGnpE2E.main_thm_1_6a_full_concentration_iff
-- `ChiGnpE2E.Theorem16cCoexistence` (5 theorems)
#check @ChiGnpE2E.tendsto_density_range_of_Icc
#print axioms ChiGnpE2E.tendsto_density_range_of_Icc
#check @ChiGnpE2E.exists_diagonal_exact_density
#print axioms ChiGnpE2E.exists_diagonal_exact_density
#check @ChiGnpE2E.v3_phase_eq_fract_alpha0
#print axioms ChiGnpE2E.v3_phase_eq_fract_alpha0
#check @ChiGnpE2E.log_ratio_facts_two_to_four
#print axioms ChiGnpE2E.log_ratio_facts_two_to_four
#check @ChiGnpE2E.main_thm_1_6c_coexistence
#print axioms ChiGnpE2E.main_thm_1_6c_coexistence
-- `ChiGnpE2E.Theorem17aAttainment` (17 theorems)
#check @ChiGnpE2E.tendsto_logL_div_L_atTop
#print axioms ChiGnpE2E.tendsto_logL_div_L_atTop
#check @ChiGnpE2E.v3L_log_le_div100
#print axioms ChiGnpE2E.v3L_log_le_div100
#check @ChiGnpE2E.log_min_pos
#print axioms ChiGnpE2E.log_min_pos
#check @ChiGnpE2E.log_max_pos
#print axioms ChiGnpE2E.log_max_pos
#check @ChiGnpE2E.min_div_pos
#print axioms ChiGnpE2E.min_div_pos
#check @ChiGnpE2E.max_div_pos
#print axioms ChiGnpE2E.max_div_pos
#check @ChiGnpE2E.exp_nat_mul_log
#print axioms ChiGnpE2E.exp_nat_mul_log
#check @ChiGnpE2E.log_one_add_ge_half
#print axioms ChiGnpE2E.log_one_add_ge_half
#check @ChiGnpE2E.mu_sq_log_one_add_ge_min
#print axioms ChiGnpE2E.mu_sq_log_one_add_ge_min
#check @ChiGnpE2E.mu_sq_log_one_add_le_sq_div
#print axioms ChiGnpE2E.mu_sq_log_one_add_le_sq_div
#check @ChiGnpE2E.v3_s0_D_pos_of_norm
#print axioms ChiGnpE2E.v3_s0_D_pos_of_norm
#check @ChiGnpE2E.v3_log_sigmaOne_div_L_tendsto
#print axioms ChiGnpE2E.v3_log_sigmaOne_div_L_tendsto
#check @ChiGnpE2E.v3_log_sigmaTot_div_L_tendsto
#print axioms ChiGnpE2E.v3_log_sigmaTot_div_L_tendsto
#check @ChiGnpE2E.v3Mu_step_bounds
#print axioms ChiGnpE2E.v3Mu_step_bounds
#check @ChiGnpE2E.exists_phase_hitting_subseq
#print axioms ChiGnpE2E.exists_phase_hitting_subseq
#check @ChiGnpE2E.main_thm_1_7a_exponents_log
#print axioms ChiGnpE2E.main_thm_1_7a_exponents_log
#check @ChiGnpE2E.main_thm_1_7a_exponents_rpow
#print axioms ChiGnpE2E.main_thm_1_7a_exponents_rpow
-- `ChiGnpE2E.Theorem17bDensityOne` (5 theorems)
#check @ChiGnpE2E.win52P_antitone
#print axioms ChiGnpE2E.win52P_antitone
#check @ChiGnpE2E.tendsto_inf_principal_of_strictMono
#print axioms ChiGnpE2E.tendsto_inf_principal_of_strictMono
#check @ChiGnpE2E.win52GoodSet_density_one
#print axioms ChiGnpE2E.win52GoodSet_density_one
#check @ChiGnpE2E.win52SigmaTot_tendsto_atTop_on_goodSet
#print axioms ChiGnpE2E.win52SigmaTot_tendsto_atTop_on_goodSet
#check @ChiGnpE2E.main_thm_1_7b_density_one
#print axioms ChiGnpE2E.main_thm_1_7b_density_one
-- `ChiGnpE2E.Corollaries113And114` (4 theorems)
#check @ChiGnpE2E.log_one_add_le_sqrt
#print axioms ChiGnpE2E.log_one_add_le_sqrt
#check @ChiGnpE2E.v3ExtendedSigma_tendsto_zero_of_le_critP
#print axioms ChiGnpE2E.v3ExtendedSigma_tendsto_zero_of_le_critP
#check @ChiGnpE2E.main_cor_1_13_all_sequences_up_to_4
#print axioms ChiGnpE2E.main_cor_1_13_all_sequences_up_to_4
#check @ChiGnpE2E.main_cor_1_14_ordinary_vs_equitable
#print axioms ChiGnpE2E.main_cor_1_14_ordinary_vs_equitable
-- `ChiGnpE2E.V51MainAndAudit` (9 theorems)
#check @ChiGnpE2E.v51ExtendedSigma_eq
#print axioms ChiGnpE2E.v51ExtendedSigma_eq
#check @ChiGnpE2E.v51_main_thm_1_6a_full_trichotomy
#print axioms ChiGnpE2E.v51_main_thm_1_6a_full_trichotomy
#check @ChiGnpE2E.v51_main_thm_1_6a_full_concentration_iff
#print axioms ChiGnpE2E.v51_main_thm_1_6a_full_concentration_iff
#check @ChiGnpE2E.v51_main_thm_1_6c_coexistence
#print axioms ChiGnpE2E.v51_main_thm_1_6c_coexistence
#check @ChiGnpE2E.v51_main_thm_1_7a_exponents_log
#print axioms ChiGnpE2E.v51_main_thm_1_7a_exponents_log
#check @ChiGnpE2E.v51_main_thm_1_7a_exponents_rpow
#print axioms ChiGnpE2E.v51_main_thm_1_7a_exponents_rpow
#check @ChiGnpE2E.v51_main_thm_1_7b_density_one
#print axioms ChiGnpE2E.v51_main_thm_1_7b_density_one
#check @ChiGnpE2E.v51_main_cor_1_13_all_sequences_up_to_4
#print axioms ChiGnpE2E.v51_main_cor_1_13_all_sequences_up_to_4
#check @ChiGnpE2E.v51_main_cor_1_14_ordinary_vs_equitable
#print axioms ChiGnpE2E.v51_main_cor_1_14_ordinary_vs_equitable
-- `PalomarSolution` v5.1 wrappers (8 theorems)
#check @PalomarChiGnpE2E.main_thm_1_6a_full_trichotomy
#print axioms PalomarChiGnpE2E.main_thm_1_6a_full_trichotomy
#check @PalomarChiGnpE2E.main_thm_1_6a_full_concentration_iff
#print axioms PalomarChiGnpE2E.main_thm_1_6a_full_concentration_iff
#check @PalomarChiGnpE2E.main_thm_1_6c_coexistence
#print axioms PalomarChiGnpE2E.main_thm_1_6c_coexistence
#check @PalomarChiGnpE2E.main_thm_1_7a_exponents_log
#print axioms PalomarChiGnpE2E.main_thm_1_7a_exponents_log
#check @PalomarChiGnpE2E.main_thm_1_7a_exponents_rpow
#print axioms PalomarChiGnpE2E.main_thm_1_7a_exponents_rpow
#check @PalomarChiGnpE2E.main_thm_1_7b_density_one
#print axioms PalomarChiGnpE2E.main_thm_1_7b_density_one
#check @PalomarChiGnpE2E.main_cor_1_13_all_sequences_up_to_4
#print axioms PalomarChiGnpE2E.main_cor_1_13_all_sequences_up_to_4
#check @PalomarChiGnpE2E.main_cor_1_14_ordinary_vs_equitable
#print axioms PalomarChiGnpE2E.main_cor_1_14_ordinary_vs_equitable
