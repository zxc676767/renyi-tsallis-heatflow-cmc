/-
  RenyiCMC.lean
  Root module and #print axioms audit for the Lean 4.16.0 formalization of:
  "Sharp Breakdown of Complete Monotonicity and Concavity for Renyi and Tsallis Entropies
   Along the Heat Flow"
-/
import RenyiCMC.IntervalCerts
import RenyiCMC.SpectralAlgebra

#print axioms RenyiCMC.tsallis3_bessel_J0_negative
#print axioms RenyiCMC.exp_taylor_enclosures
#print axioms RenyiCMC.renyi8_concavity_breakdown_s5
#print axioms RenyiCMC.renyi2_deriv9_breakdown_s_half
#print axioms RenyiCMC.renyi3_deriv5_breakdown_s4
#print axioms RenyiCMC.renyi4_deriv4_breakdown_s4
#print axioms RenyiCMC.renyi5_deriv3_breakdown_s4
#print axioms RenyiCMC.tsallis5_deriv5_breakdown_s5
#print axioms RenyiCMC.vieta_leading_coeff_all_m_ge_3
#print axioms RenyiCMC.OrdField.rhp_reciprocal_pos
#print axioms RenyiCMC.OrdField.almost_periodic_limsup_pos
#print axioms RenyiCMC.OrdField.renyi_1d_sos_dissipation_identity
#print axioms RenyiCMC.OrdField.renyi_1d_concavity_all_alpha_le_3
#print axioms RenyiCMC.OrdField.cosine_power_nonconcavity_all_alpha_gt_3
#print axioms RenyiCMC.OrdField.renyi_multivar_alpha_1_to_2_all_d
#print axioms RenyiCMC.OrdField.renyi_multivar_dim1_to_4_alpha3_sos
#print axioms RenyiCMC.OrdField.renyi_power_potential_high_d_limit
#print axioms RenyiCMC.renyi_multivar_high_d_sos_poly_cert
#print axioms RenyiCMC.bernoulli_tuple_variance_nat
