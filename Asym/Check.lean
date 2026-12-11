import Asym.DiscMain
import Asym.Thr6
import Asym.Bal24
import Asym.DiscStar
-- continuum pieces (Lemmas C, H, R, ladder, main case analysis)
#print axioms Asym.lemmaC
#print axioms Asym.lemmaH
#print axioms Asym.lemmaR
#print axioms Asym.ladder
#print axioms Asym.asymptotic_lower_core
-- Lemma S (elementary, η = ε²/16)
#print axioms Asym.E_ge_half
#print axioms Asym.one_sided
#print axioms Asym.one_sided_up
#print axioms Asym.lemmaS_explicit
#print axioms Asym.lemmaS_holds
-- continuum results
#print axioms Asym.asymptotic_lower_unconditional
#print axioms Asym.asymptotic_lower_explicit
#print axioms Asym.asymptotic_rate
#print axioms Asym.J_half
#print axioms Asym.Jmin_bounds
#print axioms Asym.Jmin_limit
-- Lemma 0 (discrete → continuum) and the discrete theorem
#print axioms Asym.mono_decomp
#print axioms Asym.disc_reduction
#print axioms Asym.disc_lower
#print axioms Asym.disc_upper
#print axioms Asym.Mmin_bounds
#print axioms Asym.Mmin_ratio
#print axioms Asym.Mmin_limit
-- Proposition T: the second-order term for threshold colourings of the non-multiples
#print axioms Asym.lam_trick
#print axioms Asym.Thr.half_red_deficit
#print axioms Asym.Thr.core
#print axioms Asym.threshold_second_order_explicit
#print axioms Asym.threshold_second_order
#print axioms Asym.threshold_second_order_blue
#check @Asym.threshold_second_order
-- the matching upper bound (shifted half colouring) and the second-order term in the threshold class
#print axioms Asym.J_shift
#print axioms Asym.J_shift_opt
#print axioms Asym.JminThr_bounds
#print axioms Asym.JminThr_second_order
#print axioms Asym.Jmin_upper_second
#check @Asym.JminThr_bounds
#check @Asym.JminThr_second_order
#check @Asym.Jmin_upper_second
#check @Asym.monoTriples
#print Asym.monoTriples
#print Asym.Mmin
#check @Asym.Mmin_bounds
#check @Asym.Mmin_ratio
#check @Asym.Mmin_limit
#check @Asym.Jmin_limit
-- Theorem G: the second-order term for all colourings (balanced half-square identity)
#print axioms Asym.J_ge_split
#print axioms Asym.E_ge_half_ext
#print axioms Asym.bal_identity
#print axioms Asym.far_red_bound
#print axioms Asym.phi0_excess
#print axioms Asym.H_bound
#print axioms Asym.bal_core
#print axioms Asym.prop_G_ge
#print axioms Asym.prop_G_lt
#print axioms Asym.far_red_small
#print axioms Asym.hext_of_far
#print axioms Asym.G_core
#print axioms Asym.J_second_order
#print axioms Asym.Jmin_second_bounds
#print axioms Asym.Jmin_second_order
#print axioms Asym.disc_lower_second
#print axioms Asym.Mmin_lower_second
#check @Asym.J_second_order
#check @Asym.Jmin_second_bounds
#check @Asym.Jmin_second_order
#check @Asym.Mmin_lower_second
-- Theorem G3: the third-order term (red mass above the balanced point; two-threshold colouring)
#print axioms Asym.bathtub_sq
#print axioms Asym.red_above
#print axioms Asym.phi3_excess
#print axioms Asym.bal_core3
#print axioms Asym.prop_G3_ge
#print axioms Asym.prop_G3_lt
#print axioms Asym.final_arith3
#print axioms Asym.G_core3
#print axioms Asym.J_third_order
#print axioms Asym.disc_lower_third
#print axioms Asym.Mmin_lower_third
#print axioms Asym.J_two
#print axioms Asym.J_two_opt
#print axioms Asym.Jmin_upper_third
#print axioms Asym.Jmin_third_bounds
#print axioms Asym.Jmin_third_order
#check @Asym.J_third_order
#check @Asym.Jmin_third_bounds
#check @Asym.Jmin_third_order
#check @Asym.Mmin_lower_third
-- Theorem G4: the exact value J_min(a) = a/(8a³ + 4a² − 2a + 1) (a ≥ 32768)
#print axioms Asym.W0_seg
#print axioms Asym.red_above5
#print axioms Asym.phi5_excess
#print axioms Asym.Kt_swap
#print axioms Asym.ext_tri
#print axioms Asym.int_min_H
#print axioms Asym.H5_bound
#print axioms Asym.bal_core5
#print axioms Asym.prop_G5_ge
#print axioms Asym.prop_G5_lt
#print axioms Asym.bal_coreB
#print axioms Asym.prop_GB_ge
#print axioms Asym.prop_GB_lt
#print axioms Asym.final_arith5
#print axioms Asym.caseB_lt_arith
#print axioms Asym.caseC_arith
#print axioms Asym.G_core5
#print axioms Asym.J_exact
#print axioms Asym.disc_lower_exact
#print axioms Asym.Mmin_lower_exact
#print axioms Asym.J_star
#print axioms Asym.J_star_opt
#print axioms Asym.Jmin_upper_exact
#print axioms Asym.Jmin_exact
#print axioms Asym.Jmin_exact'
#print Asym.Dst
#check @Asym.J_exact
#check @Asym.Jmin_exact
#check @Asym.Jmin_exact'
#check @Asym.Mmin_lower_exact
-- Theorem G4 for a ≥ 128 (Lemma R′, Lemma H′, Lemma F′, the crude bound; re-tuned localisation)
#print axioms Asym.lemmaR2
#print axioms Asym.lemmaH2
#print axioms Asym.far_red_small2
#print axioms Asym.caseB_lt_arith2
#print axioms Asym.caseC_arith2
#print axioms Asym.prop_G3_crude
#print axioms Asym.crude_arith
#print axioms Asym.G_core6
#print axioms Asym.J_exact_128
#print axioms Asym.Jmin_exact_128
#print axioms Asym.Jmin_exact_128'
#print axioms Asym.disc_lower_exact_128
#print axioms Asym.Mmin_lower_exact_128
#print axioms Asym.third_le_exact
#print axioms Asym.J_third_order_128
#print axioms Asym.J_second_order_128
#print axioms Asym.Mmin_lower_third_128
#print axioms Asym.Mmin_lower_second_128
#check @Asym.lemmaR2
#check @Asym.lemmaH2
#check @Asym.J_exact_128
#check @Asym.Jmin_exact_128
#check @Asym.Jmin_exact_128'
#check @Asym.Mmin_lower_exact_128
#check @Asym.J_third_order_128
#check @Asym.J_second_order_128
-- Theorem G4 for a ≥ 64 (Lemma H₃, Lemma F₃, RR on the second half of a red block, the crude bound
-- with absorption; H_bound now for c ≥ 1/3 and bal_core3 for c > 0)
#print axioms Asym.lemmaH3
#print axioms Asym.far_red_small3
#print axioms Asym.hext_of_far3
#print axioms Asym.RR_ge_half
#print axioms Asym.prop_G3_crude2
#print axioms Asym.crude_arith2
#print axioms Asym.caseB_lt_arith3
#print axioms Asym.caseC_arith3
#print axioms Asym.G_core7
#print axioms Asym.J_exact_64
#print axioms Asym.Jmin_exact_64
#print axioms Asym.Jmin_exact_64'
#print axioms Asym.disc_lower_exact_64
#print axioms Asym.Mmin_lower_exact_64
#print axioms Asym.J_third_order_64
#print axioms Asym.J_second_order_64
#print axioms Asym.Mmin_lower_third_64
#print axioms Asym.Mmin_lower_second_64
#check @Asym.lemmaH3
#check @Asym.H_bound
#check @Asym.bal_core3
#check @Asym.J_exact_64
#check @Asym.Jmin_exact_64
#check @Asym.Mmin_lower_exact_64
#check @Asym.J_third_order_64
#check @Asym.J_second_order_64
-- the discrete upper bound for the exact constant (the reverse comparison, the discrete g*)
#print axioms Asym.J_congr_ctbl
#print axioms Asym.term1_rev
#print axioms Asym.term2_rev
#print axioms Asym.disc_reduction_rev
#print axioms Asym.J_colThr
#print axioms Asym.J_colStar
#print axioms Asym.mono_colStar
#print axioms Asym.Mmin_upper_exact
#print axioms Asym.Mmin_exact_64
#check @Asym.disc_reduction_rev
#check @Asym.Mmin_upper_exact
#check @Asym.Mmin_exact_64
