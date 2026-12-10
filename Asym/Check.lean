import Asym.DiscMain
import Asym.Thr6
import Asym.Bal11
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
