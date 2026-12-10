import Asym.DiscMain
import Asym.Thr6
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
