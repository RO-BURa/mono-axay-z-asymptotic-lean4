import Asym.Upper
-- conditional pieces (Lemmas C, H, R, ladder, main case analysis)
#print axioms Asym.lemmaC
#print axioms Asym.lemmaH
#print axioms Asym.lemmaR
#print axioms Asym.ladder
#print axioms Asym.asymptotic_lower_core
#print axioms Asym.asymptotic_lower
-- Lemma S (elementary, η = ε²/16)
#print axioms Asym.E_ge_half
#print axioms Asym.one_sided
#print axioms Asym.one_sided_up
#print axioms Asym.lemmaS_explicit
#print axioms Asym.lemmaS_holds
-- unconditional results
#print axioms Asym.asymptotic_lower_unconditional
#print axioms Asym.asymptotic_lower_explicit
#print axioms Asym.asymptotic_rate
#print axioms Asym.J_half
#print axioms Asym.Jmin_bounds
#print axioms Asym.Jmin_limit
#check @Asym.lemmaS_explicit
#check @Asym.asymptotic_rate
#check @Asym.J_half
#check @Asym.Jmin_bounds
#check @Asym.Jmin_limit
