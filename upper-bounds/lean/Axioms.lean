import KHoles

/-! `lake env lean Axioms.lean` prints the axioms on which the theorems depend.
A gap in a proof would appear here as `sorryAx`. -/

#print axioms KHoles.lead_ne_zero
#print axioms KHoles.above_or_below
#print axioms KHoles.rAbove_iff
#print axioms KHoles.openDown_iff
#print axioms KHoles.above_iff_of_open
#print axioms KHoles.cap_two
#print axioms KHoles.cap_three
#print axioms KHoles.isCap_three_iff
#print axioms KHoles.no_four
#print axioms KHoles.blockCaps_sum
#print axioms KHoles.isHole_iff_chains
#print axioms KHoles.holes_sum
#print axioms KHoles.card_line_holes
#print axioms KHoles.line_average
#print axioms KHoles.hasAvg_G_odd
#print axioms KHoles.hasAvg_F_three
#print axioms KHoles.hasAvg_F_five
#print axioms KHoles.hasAvg_F_odd
#print axioms KHoles.hasAvg_G_even
#print axioms KHoles.hasAvg_F_even
#print axioms KHoles.hasAvg_F_six
#print axioms KHoles.hasAvg_pow
#print axioms KHoles.Epow_eq
#print axioms KHoles.no_large_line_holes
#print axioms KHoles.kappa_eq
#print axioms KHoles.line_sum
#print axioms KHoles.c3_eq
#print axioms KHoles.c6_eq
#print axioms KHoles.constants_lt

/-! The geometric part, the counts and Theorem 1. -/

#print axioms KHoles.exists_pert
#print axioms KHoles.Pert.generalPosition
#print axioms KHoles.classify
#print axioms KHoles.cover
#print axioms KHoles.y_count
#print axioms KHoles.y_count_one
#print axioms KHoles.mean_pr
#print axioms KHoles.lim_line
#print axioms KHoles.lim_three
#print axioms KHoles.lim_two
#print axioms KHoles.lim_phi
#print axioms KHoles.lim_codes
#print axioms KHoles.c4_eq
#print axioms KHoles.c5_eq
#print axioms KHoles.exists_sig
#print axioms KHoles.exists_grid
#print axioms Planar.exists_subset
#print axioms Planar.main_theorem
#print axioms Planar.theorem_1
#print axioms Planar.h_bounds
#print axioms KHoles.hex_count
#print axioms KHoles.crude
#print axioms Planar.dense_upper
