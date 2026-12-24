import KTMaster
import KTBoundary
import KTExample

/-! Prints the main statements and the axioms they use. Not a build target. -/

open Kottler

#check @no_mode
#check @no_mode_circle
#check @no_master_mode
#check @no_mode_b
#check @hole_iff

#print axioms Hole.f_pos
#print axioms Hole.H_pos
#print axioms D_pos
#print axioms exists_deformation
#print axioms hasDerivAt_Wd
#print axioms hasDerivAt_En
#print axioms bootstrap
#print axioms bounded_at_infinity
#print axioms log_blowup
#print axioms no_mode_real
#print axioms no_mode
#print axioms no_mode_circle
#print axioms hasDerivAt_fsg
#print axioms MasterSolution.radial
#print axioms no_master_mode
#print axioms planar_hole
#print axioms negative_mass_hole
#print axioms pu_tendsto
#print axioms no_mode_b
#print axioms hole_iff
#print axioms sphere_hole
#print axioms zero_radial
#print axioms sphere_zero_mode
#print axioms VS_value
