import KTMaster
import KTBoundary
import KTExample
import KTConstant
import KTCritical
import KTVector
import KTTensor
import KTDisc
import KTDipole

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

/-! The modes that are constant on the horizon, of vector type, and of tensor type. -/

#check @sturm
#check @no_constant_mode
#check @no_constant_mode_torus
#check @no_constant_mode_circle
#check @critical_unique
#check @no_vector_mode
#check @no_tensor_mode

#print axioms sturm_real
#print axioms sturm
#print axioms Hole.fd_pos
#print axioms ConstantMode.ode
#print axioms ConstantMode.zero_of_frequency
#print axioms ConstantMode.static_solution
#print axioms ConstantMode.static_bolt
#print axioms ConstantMode.zero_of_static
#print axioms no_constant_mode
#print axioms no_constant_mode_torus
#print axioms no_constant_mode_circle
#print axioms static_mode
#print axioms static_mode_bolt
#print axioms static_mode_decay
#print axioms critical_unique
#print axioms critical_hole
#print axioms VectorMode.zero_of_pos
#print axioms VectorMode.zero_of_killing
#print axioms no_vector_mode
#print axioms rotation_mode
#print axioms TensorMode.zero_of_hardy
#print axioms no_tensor_mode
#print axioms disc_limit

#check @no_dipole_mode
#print axioms subharmonic_zero
#print axioms dip_energy
#print axioms DipoleReal.hasDerivAt_E
#print axioms DipoleReal.zero
#print axioms no_dipole_mode
