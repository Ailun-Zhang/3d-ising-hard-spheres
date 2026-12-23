import CriticalDroplets

/-! Axioms of the main theorems. Expected: `propext`, `Classical.choice`, `Quot.sound` only. -/

-- MetastableDecay.lean
#print axioms MetastableDecay.const_of_no_decay
#print axioms MetastableDecay.eq_add_const_of_same_decay
#print axioms MetastableDecay.amplitude_eq_zero
#print axioms MetastableDecay.angle_gt_pi_iff
#print axioms MetastableDecay.h1_needed
#print axioms MetastableDecay.h2_needed
#print axioms MetastableDecay.kappa_lt_one_needed

-- EquationOfState.lean
#print axioms EquationOfState.magnetization_eq_zero
#print axioms EquationOfState.same_decay_same_state
#print axioms EquationOfState.wide_sector_needed
#print axioms EquationOfState.sublinear_of_power

-- DecayExponents.lean
#print axioms EquationOfState.decay_determines_exponents

-- DecayEquationOfState.lean
#print axioms EquationOfState.decay_determines_equation_of_state
#print axioms EquationOfState.same_exponents_same_state
#print axioms EquationOfState.no_decay_no_magnetization
#print axioms EquationOfState.IsScalingEquationOfState.growth

-- Accumulation.lean
#print axioms Accumulation.idealGas_eq_sizeGas
#print axioms Accumulation.sizeGas_attains
#print axioms Accumulation.no_bounded_continuation_droplets
#print axioms Accumulation.no_bounded_continuation_right
#print axioms Accumulation.no_bounded_continuation
#print axioms Accumulation.singular_or_large
#print axioms Accumulation.singular_points_accumulate
#print axioms Accumulation.singular_points_in_field
#print axioms Accumulation.gap_exponent_le
#print axioms Accumulation.gap_exponent_optimal
#print axioms Accumulation.power_bound_needed
#print axioms Accumulation.assumptions_consistent

-- Alexandrov.lean
#print axioms Alexandrov.range_eq_circle
#print axioms Alexandrov.balls_of_umbilic
#print axioms Alexandrov.alexandrov_plane
#print axioms Alexandrov.umbilic_of_meanCurvature_eq
#print axioms Alexandrov.alexandrov_radius
#print axioms Alexandrov.alexandrov
#print axioms Alexandrov.alexandrov_iff
#print axioms Alexandrov.meanCurvature_eq_of_same_region
#print axioms Alexandrov.isStationary_iff_meanCurvature
#print axioms Alexandrov.IsC2Region.exists_defining
#print axioms Alexandrov.IsC2Region.alexandrov
#print axioms Alexandrov.stationary_regions
#print axioms Alexandrov.no_stationary_region
#print axioms Alexandrov.HS.isDroplets_iff
#print axioms Alexandrov.HS.positions_eq
#print axioms Alexandrov.HS.alexandrov_C2

-- HardSpheres.lean
#print axioms HardSpheres.hard_sphere_pressure
#print axioms HardSpheres.pringsheim
#print axioms HardSpheres.b_two_three
#print axioms HardSpheres.isDroplets_iff
#print axioms HardSpheres.positions_eq
#print axioms HardSpheres.TwoRoutes.ratio_eq
#print axioms HardSpheres.TwoRoutes.ratio_eq_of_real
#print axioms HardSpheres.free_energy_difference
#print axioms HardSpheres.edge_is_critical_point
#print axioms HardSpheres.critical_point_of_droplets
#print axioms HardSpheres.critical_point_contact
#print axioms HardSpheres.premises_consistent
#print axioms HardSpheres.edgePremises_hardSpheres
#print axioms HardSpheres.hard_rods
#print axioms HardSpheres.edgePremises_rods
#print axioms HardSpheres.transversal_needed
#print axioms HardSpheres.singularPoint_needed
#print axioms HardSpheres.regularBefore_needed
#print axioms HardSpheres.staysInDomain_needed
#print axioms HardSpheres.gasLaw_needed
#print axioms HardSpheres.singularAlong_needed
#print axioms HardSpheres.FinitePerimeter.volume_positions

-- ContactDistance.lean
#print axioms ContactDistance.cluster_near_contact
#print axioms ContactDistance.one_contact_distance
#print axioms ContactDistance.gas_law_near_contact
#print axioms ContactDistance.cluster_two
#print axioms ContactDistance.cluster_sharp
#print axioms ContactDistance.contactVolume_sharp
#print axioms ContactDistance.exists_two_shells
#print axioms ContactDistance.one_bond
#print axioms ContactDistance.coefficient_eq

-- SingularPointNearCritical.lean
#print axioms SingularPoint.semiaxes
#print axioms SingularPoint.exists_polynomial_approx
#print axioms SingularPoint.singular_point_near_first_solution
#print axioms SingularPoint.exists_best_polynomial
#print axioms SingularPoint.linear_program_bound
#print axioms SingularPoint.singular_point_in_disk
#print axioms SingularPoint.premises_satisfiable

-- DropletChain.lean
#print axioms DropletChain.char_eq_iff
#print axioms DropletChain.reduced_eq_iff
#print axioms DropletChain.droplet_gas_iff
#print axioms DropletChain.exists_roots
#print axioms DropletChain.roots_coincide_iff
#print axioms DropletChain.disc_imag_eq_zero_iff
#print axioms DropletChain.pressureSingular_iff
#print axioms DropletChain.pressureSingular_iff_yangLeeEdge
#print axioms DropletChain.pressureSingular_imag_iff
#print axioms DropletChain.renewal_iff
#print axioms DropletChain.critical_activity_iff
#print axioms DropletChain.edge_outside_convergence
#print axioms DropletChain.exists_edge_iff
#print axioms DropletChain.exists_analytic_pressure
#print axioms DropletChain.no_differentiable_pressure
#print axioms DropletChain.eigenvalue_iff_droplet_gas
#print axioms DropletChain.leading_root_in_range
#print axioms DropletChain.no_differentiable_in_field

-- LatticeTheorem.lean
#print axioms LatticeTheorem.boundary_ge
#print axioms LatticeTheorem.finite_gas
#print axioms LatticeTheorem.Particles.volume
#print axioms LatticeTheorem.Particles.critical_activity
#print axioms LatticeTheorem.Shapes.critical_activity
#print axioms LatticeTheorem.LatticeGas.neg_log_le
#print axioms LatticeTheorem.TransGas.sum_finite_le
#print axioms LatticeTheorem.load_lemma
#print axioms LatticeTheorem.gas_law_explicit
#print axioms LatticeTheorem.many_zeros_of_index
#print axioms LatticeTheorem.caratheodory
#print axioms LatticeTheorem.gas_law
#print axioms LatticeTheorem.gas_law_in_field
#print axioms LatticeTheorem.zeros_in_field
#print axioms LatticeTheorem.isolated_spins_in_field
#print axioms LatticeTheorem.fixedVolume_in_field
#print axioms LatticeTheorem.Rfixed_bounds
#print axioms LatticeTheorem.Rfixed_le_shapes
#print axioms LatticeTheorem.ising_eq_gas
#print axioms LatticeTheorem.isoperimetry
#print axioms LatticeTheorem.isGap_two
#print axioms LatticeTheorem.merge_pos
#print axioms LatticeTheorem.merge_ratio
#print axioms LatticeTheorem.restricted_gas_law
#print axioms LatticeTheorem.restricted_difference
#print axioms LatticeTheorem.restricted_free_energy
#print axioms LatticeTheorem.many_zeros
#print axioms LatticeTheorem.restricted_zeros
#print axioms LatticeTheorem.restricted_zeros_total
#print axioms LatticeTheorem.critical_field_iff
#print axioms LatticeTheorem.card_solutions
#print axioms LatticeTheorem.isolated_spins
#print axioms LatticeTheorem.isolated_spins_zeros
#print axioms LatticeTheorem.fixedVolume_eq_gas
#print axioms LatticeTheorem.fixedVolume_ne_zero
#print axioms LatticeTheorem.fixedVolume_pressure
#print axioms LatticeTheorem.fixedVolume_zeros
#print axioms LatticeTheorem.Rvolume_mul_sum_le
#print axioms LatticeTheorem.tendsto_Rvolume
#print axioms LatticeTheorem.hard_cubes
#print axioms LatticeTheorem.le_Rcube
#print axioms LatticeTheorem.Rcube_le
#print axioms LatticeTheorem.LatticeGas.pressure_series
#print axioms LatticeTheorem.LatticeGas.singular
#print axioms LatticeTheorem.LatticeGas.zeros
#print axioms LatticeTheorem.pringsheim
#print axioms LatticeTheorem.Rcube_one_dim
#print axioms LatticeTheorem.restricted_from_spins
#print axioms LatticeTheorem.isingRestricted_true

-- FluctuatingBodies.lean
#print axioms Droplets.cluster_series
#print axioms Droplets.refZ_hard_le
#print axioms Droplets.insert_le
#print axioms Droplets.ZZ_upper
#print axioms Droplets.linear_inequalities
#print axioms Droplets.size_C3
#print axioms Droplets.bnd_all
#print axioms Droplets.gas_law_log
#print axioms Droplets.zeros_in_activity
#print axioms Droplets.zeros_of_family
#print axioms Droplets.size_hyp
#print axioms Droplets.logXi_uniform
#print axioms Droplets.le_yc
#print axioms Droplets.yc_le
#print axioms Droplets.pE_singular
#print axioms Droplets.boxes_vanHove
#print axioms Droplets.vanHove_iff_large
#print axioms Droplets.balls_pressure

-- DropletTheorem.lean
#print axioms Droplets.sizes_near_saddle
#print axioms Droplets.vdc_bv
#print axioms Droplets.exists_coord
#print axioms Droplets.droplets_gas_law
#print axioms Droplets.droplets_zeros
#print axioms Droplets.droplets_zeros_boxes
#print axioms Droplets.all_sizes_gas_law
#print axioms Droplets.all_sizes_zeros
#print axioms Droplets.weight_at_real_field
#print axioms Droplets.droplet_saddle
#print axioms Droplets.saddle_density
#print axioms Droplets.saddle_value
#print axioms Droplets.sheet_eq
#print axioms Droplets.droplet_solutions

-- PressureContinuation.lean
#print axioms Droplets.pressure_continuation
#print axioms Droplets.path_ends
#print axioms Droplets.exists_all_sizes_solution
#print axioms Droplets.small_pressure
#print axioms Droplets.boundary_decay
#print axioms Droplets.pressure_family
#print axioms Droplets.HasPressure.unique
#print axioms Droplets.HasPressure.dilate
#print axioms Droplets.tau_const

-- FluctuatingShape.lean
#print axioms Droplets.overlap_iff_supp
#print axioms Droplets.ell_apart
#print axioms Droplets.ell_C3
#print axioms Droplets.general_upper
#print axioms Droplets.boxes_gas_law
#print axioms Droplets.boxes_zeros
#print axioms Droplets.ellipsoids_gas_law
#print axioms Droplets.ellipsoids_zeros
#print axioms Droplets.shape_gas_law
#print axioms Droplets.shape_zeros_sequence
#print axioms Droplets.Shape.weights
#print axioms Droplets.box_hyp
#print axioms Droplets.ell_hyp
#print axioms Droplets.ell_overlap
#print axioms Droplets.Ysh_box
#print axioms Droplets.Ysh_ell
#print axioms Droplets.finrank_symV
#print axioms Droplets.perimeter_ellipK
#print axioms Droplets.eEll_eq_perimeter
#print axioms Droplets.general_gas_law
#print axioms Droplets.general_zeros
#print axioms Droplets.GeneralLaw.hyp
#print axioms Droplets.generalLaw_equal
#print axioms Droplets.refBody_ball
#print axioms Droplets.refBody_cube
#print axioms Droplets.box_product
#print axioms Droplets.eD_expand
#print axioms Droplets.several_parameters

-- LeeYangCubic.lean
#print axioms LeeYangCubic.lee_yang_cubic
#print axioms LeeYangCubic.zeros_real
#print axioms LeeYangCubic.Z_indep
#print axioms LeeYangCubic.Z_conj
#print axioms LeeYangCubic.Zc_ne_zero
#print axioms LeeYangCubic.re_Zc₁_div_nonneg
#print axioms LeeYangCubic.Zc_indep
#print axioms LeeYangCubic.hasDerivAt_Zc
#print axioms LeeYangCubic.moment_ne_zero_and_pos
#print axioms LeeYangCubic.inv_eq_integral_expM
#print axioms LeeYangCubic.inv_nonneg_of_offDiag_nonpos

-- LeeYangWeights.lean
#print axioms LeeYangCubic.facMom_ne_zero_and_pos
#print axioms LeeYangCubic.srcZ_ne_zero
#print axioms LeeYangCubic.lee_yang_weights
#print axioms LeeYangCubic.LimitWeight.mul
#print axioms LeeYangCubic.limitWeight_gaussian
#print axioms LeeYangCubic.limitWeight_cubic
#print axioms LeeYangCubic.limitWeight_quartic
#print axioms LeeYangCubic.lee_yang_quartic_cubic
#print axioms LeeYangCubic.lee_yang_quartic
#print axioms LeeYangCubic.Z_eq_Zq
#print axioms LeeYangCubic.theorem_one
#print axioms LeeYangCubic.theorem_one_zeros
#print axioms LeeYangCubic.Ze_conj
#print axioms LeeYangCubic.magnet
#print axioms LeeYangCubic.Zq_indep
#print axioms LeeYangCubic.Ze_indep
#print axioms LeeYangCubic.tendsto_Ze

-- SpectralDeterminant.lean
#print axioms SpectralDet.differentiable_det
#print axioms SpectralDet.det_eq_zero_iff
#print axioms SpectralDet.norm_det_le
#print axioms SpectralDet.logDeriv_det
#print axioms SpectralDet.gen_eq
#print axioms SpectralDet.norm_le_of_powerSum_le
#print axioms SpectralDet.frequently_lt_powerSum
#print axioms SpectralDet.iteratedDeriv_det_succ
#print axioms SpectralDet.differentiableOn_det_param
#print axioms SpectralDet.contDiffAt_two
#print axioms SpectralDet.exists_implicit
#print axioms SpectralDet.deriv_det_ne_zero
#print axioms SpectralDet.level_continues
#print axioms SpectralDet.Levels.closed
#print axioms SpectralDet.Levels.bound
#print axioms SpectralDet.Levels.tendsto_largest
#print axioms SpectralDet.Levels.lowest_at_end

-- FreeEnergyLimit.lean
#print axioms FreeEnergy.vitali
#print axioms FreeEnergy.limit_exists
#print axioms FreeEnergy.limit_of_leeYang
#print axioms FreeEnergy.LeeYang.iff_zeros
#print axioms FreeEnergy.LeeYang.of_tendsto
#print axioms FreeEnergy.exp_eq_max_norm
#print axioms FreeEnergy.unique_of_powerSum_tendsto_one
#print axioms FreeEnergy.energy_two_dim
#print axioms FreeEnergy.sign_needed
#print axioms FreeEnergy.consistent_two_dim

-- FalseVacuumDirection.lean
#print axioms FalseVacuum.im_lam
#print axioms FalseVacuum.im_lam_pos
#print axioms FalseVacuum.im_lam_neg_pi
#print axioms FalseVacuum.lam_neg_pi
#print axioms FalseVacuum.ell_max
#print axioms FalseVacuum.ell_lt_max
#print axioms FalseVacuum.ell_two_solutions
#print axioms FalseVacuum.im_lam_eq_zero_iff
#print axioms FalseVacuum.cut_exists
#print axioms FalseVacuum.cut_angle
#print axioms FalseVacuum.cut_iff
#print axioms FalseVacuum.one_dim_direction
#print axioms FalseVacuum.shift_one_dim
#print axioms FalseVacuum.direction_iff

-- FalseVacuum.lean
#print axioms FalseVacuum.leeYang_Zc
#print axioms FalseVacuum.leeYang_ringZ
#print axioms FalseVacuum.leeYang_latticeZ
#print axioms FalseVacuum.norm_latticeZ_le
#print axioms FalseVacuum.lattice_shift
#print axioms FalseVacuum.continuum_properties
#print axioms FalseVacuum.change_of_units
#print axioms FalseVacuum.affine_of_im_nonneg
#print axioms FalseVacuum.exists_edge
#print axioms FalseVacuum.false_vacuum_two_dim
#print axioms FalseVacuum.free_energy_asymptotics

-- FalseVacuumCorrelations.lean
#print axioms FalseVacuum.harnack
#print axioms FalseVacuum.norm_mixed_le_of_sign
#print axioms FalseVacuum.three_circles
#print axioms FalseVacuum.two_constants
#print axioms FalseVacuum.decay_extends
#print axioms FalseVacuum.vitali_domain
#print axioms FalseVacuum.correlations_decay

-- FalseVacuumRate.lean
#print axioms FalseVacuum.singular_comp
#print axioms FalseVacuum.one_dim_in_b
#print axioms FalseVacuum.exists_lamR_eq
#print axioms FalseVacuum.critical_coupling
#print axioms FalseVacuum.im_energyW_false
#print axioms FalseVacuum.dual
#print axioms FalseVacuum.exists_weak_description
#print axioms FalseVacuum.hasDerivAt_rate
#print axioms FalseVacuum.rate_stationary

-- ZeroDensity.lean
#print axioms FreeEnergy.circleIntegral_logDeriv
#print axioms FreeEnergy.exists_family
#print axioms FreeEnergy.weighted_limit
#print axioms FreeEnergy.continuation_of_density_zero

-- DensityOfZeros.lean
#print axioms FreeEnergy.Good.count_le
#print axioms FreeEnergy.Good.hadamard_sum
#print axioms FreeEnergy.Good.hadamard
#print axioms FreeEnergy.helly
#print axioms FreeEnergy.Family.counting
#print axioms FreeEnergy.Family.limit_point
#print axioms FreeEnergy.exists_affine
#print axioms FreeEnergy.Counting.boundary
#print axioms FreeEnergy.Family.exists_dens
#print axioms FreeEnergy.Family.no_atoms
#print axioms FreeEnergy.integral_dN
#print axioms FreeEnergy.energy_formulas
#print axioms FreeEnergy.Family.cut
#print axioms FreeEnergy.Family.edge

-- TraceSequences.lean
#print axioms TraceSeq.trace_pow_eq
#print axioms TraceSeq.fro_pow_le
#print axioms TraceSeq.tendsto_riemann

-- CompactSpectrum.lean
#print axioms CompactSpec.exists_front
#print axioms CompactSpec.MatApprox.compact
#print axioms CompactSpec.MatApprox.exists_index
#print axioms CompactSpec.MatApprox.deflate
#print axioms CompactSpec.MatApprox.finrank_gen

-- YangLeeEdge.lean
#print axioms YangLeeEdge.exists_larger_disc
#print axioms YangLeeEdge.one_le_Delta
#print axioms YangLeeEdge.position

-- YangLeeEdgeExample.lean
#print axioms YangLeeEdge.injOn_zmap
#print axioms YangLeeEdge.image_zmap
#print axioms YangLeeEdge.exists_eta
#print axioms YangLeeEdge.edge_singular
#print axioms YangLeeEdge.example_facts
#print axioms YangLeeEdge.counter

-- TorusFieldVariance.lean
#print axioms TorusField.StdNormal.integral_herm_mul_herm
#print axioms TorusField.young
#print axioms TorusField.triple_sub_cut_le
#print axioms TorusField.quad_pcubic
#print axioms TorusField.cubicT_spec
#print axioms TorusField.isGaussianCov_lfieldC
#print axioms TorusField.integral_lfieldC_mul_field
#print axioms TorusField.sum_covAA_cube
#print axioms TorusField.variance_identity
#print axioms TorusField.variance_identity_limit
#print axioms TorusField.integral_covw_cube
#print axioms TorusField.tendsto_variance
#print axioms TorusField.umklapp_cases
#print axioms TorusField.triple_eq_add
#print axioms TorusField.umklapp_le
#print axioms TorusField.integral_lcubic_sub_sq

-- TorusFieldLimit.lean
#print axioms TorusField.smeared_spec
#print axioms TorusField.tendsto_linear
#print axioms TorusField.norm_latZ_sub_ZT_le
#print axioms TorusField.tendsto_coupled
#print axioms TorusField.IsGaussianCov.unique
#print axioms TorusField.isGaussianCov_lfield
#print axioms TorusField.latZ_scale
#print axioms TorusField.tendsto_latZ_same
#print axioms TorusField.tendsto_latZ
#print axioms TorusField.tendsto_latZ_lap
#print axioms TorusField.tendstoLocallyUniformly_latZ_lap
#print axioms TorusField.continuousOn_side
#print axioms TorusField.isGaussianCov_lapLaw
#print axioms TorusField.log_lapN

-- OscillatorRing.lean
#print axioms RingLaw.gauss_transfer
#print axioms RingLaw.inverse_osc
#print axioms RingLaw.norm0_osc
#print axioms RingLaw.ringZ_expect
#print axioms RingLaw.act_sq
#print axioms RingLaw.ring_lower
#print axioms RingLaw.msq_zero

-- HeatOperator.lean
#print axioms KernelOp.norm_Op_le
#print axioms KernelOp.adjoint_Op
#print axioms KernelOp.enorm_B_pow_le
#print axioms KernelOp.two_steps
#print axioms KernelOp.many_steps
#print axioms KernelOp.pow_decay
#print axioms KernelOp.refine_unif
#print axioms KernelOp.heatOp_div_pow
#print axioms KernelOp.heatOp_half
#print axioms KernelOp.steps_unif
#print axioms KernelOp.continuousOn_heatOp
#print axioms KernelOp.tendsto_steps
#print axioms KernelOp.tendsto_dya
#print axioms KernelOp.dya_unif

-- HilbertSchmidt.lean
#print axioms KernelOp.trace_mul
#print axioms KernelOp.hs_le_of_pointwise
#print axioms KernelOp.schur_operator
#print axioms KernelOp.schur_levels
#print axioms KernelOp.heatOp_pointwise
#print axioms KernelOp.hs_heatOp_le
#print axioms KernelOp.levels_le
#print axioms KernelOp.heatOp_majorant

-- HeatTrace.lean
#print axioms KernelOp.Op_sk_Jg
#print axioms KernelOp.tendsto_trace_gridB
#print axioms KernelOp.hs_matrix
#print axioms KernelOp.trace_matrix
#print axioms KernelOp.tendsto_trace_four
#print axioms KernelOp.trace_limit
#print axioms KernelOp.pot_Vk
#print axioms KernelOp.ringI_eq
#print axioms KernelOp.norm_ringZ_le
#print axioms KernelOp.exists_Z
#print axioms KernelOp.trace_basis
#print axioms KernelOp.exists_levels
#print axioms KernelOp.exists_matApprox

-- OscillatorOperator.lean
#print axioms KernelOp.sol_exp
#print axioms KernelOp.Solves.nice
#print axioms KernelOp.one_step
#print axioms KernelOp.heatOp_chain
#print axioms KernelOp.heatOp_generator
#print axioms KernelOp.weak_classical
#print axioms KernelOp.classical_of_weak
#print axioms KernelOp.heatOp_eigen

-- OscillatorTrace.lean
#print axioms KernelOp.heatOp_root
#print axioms KernelOp.RootFn.mem_gen
#print axioms KernelOp.exists_generator
#print axioms KernelOp.exists_root_version
#print axioms KernelOp.finrank_root
#print axioms KernelOp.exists_levels_equiv
#print axioms KernelOp.algMult_pos
#print axioms KernelOp.algMult_one
#print axioms KernelOp.multiplicities
#print axioms KernelOp.trace_bound_line
#print axioms KernelOp.trace_formula

-- OscillatorTheorem.lean
#print axioms FalseVacuum.leeYang_partZ
#print axioms RingLaw.exists_length_pos
#print axioms RingLaw.dominant_energy
#print axioms KernelOp.levelOf_conj
#print axioms KernelOp.criterion
#print axioms KernelOp.lowest_real_nonneg
#print axioms KernelOp.lowest_real
#print axioms FalseVacuum.partZ_ne_zero
#print axioms FalseVacuum.partZ_zeros
#print axioms FalseVacuum.partZ_not_small
#print axioms FalseVacuum.false_vacuum_one_dim
#print axioms KernelOp.energy_le_level
#print axioms KernelOp.ratio_tendsto_one
#print axioms KernelOp.lowest_level_operator
#print axioms KernelOp.levels_oscillator
#print axioms KernelOp.end_point
#print axioms KernelOp.theorem_two_trace

-- OscillatorCorrelations.lean
#print axioms KernelOp.hs_mulHeat
#print axioms KernelOp.heatU_apply
#print axioms KernelOp.pairing_ne_zero
#print axioms KernelOp.exists_gap
#print axioms KernelOp.lowest_pairing
#print axioms KernelOp.decay_to_proj
#print axioms KernelOp.tendsto_partZ_lowest
#print axioms KernelOp.one_point_limit
#print axioms KernelOp.correlation_limit
#print axioms KernelOp.truncated_decay
#print axioms KernelOp.long_system

-- TorusFieldConstants.lean
#print axioms TorusField.tendsto_var_sub
#print axioms TorusField.tendsto_lapVar_sub
#print axioms TorusField.cubic_ae_eq
#print axioms TorusField.Z_eq_ZT
#print axioms TorusField.abs_shift_le
#print axioms TorusField.tendsto_shift
#print axioms TorusField.sum_log_sn
#print axioms TorusField.integral_log_sin
#print axioms TorusField.integral_inv_sin
#print axioms TorusField.tendsto_planeVarLat_log
#print axioms TorusField.tendsto_lapVar_log
#print axioms TorusField.tendsto_plane_energy
#print axioms TorusField.sum_log_eig
#print axioms TorusField.free_energy_limit

-- FalseVacuumTorus.lean
#print axioms TorusField.latticeZ_div
#print axioms TorusField.tendsto_latticeZ
#print axioms TorusField.false_vacuum
#print axioms TorusField.WeakCoupling.pointwise

-- TorusSources.lean
#print axioms TorusField.tendsto_mixed
#print axioms TorusField.mixed_congr

-- TorusHalfPlane.lean
#print axioms TorusField.hasFPowerSeriesOnBall_expMoment
#print axioms TorusField.smeared_lincomb
#print axioms TorusField.analyticOnNhd_Z_srcFun
#print axioms TorusField.latZ_translate
#print axioms TorusField.integral_mode_mul_mode
#print axioms TorusField.Z_mode_even
#print axioms TorusField.DZ_eq
#print axioms TorusField.latZ_mono
#print axioms TorusField.Z_mono
#print axioms TorusField.Z_eq_zero_of_zero
#print axioms TorusField.exists_real_ne_zero
#print axioms TorusField.Z_ne_zero
#print axioms TorusField.im_deriv_nonpos
#print axioms TorusField.exists_analytic_log
#print axioms TorusField.gam_spec
#print axioms TorusField.im_pd_gam_nonpos
#print axioms TorusField.pd_gam_zero

-- TorusCorrelations.lean
#print axioms TorusField.norm_le_of_im_nonpos
#print axioms TorusField.norm_wL_I_le
#print axioms TorusField.analyticAt_mixed_logZ
#print axioms TorusField.trunc_pos
#print axioms TorusField.mixed_logZ_eq_trunc
#print axioms TorusField.good_mixed_test
#print axioms TorusField.good_mixed_exp
#print axioms TorusField.mixed_Z_eq_corr
#print axioms TorusField.trunc_decay
#print axioms TorusField.correlation_functions
#print axioms TorusField.truncCorr_one
#print axioms TorusField.truncCorr_two

-- TorusChi.lean
#print axioms TorusField.leeYang_Z
#print axioms TorusField.Z_zeros_real
#print axioms TorusField.trunc_eq_zero
#print axioms TorusField.trunc_decay_side
#print axioms TorusField.chiMean_exp
#print axioms TorusField.mixed_log_chiMean
#print axioms TorusField.corrChi_eq
#print axioms TorusField.theorem_three_d

-- TorusUnits.lean
#print axioms TorusField.Zc_shift
#print axioms TorusField.latZ_massless
#print axioms TorusField.tendsto_latZ_units
#print axioms TorusField.Z_units
#print axioms TorusField.mixed_expMoment
#print axioms TorusField.corrChi_eq_mixed
#print axioms TorusField.chiMean_exp_units
#print axioms TorusField.truncChi_units
#print axioms TorusField.corrChi_units
#print axioms TorusField.theorem_three_d_units

-- ClusterInduction.lean
#print axioms ClusterExpansion.cluster_bound
#print axioms ClusterExpansion.ratio_step
#print axioms ClusterExpansion.ratio_of_step
#print axioms ClusterExpansion.ratio_of_small
#print axioms ClusterExpansion.cluster_bound_of_small

-- FiniteRange.lean
#print axioms ClusterExpansion.tsum_Psi
#print axioms ClusterExpansion.tl_le
#print axioms ClusterExpansion.exists_q
#print axioms ClusterExpansion.sum_lev

-- WickMoments.lean
#print axioms ClusterExpansion.N2_tri
#print axioms ClusterExpansion.mom_le
#print axioms ClusterExpansion.N2_Q2
#print axioms ClusterExpansion.N2_Q3

-- ClusterField.lean
#print axioms ClusterExpansion.Zf_rec
#print axioms ClusterExpansion.Zf_factor
#print axioms ClusterExpansion.norm_prod_diff_le
#print axioms ClusterExpansion.norm_Fc_sub_le
#print axioms ClusterExpansion.holder_classes
#print axioms ClusterExpansion.exists_geometry
#print axioms ClusterExpansion.ratio_bounds
#print axioms ClusterExpansion.partition_bounds
#print axioms ClusterExpansion.separated_Fld
#print axioms ClusterExpansion.gauss_partition_bounds

-- ClusterLattice.lean
#print axioms ClusterExpansion.Ker_Psi
#print axioms ClusterExpansion.dist1_of_dsq
#print axioms ClusterExpansion.sum_rk_le
#print axioms ClusterExpansion.cubic_form_le
#print axioms ClusterExpansion.quadratic_form_le
#print axioms ClusterExpansion.amp_range
#print axioms ClusterExpansion.lattice_levelBound
#print axioms ClusterExpansion.lattice_partition_bounds

-- ClusterLimit.lean
#print axioms ClusterExpansion.latZ_translate
#print axioms ClusterExpansion.LP_bounds
#print axioms ClusterExpansion.ZT_bounds
#print axioms ClusterExpansion.weak_coupling_a
#print axioms ClusterExpansion.cut_cov
#print axioms ClusterExpansion.map_lin_eq
#print axioms ClusterExpansion.integral_prod_classes
#print axioms ClusterExpansion.lbl_sep
#print axioms ClusterExpansion.cost_lbl_le
#print axioms ClusterExpansion.partition_blocks
#print axioms ClusterExpansion.BE_indep
#print axioms ClusterExpansion.free_energy_block
#print axioms ClusterExpansion.ZT_cauchy
#print axioms ClusterExpansion.continuousOn_ZT_const
#print axioms ClusterExpansion.weak_coupling_b

-- ClusterCopies.lean
#print axioms ClusterExpansion.Separated.double
#print axioms ClusterExpansion.odd_bound
#print axioms ClusterExpansion.System.step_bound
#print axioms ClusterExpansion.System.total_bound
#print axioms ClusterExpansion.System.norm_RR_sub_one_le
#print axioms ClusterExpansion.system_sources
#print axioms ClusterExpansion.lattice_sources
#print axioms ClusterExpansion.PP_window_eq
#print axioms ClusterExpansion.window_label

-- WeakCouplingTheorem.lean
#print axioms ClusterExpansion.weak_coupling
#print axioms ClusterExpansion.theorem_three_abc

-- TorusZeros.lean
#print axioms FreeEnergy.exists_density_ae
#print axioms FreeEnergy.boundary_value_ae
#print axioms TorusField.zeros_on_torus

-- ClusterSources.lean
#print axioms ClusterExpansion.mixed_log_congr
#print axioms ClusterExpansion.RatioBound.mixed_log_decay
#print axioms ClusterExpansion.RatioBound.mixed_log_sub_le
#print axioms ClusterExpansion.tendsto_mixed_log
#print axioms ClusterExpansion.mixed_log_exp_eq
#print axioms ClusterExpansion.mixed_log_linear
#print axioms ClusterExpansion.mixed_log_repr
#print axioms ClusterExpansion.latZ_src
#print axioms ClusterExpansion.mixed_ZL
#print axioms ClusterExpansion.TL_bounds
#print axioms ClusterExpansion.latSrc_Fs
#print axioms ClusterExpansion.dist_le_dsq
#print axioms ClusterExpansion.Fs_window
#print axioms ClusterExpansion.tendsto_TL
#print axioms ClusterExpansion.tendsto_TT
#print axioms ClusterExpansion.sources_decay
#print axioms ClusterExpansion.sources_conv
#print axioms ClusterExpansion.weak_coupling_c
#print axioms ClusterExpansion.weak_coupling_abc

-- FalseVacuumDecay.lean
#print axioms ClusterExpansion.theorem_three_d_phi
#print axioms ClusterExpansion.theorem_three_d
#print axioms ClusterExpansion.theorem_three

-- FalseVacuumFinal.lean
#print axioms FalseVacuum.one_dim_metastable
#print axioms FalseVacuum.two_dim_critical_coupling
#print axioms FalseVacuum.two_dim_correlations

-- BetheLattice.lean
#print axioms Bethe.positive_representation
#print axioms Bethe.L_pos
#print axioms Bethe.increase
#print axioms Bethe.pringsheim
#print axioms Bethe.hasSum_of_nonneg
#print axioms Bethe.theorem_1
#print axioms Bethe.main_i_strict
#print axioms Bethe.all_pos_iff
#print axioms Bethe.density_series_recursion
#print axioms Bethe.exists_recursion_solution
#print axioms Bethe.L_one
#print axioms Bethe.L_two
#print axioms Bethe.lemma_2
#print axioms Bethe.integral_representation
#print axioms Bethe.lemma_4
#print axioms Bethe.logderiv_tau

-- BetheLattice2.lean
#print axioms Bethe.first_coefficients
#print axioms Bethe.hankel_two
#print axioms Bethe.hankel_two_neg
#print axioms Bethe.hankel_q3
#print axioms Bethe.hankel_q4
#print axioms Bethe.exists_hankel_form_neg
#print axioms Bethe.not_moment_sequence
#print axioms Bethe.exists_isCavity
#print axioms Bethe.IsCavity.unique
#print axioms Bethe.density_not_isStieltjes
#print axioms Bethe.isStieltjes_iff_moments
#print axioms Bethe.isStieltjes_iff_integral
#print axioms Bethe.density_no_integral_formula
#print axioms Bethe.half_residue
#print axioms Bethe.arc_integral
#print axioms Bethe.lemma_3
#print axioms Bethe.closure_Dom
#print axioms Bethe.no_poles_in_closure
#print axioms Bethe.stieltjes_of_im_pos
#print axioms Bethe.cavity_isStieltjes
#print axioms Bethe.phi_isStieltjes
#print axioms Bethe.proposition_6
#print axioms Bethe.one_le_tsp
#print axioms Bethe.density_hasSum
#print axioms Bethe.derivatives_series
#print axioms Bethe.reversal
#print axioms Bethe.third_derivative_neg_somewhere
#print axioms Bethe.exists_isBranch
#print axioms Bethe.IsBranch.unique
#print axioms Bethe.isBranch_of_recursion
#print axioms Bethe.corollary_7
#print axioms Bethe.un_isGreatest
#print axioms Bethe.un_eq_zero_of_S
#print axioms Bethe.corollary_8
