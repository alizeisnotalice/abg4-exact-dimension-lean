module

import ABG4

open ABG4 Harmonic MeasureTheory Filter
open scoped Topology

set_option autoImplicit false

-- Audit the conclusion's quantifiers on the actual three-dimensional law.
example (D : Set (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3))
    (hD : IsOpen D) (bD : Bornology.IsBounded D) (hx : x ∈ D)
    (u v h : ℝ) (hu : 0 < u) (hv : 0 < v) (surplus : endpoint*v < h)
    (trace : ∀ᵐ z ∂harmonicMeasure D x, CylinderEstimates (harmonicMeasure D x) z
      (density endpoint (2*u) u h v) (2*u) h u v) :
    harmonicMeasure D x (frontier D)ᶜ = 0 ∧
    (∀ᵐ z ∂harmonicMeasure D x,
      Tendsto (localDimensionQuotient (harmonicMeasure D x) z) (𝓝[>] 0) (𝓝 endpoint)) ∧
    upperHausdorffDimension (harmonicMeasure D x) = ENNReal.ofReal endpoint :=
  brownian_endpoint_of_cylinder_estimates D x hD bD hx hu hv surplus trace

-- Check the literal R42 value and the domain, pole, and measure in the assembled statement.
example (G : Set (Ambient 3)) (hG : G ⊆ SixFaces.horizontalPyramid)
    (hU : IsOpen (SixFaces.horizontalRoot G)) (hconn : IsPreconnected (SixFaces.horizontalRoot G))
    (trace : ∀ᵐ z ∂SixFaces.horizontalRootMeasure G,
      Tendsto (localDimensionQuotient (SixFaces.horizontalRootMeasure G) z) (𝓝[>] 0)
        (𝓝 ((2 : ℝ) + 21667200125/953884995657993))) :
    let D := SixFaces.cube ∪ (⋃ f, SixFaces.faceChart f ⁻¹' G)
    let μ := harmonicMeasure D 0
    IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ (0 : Ambient 3) ∈ D ∧
    μ (frontier D)ᶜ = 0 ∧
    (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) + 21667200125/953884995657993))) ∧
    upperHausdorffDimension μ = ENNReal.ofReal ((2 : ℝ) + 21667200125/953884995657993) := by
  have he : endpoint = (2 : ℝ) + 21667200125/953884995657993 := by
    norm_num [endpoint, Certificate.gain]
  exact he ▸ SixFaces.center_box_endpoint_of_horizontal_root G hG hU hconn (he.symm ▸ trace)

#print axioms ABG4.Certificate.mixed_geometry
#print axioms ABG4.Certificate.midpoint_with_remainder
#print axioms ABG4.Certificate.positive_root_majorants
#print axioms ABG4.Certificate.entropy_cost_bound
#print axioms ABG4.Certificate.age_and_loss_bounds
#print axioms ABG4.Certificate.calibrated_gain
#print axioms ABG4.midpoint_upper
#print axioms ABG4.square_midpoint_upper
#print axioms ABG4.entropy_of_grid
#print axioms ABG4.age_transfer
#print axioms ABG4.homogeneous_surplus
#print axioms ABG4.log_eight_upper
#print axioms ABG4.two_lt_endpoint
#print axioms ABG4.calibration
#print axioms ABG4.calibrated_rate
#print axioms ABG4.quota_steps
#print axioms ABG4.epoch_join
#print axioms ABG4.epoch_bit
#print axioms ABG4.prefix_frequency
#print axioms ABG4.transition_card
#print axioms ABG4.no_switch_in_window
#print axioms ABG4.transition_density
#print axioms ABG4.conditional_information_sum
#print axioms ABG4.conditionalWeight_le_one
#print axioms ABG4.conditionalWeight_sum
#print axioms ABG4.weighted_centering
#print axioms ABG4.summation_by_parts
#print axioms ABG4.kronecker
#print axioms ABG4.centered_strong_law
#print axioms ABG4.weighted_martingale_of_condExp_zero
#print axioms ABG4.strong_law_of_centered_blocks
#print axioms ABG4.block_martingale_strong_law
#print axioms ABG4.conditional_block_strong_law
#print axioms ABG4.measure_le_of_prefix_tail
#print axioms ABG4.second_moment_of_exponential_tail
#print axioms ABG4.marked_log_width_second_moment
#print axioms ABG4.information_second_moment
#print axioms ABG4.block_second_moment
#print axioms ABG4.Cone.angular_range
#print axioms ABG4.Cone.angular_supersolution
#print axioms ABG4.Cone.translated_epigraph
#print axioms ABG4.Cone.angle_from_slope
#print axioms ABG4.Cone.translated_apex_budget
#print axioms ABG4.Cone.shifted_radii
#print axioms ABG4.Cone.stopped_envelope_constant
#print axioms ABG4.Cone.cartesian_laplacian_eq
#print axioms ABG4.Cone.cartesian_superharmonic
#print axioms ABG4.Cone.exit_charge_of_supermean
#print axioms ABG4.eligible_continuation_bound_of_ae_finite
#print axioms ABG4.eligible_continuation_bound_above_plane
#print axioms ABG4.Cone.physicalBarrier_eq_cartesian
#print axioms ABG4.Cone.exit_charge_in_cone
#print axioms ABG4.root_entrance_localization
#print axioms ABG4.volume_rootFootprint
#print axioms ABG4.rootObservation_marginal
#print axioms ABG4.rootExperiment_null_iff
#print axioms ABG4.rootExperiment_stage_convergence
#print axioms ABG4.root_stage_grid_transport
#print axioms ABG4.cell_surface_entropy
#print axioms ABG4.grid_entropy_of_surface_caps
#print axioms ABG4.SixFaces.boxed_endpoint_of_isolated_roots
#print axioms ABG4.SixFaces.pyramid_subset_other_inward
#print axioms ABG4.SixFaces.box_subset_isolated
#print axioms ABG4.SixFaces.face_restriction_domination
#print axioms ABG4.SixFaces.center_avoids_edges
#print axioms ABG4.SixFaces.harmonicMeasure_edges_zero
#print axioms ABG4.SixFaces.face_isolated_ae_finite
#print axioms ABG4.SixFaces.isOpen_box
#print axioms ABG4.SixFaces.isBounded_box
#print axioms ABG4.SixFaces.isPreconnected_singleFace
#print axioms ABG4.SixFaces.frontier_box_subset_edges_union_patches
#print axioms ABG4.SixFaces.faceChart_isometry
#print axioms ABG4.SixFaces.faceChart_preimage_horizontalPyramid
#print axioms ABG4.SixFaces.measurePreserving_faceChart_restrict
#print axioms ABG4.SixFaces.ae_localDimension_faceChart_preimage
#print axioms ABG4.SixFaces.horizontalRoot_restriction_null_iff
#print axioms ABG4.SixFaces.center_box_endpoint_of_isolated_roots
#print axioms ABG4.SixFaces.center_box_endpoint_of_horizontal_root
#print axioms ABG4.SixFaces.center_box_endpoint_of_root_cylinders
#print axioms ABG4.grid_coupling_cross_entropy
#print axioms ABG4.grid_transport_bound
#print axioms ABG4.observed_grid_transport
#print axioms ABG4.summable_edge_profile
#print axioms ABG4.ae_trap_of_edge_profile
#print axioms ABG4.sqrt_clock_loss
#print axioms ABG4.selected_prod_bound
#print axioms ABG4.eligible_continuation_bound
#print axioms ABG4.log_radius_interpolation
#print axioms ABG4.cylinder_to_ball
#print axioms ABG4.local_dimension_comparison
#print axioms ABG4.assemble_full_patch_law
#print axioms ABG4.stage_union_domain
#print axioms ABG4.actual_stage_window_convergence
#print axioms ABG4.mixed_local_dimension
#print axioms ABG4.brownian_endpoint_of_cylinder_estimates
#print axioms ABG4.ae_endpoint_of_cylinder_estimates
#print axioms ABG4.PredictableRate.realized
#print axioms ABG4.ae_cylinder_estimates_of_predictable_rates
#print axioms ABG4.brownian_endpoint_of_predictable_rates
#print axioms Harmonic.euclideanWiener_finset_law
#print axioms Harmonic.harmonicMeasure_isProbabilityMeasure
#print axioms Harmonic.upperHausdorffDimension_eq_of_ae_tendsto_localDimensionQuotient
#print axioms Harmonic.harmonicMeasure_affineCoordinate_apply
#print axioms Harmonic.planarWiener_ae_avoids_point
#print axioms Harmonic.ae_tendsto_localDimensionQuotient_of_absolutelyContinuous
#print axioms ABG4.PhysicalStage.CapProfile.continuous_height
#print axioms ABG4.PhysicalStage.CapProfile.affine_nonpos_on_convexHull
#print axioms ABG4.PhysicalStage.CapProfile.affine_agree_on_convexHull
#print axioms ABG4.PhysicalStage.graphCap_open
#print axioms ABG4.PhysicalStage.graphCap_preconnected
#print axioms ABG4.PhysicalStage.OctadicPlacement.dist_place
#print axioms ABG4.PhysicalStage.OctadicPlacement.child_place
#print axioms ABG4.PhysicalStage.PlacedTree.exponent_increases
#print axioms ABG4.PhysicalStage.highLabel_iff_prefix_increment
#print axioms ABG4.PhysicalStage.graphCap_inter_chart_of_affineFacet
#print axioms ABG4.PhysicalStage.siteCap_inter_child_of_affineFacet
#print axioms ABG4.PhysicalStage.fluidStage_succ_inter_window
#print axioms ABG4.PhysicalStage.fluidStage_succ_diff_window
#print axioms ABG4.PhysicalStage.FacetIncidence.of_local_geometry
#print axioms ABG4.PhysicalStage.FacetIncidence.actual_stage_flat
#print axioms ABG4.PhysicalStage.FacetIncidence.physical_graft_topology
#print axioms ABG4.PhysicalStage.FacetIncidence.physical_exit_finite
#print axioms ABG4.PhysicalStage.physical_stage_exit_convergence
#print axioms ABG4.PhysicalStage.FacetIncidence.center_box_endpoint_of_physical_cylinders
#print axioms ABG4.PhysicalStage.r42_mesh_nodes
#print axioms ABG4.PhysicalStage.r42_meshAxis_endpoints
#print axioms ABG4.PhysicalStage.r42_meshAxis_step
#print axioms ABG4.PhysicalStage.r42_meshNode_inside
#print axioms ABG4.PhysicalStage.r42_rationalHeight_cast
#print axioms ABG4.PhysicalStage.r42_node_rounding
#print axioms ABG4.OrganizedSites.finite_words_bounded_level
#print axioms ABG4.OrganizedSites.Rules.finite_addresses_bounded_level
#print axioms ABG4.OrganizedSites.Rules.before_finite
#print axioms ABG4.OrganizedSites.Rules.rank_lt_iff_key_lt
#print axioms ABG4.OrganizedSites.Rules.enumeration_lt_iff_key_lt
#print axioms ABG4.OrganizedSites.Rules.enumeration_level_monotone
#print axioms ABG4.OrganizedSites.Rules.exists_level_cutoff
#print axioms ABG4.OrganizedSites.Rules.enumeration_zero
#print axioms ABG4.OrganizedSites.Rules.parent_before
#print axioms ABG4.OrganizedSites.Rules.intervening_incomparable
#print axioms ABG4.OrganizedSites.Windows.nested_of_prefix
#print axioms ABG4.OrganizedSites.Windows.incomparable_disjoint
#print axioms ABG4.OrganizedSites.Windows.intervening_disjoint
#print axioms ABG4.OrganizedSites.Layout.site_metrics
#print axioms ABG4.OrganizedSites.Layout.physical_exponent_monotone
#print axioms ABG4.OrganizedSites.Layout.exists_physical_cutoff
#print axioms ABG4.OrganizedSites.Layout.Geometry.facetIncidence
#print axioms ABG4.Periodic.physicalG_harmonic
#print axioms ABG4.Periodic.Q_eq_physical_gradient
#print axioms ABG4.Periodic.slab_of_residual
#print axioms ABG4.Periodic.smooth_graph_of_slabs
#print axioms ABG4.Periodic.root_translate
#print axioms ABG4.Periodic.cellAverage_upper
#print axioms ABG4.Periodic.periodMean_eq_grid
#print axioms ABG4.Periodic.entropy_of_cell_bounds
#print axioms Harmonic.harmonicMeasure_mutuallyAbsolutelyContinuous_of_poles
#print axioms Harmonic.harmonicMeasure_common_window_null_iff
#print axioms Harmonic.harmonicMeasure_common_window_mutuallyAbsolutelyContinuous
#print axioms Harmonic.harmonicMeasure_ball_center_eq_map_unitSphereProbability
#print axioms Harmonic.harmonicMeasure_ball_mean
#print axioms Harmonic.harmonicMeasure_le_harnack_chain
#print axioms Harmonic.lintegral_killedTransition_swap
#print axioms Harmonic.lintegral_killedOccupation_swap
#print axioms Harmonic.planarEntranceMeasure_apply_eq_layer
#print axioms Harmonic.planarEntranceMeasure_eq_bind_verticalDensity
#print axioms Harmonic.integral_planarEntranceMeasure_eq_verticalDensity
#print axioms Harmonic.harmonicMeasure_planarEntranceMeasure_absolutelyContinuous
#print axioms Harmonic.ae_tendsto_exitPoint_varyingDomains
#print axioms Harmonic.tendsto_planarEntranceMeasure_real_varyingPatches
#print axioms Harmonic.gaussianGenerator_estimate_contDiff
#print axioms Harmonic.dynkin_boundedExit_laplacian_compactSupport
#print axioms Harmonic.dynkin_exit_laplacian_compactSupport
#print axioms Harmonic.dynkin_exit_laplacian_nonneg
#print axioms ABG4.RoundedGenerator.triangleCell_eq_convexHull
#print axioms ABG4.RoundedGenerator.triangleHeight_rounding_gap
#print axioms ABG4.RoundedGenerator.triangleHeight_lower_slope
#print axioms ABG4.RoundedGenerator.triangleHeight_upper_slope
#print axioms ABG4.RoundedGenerator.exists_ringCell
#print axioms ABG4.RoundedGenerator.roundedProfile_height
#print axioms ABG4.RoundedGenerator.roundedProfile_height_node
#print axioms ABG4.RoundedGenerator.roundedProfile_height_triangle
#print axioms ABG4.TaperedGenerator.taperRoot_isGreatest
#print axioms ABG4.TaperedGenerator.taperRoot_slope_of_periodic_bounds
#print axioms ABG4.TaperedGenerator.profile_height_depth
#print axioms ABG4.PeriodicPropagation.vertical_one_eighth_above_graph
#print axioms ABG4.PeriodicPropagation.horizontal_ratio_79_above_graph
#print axioms ABG4.PeriodicPropagation.taper_slope_from_boundary
#print axioms ABG4.PeriodicPropagation.taper_slope_from_phase_jet
#print axioms ABG4.PeriodicInterval.firstCell_slab
#print axioms ABG4.PeriodicInterval.firstCell_exists_unique
#print axioms ABG4.PeriodicInterval.densityBox_sound
#print axioms ABG4.PhaseTable.gridTrig_sound
#print axioms Harmonic.planarEntranceMeasure_distributionalFlux
#print axioms Harmonic.locallyIntegrable_planarFluxPotential
#print axioms Harmonic.planarEntranceMeasure_nested_balance
#print axioms Harmonic.signedFluxEntropy_rescale_cancel
#print axioms Harmonic.harmonicOnNhd_exitPotential
#print axioms Harmonic.harmonicOnNhd_outward_height_potential
#print axioms ABG4.Cone.physicalBarrier_laplacian_eq
#print axioms ABG4.Cone.physicalBarrier_exit_supermean
#print axioms ABG4.Cone.exit_charge_in_punctured_cone
#print axioms Harmonic.planarFluxPotential_pos
#print axioms Harmonic.continuous_planarFluxPotential_of_exteriorBalls
#print axioms Harmonic.exists_carlesonBound_of_harmonic_corkscrew
#print axioms Harmonic.harmonicProfile_le_polynomial_of_dyadic_harnackChain
#print axioms Harmonic.planarFlux_lower_of_corkscrew_profile
#print axioms Harmonic.planarFlux_upper_of_profile
#print axioms ABG4.Periodic.phaseAverage_Q_div_vertical
#print axioms ABG4.Periodic.phaseAverage_Q_on_zero_graph
#print axioms ABG4.Periodic.periodMean_eq_physicalSignedEntropy
#print axioms ABG4.Periodic.physicalGraphJacobian_eq
#print axioms ABG4.Periodic.physicalPeriodAverage_graphJacobian_mul_gradient
#print axioms ABG4.Periodic.physicalPeriodAverage_graph_gradient_sq
#print axioms ABG4.OctadicWhitney.facetCatalog_nonempty
#print axioms ABG4.OctadicWhitney.markedCatalog_finite_level
#print axioms ABG4.OctadicWhitney.orientedWindow_projects_inside
#print axioms ABG4.OctadicWhitney.sameFacet_windows_disjoint

#print axioms ABG4.FacetSlopes.taperRoot_hessian_operator_bound
#print axioms ABG4.FacetSlopes.r42_profile_slope_from_phase_jet
#print axioms ABG4.FlatRate.flat_rate_identity
#print axioms ABG4.FlatRate.flat_tree_cylinder_mass
#print axioms ABG4.FlatRate.pole_aperture_exactDimension
#print axioms ABG4.JetCellCertificate.centerRawBoxWith_sound
#print axioms ABG4.JetCellCertificate.cellAverage_upper_of_jet_boxes
#print axioms ABG4.JetCellCertificate.slab_of_centered_raw_enclosures
#print axioms ABG4.RowReplayPair.slab_replayed
#print axioms ABG4.RowReplayPair.midpoint_exists_replayed
#print axioms ABG4.RowReplayPair.shared_crossing_replayed
#print axioms ABG4.RowReplayPair.actualHessian_negative
#print axioms ABG4.FixedCenterReplayPair.fixed_jet_cache_checks
#print axioms ABG4.FixedCenterReplayPair.fixedModel_sound
#print axioms ABG4.eventually_conditional_block_rates
#print axioms ABG4.exists_common_block_and_run_length
#print axioms ABG4.ae_schedule_rate_of_conditional_block_means
#print axioms ABG4.ae_condExp_eq_prefixWordIntegral
#print axioms Harmonic.MeasurePowerBound.discrete_information
#print axioms ABG4.Periodic.smoothRellich_identity
#print axioms ABG4.Periodic.smoothRellich_R42_trace_bound
#print axioms ABG4.PhysicalEntropyNear.core_after_period_average
#print axioms ABG4.PhysicalEntropyNear.certified_shared_near_entropy
#print axioms ABG4.PhysicalEntropyNear.normalized_site_decrement
#print axioms ABG4.PhysicalEntropyNear.signed_site_decrement_rescale
#print axioms ABG4.ReflectedKernel.oddHalfBallData_normal_probability_average
#print axioms ABG4.ReflectedKernel.harmonicMeasure_translatedHalfBall_cap_axis_le
#print axioms ABG4.ReflectedKernel.abs_laplacian_oddHalfBallData_normal_le_at_47_100
#print axioms ABG4.PhysicalPotentialCorrection.exists_positive_physical_inwardDerivative
#print axioms ABG4.PhysicalPotentialCorrection.traceBound_lt_two_pow_thirteen_eps_of_physical_site
#print axioms ABG4.OrientedFacetWindows.roundedLocalFacetGeometry
#print axioms ABG4.OrientedFacetWindows.rounded_cap_inter_window
#print axioms ABG4.PhysicalLongRunGeometry.uniform_root_atoms
#print axioms ABG4.ae_physical_cylinders_of_wordLaws
#print axioms ABG4.center_box_endpoint_of_physical_wordLaws
#print axioms Harmonic.harmonicMeasure_map_affineSimilarity
#print axioms Harmonic.harmonicMeasure_similarity_map_restrict
#print axioms ABG4.PhysicalMixedLayout.mixedGraft_eq_address_union
#print axioms ABG4.PhysicalMixedLayout.generatorBounds_of_phaseJet
#print axioms ABG4.PhysicalMixedLayout.flat_actual_cylinder_mass
#print axioms ABG4.PhysicalMixedLayout.mixedBox_endpoint_of_actual_wordLaws
#print axioms ABG4.PhysicalAge.physical_pre_group_excursion_charge
#print axioms ABG4.PhysicalAge.physical_post_site_age_bound
#print axioms ABG4.PhysicalEntropyFar.brownian_far_log_moment_of_local_caps
#print axioms ABG4.PhysicalEntropyFar.far_correction

#print axioms ABG4.MixedPhaseGeometry.finite_tail_closed_phase
#print axioms ABG4.MixedPhaseGeometry.limiting_tail_closed_phase
#print axioms ABG4.MixedPhaseGeometry.actual_limiting_bilateral_graph
#print axioms ABG4.MixedPhaseGeometry.actual_limiting_corkscrews
#print axioms ABG4.Periodic.capProfile_brownianCorrection_R42_trace_bound_of_collar_value
#print axioms Harmonic.brownianGreen3_distributional_laplacian
#print axioms Harmonic.planarEntranceMeasure_restrict_affineFace_eq
#print axioms ABG4.PhysicalFarGreen.height_div_32_le_brownianGreen3_of_subset_halfBall
#print axioms ABG4.actual_wordLaw_power_of_paired_returns
#print axioms ABG4.PhysicalWordTransfer.of_pairedReturns
#print axioms ABG4.PhysicalWordTransfer.of_stepMoments
#print axioms ABG4.PhysicalEdgeFlux.physical_fine_flux_age_total
#print axioms ABG4.PhysicalLongLag.physical_long_width_charge_measure
#print axioms ABG4.SlopeBlock32.verified_blocks
#print axioms ABG4.IntegerRectSlabs.periodic_rect_graph
#print axioms ABG4.R42FourthQuadrature.entropy_of_fourth_boxes
#print axioms ABG4.ExprAxisDerivative.H_line_fourth_box

#print axioms ABG4.Rellich.tendsto_planarFluxPotential_trueSeam_collar_value
#print axioms ABG4.Periodic.taperedProfile_brownianCorrection_R42_trace_bound_of_rises
#print axioms ABG4.PhysicalFarFlux.brownianGreen3_affineFace_flux
#print axioms ABG4.PhysicalFarFlux.exterior_bulk_inequalities_of_site
#print axioms ABG4.PhysicalFarFlux.far_correction_of_actual_flux
#print axioms ABG4.PhysicalMixedLayout.mixed_root_generation_coverage
#print axioms ABG4.PhysicalMixedLayout.mixed_child_width_exponential_tail
#print axioms ABG4.PhysicalMixedLayout.mixed_step_moments
#print axioms ABG4.PhysicalMixedLayout.mixed_root_window_trapping
#print axioms ABG4.PhysicalMixedLayout.mixedBox_rational_endpoint_of_word_transfer
#print axioms ABG4.MixedMatchedReturn.suffix_valid_iff
#print axioms ABG4.MixedMatchedReturn.suffixRoot_inter_eq_of_finite_match
#print axioms ABG4.MixedMatchedReturn.suffixRoot_eq_of_match
#print axioms ABG4.MixedMatchedReturn.relativeSimilarity_prefixChart
#print axioms ABG4.MixedMatchedReturn.actual_common_window
#print axioms ABG4.MixedMatchedReturn.actualPatchLaw_isProbabilityMeasure
#print axioms ABG4.MixedMatchedReturn.actual_power_on_common_suffix
#print axioms ABG4.MixedMatchedReturn.actual_power_of_retained_finite_match
#print axioms ABG4.MixedMatchedReturn.actual_high_power_on_retained_windows
#print axioms ABG4.MixedMatchedReturn.exists_retained_suffix_frontier
#print axioms ABG4.MixedMatchedReturn.actual_high_root_child_comparison
#print axioms ABG4.MixedMatchedReturn.actual_half_sibling_comparison
#print axioms ABG4.PhysicalLongLag.actual_mixed_shellCone
#print axioms ABG4.PhysicalLongLag.actual_mixed_longShell_decay
#print axioms ABG4.PhysicalLongLag.upperFluxCutoff_nonempty
#print axioms ABG4.PhysicalLongLag.actual_mixed_long_site_charge
#print axioms ABG4.FixedR42ParentGraph.periodic_entropy_of_mixed_cells
#print axioms ABG4.FixedR42ParentSlope.first_eight_actual_slopes
#print axioms ABG4.FixedR42Midpoint256.actual_midpoint_row_sum
#print axioms ABG4.MixedLongRunTransfer.suffixRoot_compactSideConvergence
#print axioms ABG4.MixedLongRunTransfer.actual_uniform_root_atoms
#print axioms ABG4.MixedLongRunTransfer.actual_word_chart_agreement
#print axioms ABG4.MixedShiftedOutward.shiftedRoot_outwardPhaseModels
#print axioms ABG4.MixedShiftedPower.actual_shifted_localReturns
#print axioms ABG4.MixedShiftedPower.actual_paired_planar_returns
#print axioms ABG4.MixedShiftedPower.actual_word_transfer_from_homogeneous_rates
#print axioms ABG4.PhysicalMixedLayout.mixedBox_rational_endpoint_of_homogeneous_rates
#print axioms ABG4.Periodic.r42_actual_comparison_forcing_budget
#print axioms ABG4.Periodic.r42_actual_cartesian_forcing_budget
#print axioms ABG4.Periodic.exists_r42_actual_comparison_extension_with_forcing_budget
#print axioms ABG4.Periodic.r42Residual_value_bound
#print axioms ABG4.WidthAgeGeometry.mem_widthSites_iff
#print axioms ABG4.WidthAgeFlux.groupDensity_padded_square_mass
#print axioms ABG4.WidthAgeFlux.short_width_age_charge
#print axioms ABG4.WidthAgeFlux.long_width_age_charge
#print axioms ABG4.PhysicalCarleson.survival_eighth_of_shellCone
#print axioms ABG4.PhysicalCarleson.physical_long_carleson_aperture
#print axioms ABG4.PhysicalMixedHarnack.actual_mixed_comparable_scale
#print axioms ABG4.PhysicalMixedHarnack.actual_mixed_long_carleson_aperture
#print axioms ABG4.PhysicalMixedHarnack.actual_mixed_long_site_charge_of_corkscrew_aperture
#print axioms ABG4.PhysicalLongLag.actual_mixed_site_aperture_lower
