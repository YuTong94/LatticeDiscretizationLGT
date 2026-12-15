import KSRefinement
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean Audit.lean` after `lake build`. The first checks show
the theorem statements. The last check takes all safe declarations in every project
module, including private helpers, and visits their transitive dependencies.
Compiler-generated unsafe runtime specializations cannot appear in proofs.
-/

#check KS.Hamiltonian.Poly.selfadjoint
#print axioms KS.Hamiltonian.Poly.selfadjoint
#check KS.Hamiltonian.Poly.compact
#print axioms KS.Hamiltonian.Poly.compact
#check KS.Hamiltonian.Poly.physical_selfadjoint
#print axioms KS.Hamiltonian.Poly.physical_selfadjoint
#check KS.Hamiltonian.Poly.family
#print axioms KS.Hamiltonian.Poly.family
#check KS.Hamiltonian.Poly.spectrum
#print axioms KS.Hamiltonian.Poly.spectrum
#check KS.Hamiltonian.Poly.Family.generator
#print axioms KS.Hamiltonian.Poly.Family.generator
#check KS.Hamiltonian.Poly.Family.strict
#print axioms KS.Hamiltonian.Poly.Family.strict
#check KS.Hamiltonian.Poly.heat
#print axioms KS.Hamiltonian.Poly.heat
#check KS.PhysicalParameters.exact_trace
#print axioms KS.PhysicalParameters.exact_trace
#check KS.PhysicalParameters.subdivision
#print axioms KS.PhysicalParameters.subdivision
#check KS.Hamiltonian.Poly.Graph.in_operator
#print axioms KS.Hamiltonian.Poly.Graph.in_operator
#check KS.Hamiltonian.Spectrum.physical_eigen
#print axioms KS.Hamiltonian.Spectrum.physical_eigen
#check KS.Hamiltonian.Heat.unique
#print axioms KS.Hamiltonian.Heat.unique
#check KS.Model.trace_independent
#print axioms KS.Model.trace_independent
#check KS.PhysicalParameters.trace_refinement
#print axioms KS.PhysicalParameters.trace_refinement
#check KS.PhysicalParameters.response_trace_refinement
#print axioms KS.PhysicalParameters.response_trace_refinement
#check KS.Cover.curvature
#print axioms KS.Cover.curvature
#check KS.Cover.tree_compose
#print axioms KS.Cover.tree_compose
#check KS.Cover.circulation_mass
#print axioms KS.Cover.circulation_mass
#check KS.Cover.box_bijective
#print axioms KS.Cover.box_bijective
#check KS.Rooted.Hierarchy.exact_product
#print axioms KS.Rooted.Hierarchy.exact_product
#check KS.Rooted.Hierarchy.products
#print axioms KS.Rooted.Hierarchy.products
#check KS.Rooted.Hierarchy.comparison
#print axioms KS.Rooted.Hierarchy.comparison
#check KS.Cover.GaussianLifts.hierarchy
#print axioms KS.Cover.GaussianLifts.hierarchy
#check KS.Cover.GaussianLifts.uniform
#print axioms KS.Cover.GaussianLifts.uniform
#check KS.Envelope.assignment
#print axioms KS.Envelope.assignment
#check KS.Envelope.critical_displacement
#print axioms KS.Envelope.critical_displacement
#check KS.Envelope.root_variation
#print axioms KS.Envelope.root_variation
#check KS.Envelope.coefficients
#print axioms KS.Envelope.coefficients
#check KS.Rooted.form_bound
#print axioms KS.Rooted.form_bound
#check KS.Rooted.LiftBound.substitute
#print axioms KS.Rooted.LiftBound.substitute
#check KS.Rooted.Hierarchy.Assignment.step
#print axioms KS.Rooted.Hierarchy.Assignment.step
#check KS.Fiber.G1
#print axioms KS.Fiber.G1
#check KS.Fiber.G1_sum
#print axioms KS.Fiber.G1_sum
#check KS.Fiber.Quadratic.projected_zero
#print axioms KS.Fiber.Quadratic.projected_zero
#check KS.Fiber.Quadratic.G2
#print axioms KS.Fiber.Quadratic.G2
#check KS.Fiber.Quadratic.effective
#print axioms KS.Fiber.Quadratic.effective
#check KS.Slab.hessian_action
#print axioms KS.Slab.hessian_action
#check KS.Slab.G2
#print axioms KS.Slab.G2
#check KS.Slab.constraints
#print axioms KS.Slab.constraints
#check KS.Slab.lift_bound
#print axioms KS.Slab.lift_bound
#check KS.Disk.persist
#print axioms KS.Disk.persist
#check KS.Strip.denominator
#print axioms KS.Strip.denominator
#check KS.Strip.gram_lower
#print axioms KS.Strip.gram_lower
#check KS.Strip.system_real
#print axioms KS.Strip.system_real
#check KS.Strip.width_pos
#print axioms KS.Strip.width_pos
#check KS.Strip.inverse_holo
#print axioms KS.Strip.inverse_holo
#check KS.Strip.inverse_bound_H2
#print axioms KS.Strip.inverse_bound_H2
#check KS.Strip.lift_real
#print axioms KS.Strip.lift_real
#check KS.Strip.summation
#print axioms KS.Strip.summation
#check KS.Strip.reconstruct_periodic
#print axioms KS.Strip.reconstruct_periodic
#check KS.Brillouin.decay
#print axioms KS.Brillouin.decay
#check KS.Slab.physical_eq
#print axioms KS.Slab.physical_eq
#check KS.Slab.covariant
#print axioms KS.Slab.covariant
#check KS.Slab.kernel_bound
#print axioms KS.Slab.kernel_bound
#check KS.Slab.gradient_bound
#print axioms KS.Slab.gradient_bound
#check KS.Slab.holder
#print axioms KS.Slab.holder
#check KS.Slab.differences
#print axioms KS.Slab.differences
#check KS.Slab.G3
#print axioms KS.Slab.G3
#check KS.Brillouin.inversion
#print axioms KS.Brillouin.inversion
#check KS.Slab.plane_action
#print axioms KS.Slab.plane_action
#check KS.Slab.gauge
#print axioms KS.Slab.gauge
#check KS.Slab.reproduce
#print axioms KS.Slab.reproduce
#check KS.Grouping.nested
#print axioms KS.Grouping.nested
#check KS.Block.block_reconstruct
#print axioms KS.Block.block_reconstruct
#check KS.Block.G4
#print axioms KS.Block.G4
#check KS.Block.differences
#print axioms KS.Block.differences
#check KS.Block.holder
#print axioms KS.Block.holder
#check KS.Block.gauge
#print axioms KS.Block.gauge
#check KS.Block.curvature
#print axioms KS.Block.curvature
#check KS.Block.lifts
#print axioms KS.Block.lifts
#check KS.Block.products
#print axioms KS.Block.products
#check KS.Slab.G5
#print axioms KS.Slab.G5
#check KS.Dyadic.G6
#print axioms KS.Dyadic.G6
#check KS.Dyadic.gauge_sum
#print axioms KS.Dyadic.gauge_sum
#check KS.Dyadic.residual_pair
#print axioms KS.Dyadic.residual_pair
#check KS.Dyadic.physical_error
#print axioms KS.Dyadic.physical_error
#check KS.Dyadic.increment_error
#print axioms KS.Dyadic.increment_error
#check KS.Block.derivative_comparison
#print axioms KS.Block.derivative_comparison
#check KS.Block.close
#print axioms KS.Block.close
#check KS.Block.compared
#print axioms KS.Block.compared
#check KS.Block.uniform
#print axioms KS.Block.uniform
#check KS.SlabTime.path_minimum
#print axioms KS.SlabTime.path_minimum
#check KS.SlabTime.gap
#print axioms KS.SlabTime.gap
#check KS.SlabTime.rooted_comparison
#print axioms KS.SlabTime.rooted_comparison
#check KS.SlabTime.coefficient_probe
#print axioms KS.SlabTime.coefficient_probe
#check KS.SlabTime.coefficient_symmetric
#print axioms KS.SlabTime.coefficient_symmetric
#check KS.SlabTime.coefficient_comparison
#print axioms KS.SlabTime.coefficient_comparison
#check KS.Block.Geometry.diagonal_products
#print axioms KS.Block.Geometry.diagonal_products
#check KS.Block.Geometry.gaussian_change
#print axioms KS.Block.Geometry.gaussian_change
#check KS.Block.Inputs.identifies
#print axioms KS.Block.Inputs.identifies
#check KS.Block.Inputs.pair
#print axioms KS.Block.Inputs.pair
#check KS.Block.Inputs.uniform
#print axioms KS.Block.Inputs.uniform
#check KS.Block.Inputs.difference
#print axioms KS.Block.Inputs.difference
#check KS.Block.Inputs.restart
#print axioms KS.Block.Inputs.restart
#check KS.Block.Schedule.decompose
#print axioms KS.Block.Schedule.decompose
#check KS.Block.Interaction.unique_path
#print axioms KS.Block.Interaction.unique_path
#check KS.Block.Interaction.initial
#print axioms KS.Block.Interaction.initial
#check KS.Block.Interaction.comparison
#print axioms KS.Block.Interaction.comparison
#check KS.PhysicalParameters.small_aspect
#print axioms KS.PhysicalParameters.small_aspect
#check KS.PhysicalParameters.slab_trace
#print axioms KS.PhysicalParameters.slab_trace
#check KS.Block.Schedule.quadratic_rule
#print axioms KS.Block.Schedule.quadratic_rule
#check KS.Block.Schedule.transport_rule
#print axioms KS.Block.Schedule.transport_rule
#check KS.Cluster.Network.estimate
#print axioms KS.Cluster.Network.estimate
#check KS.Cluster.Network.local_rule
#print axioms KS.Cluster.Network.local_rule
#check KS.Cluster.Network.source
#print axioms KS.Cluster.Network.source
#check KS.Cluster.output_norm
#print axioms KS.Cluster.output_norm
#check KS.Axial.exp_logQ
#print axioms KS.Axial.exp_logQ
#check KS.Axial.logQ_equivariant
#print axioms KS.Axial.logQ_equivariant
#check KS.Axial.χ_gauge
#print axioms KS.Axial.χ_gauge
#check KS.Axial.tree_identity
#print axioms KS.Axial.tree_identity
#check KS.Axial.monomial_uniform
#print axioms KS.Axial.monomial_uniform
#check KS.Axial.derivative_cost
#print axioms KS.Axial.derivative_cost
#check KS.Axial.tensor_eq
#print axioms KS.Axial.tensor_eq
#check KS.Block.Diagram.local_rule
#print axioms KS.Block.Diagram.local_rule
#check KS.Block.System.bounded
#print axioms KS.Block.System.bounded
#check KS.Block.System.comparison
#print axioms KS.Block.System.comparison
#check KS.Axial.Regular.tree
#print axioms KS.Axial.Regular.tree
#check KS.Axial.Regular.color_le
#print axioms KS.Axial.Regular.color_le
#check KS.Grid.sample_lift
#print axioms KS.Grid.sample_lift
#check KS.Trial.sensitivity
#print axioms KS.Trial.sensitivity
#check KS.Trial.ShellPair.evaluate
#print axioms KS.Trial.ShellPair.evaluate
#check KS.PhysicalParameters.trial_trace
#print axioms KS.PhysicalParameters.trial_trace
#check KS.PhysicalParameters.diagram_trace
#print axioms KS.PhysicalParameters.diagram_trace
#check KS.Trial.prob
#print axioms KS.Trial.prob
#check KS.Trial.transfer
#print axioms KS.Trial.transfer
#check KS.Trial.rounded
#print axioms KS.Trial.rounded
#check KS.Binary.quotient
#print axioms KS.Binary.quotient
#check KS.Binary.measurable_endpoint
#print axioms KS.Binary.measurable_endpoint
#check KS.Binary.endpoint_comp
#print axioms KS.Binary.endpoint_comp
#check KS.Binary.endpoint_gauge
#print axioms KS.Binary.endpoint_gauge
#check KS.Binary.endpoint_quotient
#print axioms KS.Binary.endpoint_quotient
#check KS.Binary.observable_endpoint
#print axioms KS.Binary.observable_endpoint
#check KS.Binary.Agree.iterate
#print axioms KS.Binary.Agree.iterate
#check KS.Binary.raw_plane
#print axioms KS.Binary.raw_plane
#check KS.Binary.raw_reflections
#print axioms KS.Binary.raw_reflections
#check KS.Binary.raw_face_gap
#print axioms KS.Binary.raw_face_gap
#check KS.Grid.R1
#print axioms KS.Grid.R1
#check KS.Grid.grouped_R1
#print axioms KS.Grid.grouped_R1
#check KS.Tile.bad_local
#print axioms KS.Tile.bad_local
#check KS.Tile.cover_iff
#print axioms KS.Tile.cover_iff
#check KS.Tile.disseminated
#print axioms KS.Tile.disseminated
#check KS.Tile.Layout.energy
#print axioms KS.Tile.Layout.energy
#check KS.Tile.Layout.R2
#print axioms KS.Tile.Layout.R2
#check KS.Tile.Route.boards
#print axioms KS.Tile.Route.boards
#check KS.Tile.Route.R4
#print axioms KS.Tile.Route.R4
#check KS.Tile.Route.common_failure
#print axioms KS.Tile.Route.common_failure
#check KS.Plane.bad_iff
#print axioms KS.Plane.bad_iff
#check KS.Plane.endpoint_reflection
#print axioms KS.Plane.endpoint_reflection
#check KS.Torus.board
#print axioms KS.Torus.board
#check KS.Reflection.Faces.Cut.kernel
#print axioms KS.Reflection.Faces.Cut.kernel
#check KS.Tile.Layout.single_board
#print axioms KS.Tile.Layout.single_board
#check KS.Tile.Layout.groups
#print axioms KS.Tile.Layout.groups
#check KS.Tile.Layout.R3
#print axioms KS.Tile.Layout.R3
#check KS.Tile.Route.reflections
#print axioms KS.Tile.Route.reflections
#check KS.Tile.Route.unrestricted_R4
#print axioms KS.Tile.Route.unrestricted_R4
#check KS.Tile.Route.boardLaw
#print axioms KS.Tile.Route.boardLaw
#check KS.Hamiltonian.Poly.Family.local_error
#print axioms KS.Hamiltonian.Poly.Family.local_error
#check KS.Hamiltonian.Poly.Family.uniform_kernel
#print axioms KS.Hamiltonian.Poly.Family.uniform_kernel
#check KS.Hamiltonian.Poly.Family.trotter_le
#print axioms KS.Hamiltonian.Poly.Family.trotter_le
#check KS.Hamiltonian.Poly.Family.event_limit
#print axioms KS.Hamiltonian.Poly.Family.event_limit
#check KS.Hamiltonian.Poly.Family.free_product
#print axioms KS.Hamiltonian.Poly.Family.free_product
#check KS.Hamiltonian.Poly.Family.single_inv
#print axioms KS.Hamiltonian.Poly.Family.single_inv
#check KS.RP.Factors.compose
#print axioms KS.RP.Factors.compose
#check KS.Torus.trotter_factor
#print axioms KS.Torus.trotter_factor
#check KS.Hamiltonian.Heat.reflection_positive
#print axioms KS.Hamiltonian.Heat.reflection_positive
#check KS.Model.reflection_positive
#print axioms KS.Model.reflection_positive
#check KS.Model.R3
#print axioms KS.Model.R3
#check KS.Model.R4
#print axioms KS.Model.R4
#check KS.Model.common_failure
#print axioms KS.Model.common_failure
#check KS.Micro.kernel_bound
#print axioms KS.Micro.kernel_bound
#check KS.Micro.partition_bound
#print axioms KS.Micro.partition_bound
#check KS.Micro.W_eq
#print axioms KS.Micro.W_eq
#check KS.Micro.slab_moment
#print axioms KS.Micro.slab_moment
#check KS.Model.microscopic
#print axioms KS.Model.microscopic
#check KS.Model.Initial.history
#print axioms KS.Model.Initial.history
#check KS.Model.bounded_history
#print axioms KS.Model.bounded_history
#check KS.Block.block_extend
#print axioms KS.Block.block_extend
#check KS.SlabTime.extraction
#print axioms KS.SlabTime.extraction
#check KS.SlabTime.assigned_tree
#print axioms KS.SlabTime.assigned_tree
#check KS.SlabTime.gaussian_value
#print axioms KS.SlabTime.gaussian_value
#check KS.SlabTime.colorPower_gauge
#print axioms KS.SlabTime.colorPower_gauge
#check KS.Axial.mismatch_word
#print axioms KS.Axial.mismatch_word
#check KS.SlabTime.gaussian_coercivity
#print axioms KS.SlabTime.gaussian_coercivity
#check KS.Trial.sector_bound
#print axioms KS.Trial.sector_bound
#check KS.Trial.control
#print axioms KS.Trial.control
#check KS.Trial.tiny_volume
#print axioms KS.Trial.tiny_volume
#check KS.Trial.Control.trial_moment
#print axioms KS.Trial.Control.trial_moment
#check KS.Transport.Endpoint.moment
#print axioms KS.Transport.Endpoint.moment
#check KS.Trial.Control.regular_moment
#print axioms KS.Trial.Control.regular_moment
#check KS.Model.retained_moments
#print axioms KS.Model.retained_moments
#check KS.Model.uniform_history
#print axioms KS.Model.uniform_history
#check KS.Transport.Ratio.density
#print axioms KS.Transport.Ratio.density
#check KS.Tile.Route.stopped_step
#print axioms KS.Tile.Route.stopped_step
#check KS.Tile.Route.Steps.stopped
#print axioms KS.Tile.Route.Steps.stopped
#check KS.Tile.Rules.steps
#print axioms KS.Tile.Rules.steps
#check KS.Tile.Rules.endpoint
#print axioms KS.Tile.Rules.endpoint
#check KS.Model.grid_tv
#print axioms KS.Model.grid_tv
#check KS.Model.grid_power
#print axioms KS.Model.grid_power
#check KS.Transport.Ratio.reverse
#print axioms KS.Transport.Ratio.reverse
#check KS.Tile.Route.Steps.backward
#print axioms KS.Tile.Route.Steps.backward
#check KS.Tile.Route.Steps.marginal
#print axioms KS.Tile.Route.Steps.marginal
#check KS.Model.replay_terminal
#print axioms KS.Model.replay_terminal
#check KS.Model.replay_comparison
#print axioms KS.Model.replay_comparison
#check KS.Model.Success.observation
#print axioms KS.Model.Success.observation
#check KS.ProductLaw.piDensity
#print axioms KS.ProductLaw.piDensity
#check KS.Shell.law_density
#print axioms KS.Shell.law_density
#check KS.Shell.weighted_stein
#print axioms KS.Shell.weighted_stein
#check KS.Shell.thermodynamic
#print axioms KS.Shell.thermodynamic
#check KS.Shell.ibp
#print axioms KS.Shell.ibp
#check KS.Quantile.draw
#print axioms KS.Quantile.draw
#check KS.Shell.coupled_family
#print axioms KS.Shell.coupled_family
#check KS.Shell.coupling
#print axioms KS.Shell.coupling
#check KS.Shell.clipping
#print axioms KS.Shell.clipping
#check KS.Shell.mixed_moment
#print axioms KS.Shell.mixed_moment
#check KS.Shell.Wick.recursion
#print axioms KS.Shell.Wick.recursion
#check KS.Shell.Wick.tilted_recursion
#print axioms KS.Shell.Wick.tilted_recursion
#check KS.Shell.Approx.increase
#print axioms KS.Shell.Approx.increase
#check KS.Shell.entry_reduction
#print axioms KS.Shell.entry_reduction
#check KS.Shell.radial_step
#print axioms KS.Shell.radial_step
#check KS.Shell.Admissible.radial_error
#print axioms KS.Shell.Admissible.radial_error
#check KS.Shell.Pure.insertion
#print axioms KS.Shell.Pure.insertion
#check KS.Shell.Pure.test
#print axioms KS.Shell.Pure.test
#check KS.Shell.Perturbation.admissible
#print axioms KS.Shell.Perturbation.admissible
#check KS.Shell.Pure.pairings
#print axioms KS.Shell.Pure.pairings
#check KS.Shell.Perturbation.step
#print axioms KS.Shell.Perturbation.step
#check KS.Shell.Perturbation.pure
#print axioms KS.Shell.Perturbation.pure
#check KS.Shell.Perturbation.insertion
#print axioms KS.Shell.Perturbation.insertion
#check KS.Shell.Perturbation.energy
#print axioms KS.Shell.Perturbation.energy
#check KS.Shell.Approx.integrate
#print axioms KS.Shell.Approx.integrate
#check KS.Shell.Perturbation.logarithm
#print axioms KS.Shell.Perturbation.logarithm
#check KS.Shell.fifth_order
#print axioms KS.Shell.fifth_order
#check KS.Shell.normal_survival
#print axioms KS.Shell.normal_survival
#check KS.Shell.tilted_box
#print axioms KS.Shell.tilted_box
#check KS.Shell.Overlap.masses
#print axioms KS.Shell.Overlap.masses
#check KS.Shell.Overlap.log_error
#print axioms KS.Shell.Overlap.log_error
#check KS.Shell.exit_order
#print axioms KS.Shell.exit_order
#check KS.Shell.regular_fifth_order
#print axioms KS.Shell.regular_fifth_order
#check KS.Shell.corrected_law
#print axioms KS.Shell.corrected_law
#check KS.Shell.Overlap.sample
#print axioms KS.Shell.Overlap.sample
#check KS.Shell.regular_draw
#print axioms KS.Shell.regular_draw
#check KS.Shell.history_inside
#print axioms KS.Shell.history_inside
#check KS.Model.compare_blocked
#print axioms KS.Model.compare_blocked
#check KS.Model.blocked_limit
#print axioms KS.Model.blocked_limit
#check KS.Model.replay_limit
#print axioms KS.Model.replay_limit
#check KS.PhysicalParameters.replay_trace
#print axioms KS.PhysicalParameters.replay_trace
#check KS.Trial.first_omission
#print axioms KS.Trial.first_omission
#check KS.Axial.restore
#print axioms KS.Axial.restore
#check KS.Trial.Localized.action_error
#print axioms KS.Trial.Localized.action_error
#check KS.Microscopic.Coefficients.log_total
#print axioms KS.Microscopic.Coefficients.log_total
#check KS.Tile.SeedData.initial
#print axioms KS.Tile.SeedData.initial
#check KS.Shell.coefficient_eq
#print axioms KS.Shell.coefficient_eq
#check KS.Shell.canonical_fifth_order
#print axioms KS.Shell.canonical_fifth_order
#check KS.Shell.Represents.effective
#print axioms KS.Shell.Represents.effective
#check KS.Tile.StepData.integrate
#print axioms KS.Tile.StepData.integrate
#check KS.Tile.Charts.rules
#print axioms KS.Tile.Charts.rules
#check KS.Model.regular_limit
#print axioms KS.Model.regular_limit
#check KS.PhysicalParameters.chart_trace
#print axioms KS.PhysicalParameters.chart_trace
#check KS.Block.raw_tangent
#print axioms KS.Block.raw_tangent
#check KS.Binary.Varies.raw_frame
#print axioms KS.Binary.Varies.raw_frame
#check KS.Binary.Varies.child
#print axioms KS.Binary.Varies.child
#check KS.Binary.commute
#print axioms KS.Binary.commute
#check KS.Binary.Varies.log_rate
#print axioms KS.Binary.Varies.log_rate
#check KS.Binary.grouped_local
#print axioms KS.Binary.grouped_local
#check KS.Binary.physical
#print axioms KS.Binary.physical
#check KS.Cube.fixed_raw
#print axioms KS.Cube.fixed_raw
#check KS.Cube.ref_regular
#print axioms KS.Cube.ref_regular
#check KS.Cube.ref_flat
#print axioms KS.Cube.ref_flat
#check KS.Cube.deviation_bound
#print axioms KS.Cube.deviation_bound
#check KS.Cube.forcing_bound
#print axioms KS.Cube.forcing_bound
#check KS.Cube.box_iff
#print axioms KS.Cube.box_iff
#check KS.Cube.domain
#print axioms KS.Cube.domain
#check KS.Cube.frame_congr
#print axioms KS.Cube.frame_congr
#check KS.Cube.grid_gauge
#print axioms KS.Cube.grid_gauge
#check KS.Cube.periodic_domain
#print axioms KS.Cube.periodic_domain
#check KS.Cube.tree_haar
#print axioms KS.Cube.tree_haar
#check KS.Cube.restore_haar
#print axioms KS.Cube.restore_haar
#check KS.Cube.weighted_free
#print axioms KS.Cube.weighted_free
#check KS.Cube.trial_forward
#print axioms KS.Cube.trial_forward
#check KS.Model.tree_split
#print axioms KS.Model.tree_split
#check KS.Stencil.Form.energy
#print axioms KS.Stencil.Form.energy
#check KS.Flat.straight_pulse
#print axioms KS.Flat.straight_pulse
#check KS.Flat.raw_group_grad
#print axioms KS.Flat.raw_group_grad
#check KS.Flat.raw_section
#print axioms KS.Flat.raw_section
#check KS.Flat.section_tree
#print axioms KS.Flat.section_tree
#check KS.Flat.section_shift
#print axioms KS.Flat.section_shift
#check KS.Flat.fill_curl
#print axioms KS.Flat.fill_curl
#check KS.Flat.zero_block
#print axioms KS.Flat.zero_block
#check KS.Flat.locate_bijective
#print axioms KS.Flat.locate_bijective
#check KS.Flat.section_energy
#print axioms KS.Flat.section_energy
#check KS.Flat.error_energy
#print axioms KS.Flat.error_energy
#check KS.Flat.kernel_energy
#print axioms KS.Flat.kernel_energy
#check KS.Flat.matrix_section
#print axioms KS.Flat.matrix_section
#check KS.Flat.uniform_gram
#print axioms KS.Flat.uniform_gram
#check KS.Flat.uniform_kernel
#print axioms KS.Flat.uniform_kernel
#check KS.Flat.uniform_hessian
#print axioms KS.Flat.uniform_hessian
#check KS.Binary.Varies.group_rate
#print axioms KS.Binary.Varies.group_rate
#check KS.Binary.total_group
#print axioms KS.Binary.total_group
#check KS.Flat.hard_rate
#print axioms KS.Flat.hard_rate
#check KS.Flat.hard_derivative
#print axioms KS.Flat.hard_derivative
#check KS.Flat.plaquette_derivative
#print axioms KS.Flat.plaquette_derivative
#check KS.Flat.smooth_box
#print axioms KS.Flat.smooth_box
#check KS.Flat.gaussian_lower
#print axioms KS.Flat.gaussian_lower
#check KS.Flat.gaussian_gap
#print axioms KS.Flat.gaussian_gap
#check KS.SlabTime.assigned_difference
#print axioms KS.SlabTime.assigned_difference
#check KS.Flat.cubic_power
#print axioms KS.Flat.cubic_power
#check KS.Trial.remainder_closed
#print axioms KS.Trial.remainder_closed
#check KS.Flat.trial_bound
#print axioms KS.Flat.trial_bound
#check KS.Flat.classical_gap
#print axioms KS.Flat.classical_gap
#check KS.Smooth.density_bound
#print axioms KS.Smooth.density_bound
#check KS.Trial.root_derivatives
#print axioms KS.Trial.root_derivatives
#check KS.Flat.local_derivatives
#print axioms KS.Flat.local_derivatives
#check KS.Flat.trial_derivatives
#print axioms KS.Flat.trial_derivatives
#check KS.Flat.hessian_of_cubic
#print axioms KS.Flat.hessian_of_cubic
#check KS.Flat.constraint_jacobian
#print axioms KS.Flat.constraint_jacobian
#check KS.Flat.classical_hessian
#print axioms KS.Flat.classical_hessian
#check KS.Flat.derivative_gaps
#print axioms KS.Flat.derivative_gaps
#check KS.Flat.twisted_rate
#print axioms KS.Flat.twisted_rate
#check KS.Flat.uniform_near_flat
#print axioms KS.Flat.uniform_near_flat
#check KS.Flat.variation_size
#print axioms KS.Flat.variation_size
#check KS.Flat.variation_change
#print axioms KS.Flat.variation_change
#check KS.Flat.section_error
#print axioms KS.Flat.section_error
#check KS.Flat.jacobian_defect
#print axioms KS.Flat.jacobian_defect
#check KS.Flat.hard_band
#print axioms KS.Flat.hard_band
#check KS.Flat.push_band
#print axioms KS.Flat.push_band
#check KS.Decay.approximate_gram
#print axioms KS.Decay.approximate_gram
#check KS.Flat.small_gram
#print axioms KS.Flat.small_gram
#check KS.Flat.jacobian_rows
#print axioms KS.Flat.jacobian_rows
#check KS.Flat.difference_rows
#print axioms KS.Flat.difference_rows
#check KS.Decay.gram_inv_rows
#print axioms KS.Decay.gram_inv_rows
#check KS.Decay.normal_right
#print axioms KS.Decay.normal_right
#check KS.Decay.normal_projection
#print axioms KS.Decay.normal_projection
#check KS.Flat.orthogonal_rows
#print axioms KS.Flat.orthogonal_rows
#check KS.Decay.lifted_derivative
#print axioms KS.Decay.lifted_derivative
#check KS.Decay.rectify_constraint
#print axioms KS.Decay.rectify_constraint
#check KS.Decay.LevelChart.inverse
#print axioms KS.Decay.LevelChart.inverse
#check KS.Decay.LevelChart.solve
#print axioms KS.Decay.LevelChart.solve
#check KS.Flat.hard_exact
#print axioms KS.Flat.hard_exact
#check KS.Flat.hard_chart
#print axioms KS.Flat.hard_chart
#check KS.Flat.HardChart.solution_lipschitz
#print axioms KS.Flat.HardChart.solution_lipschitz
#check KS.Flat.hard_solution
#print axioms KS.Flat.hard_solution
#check KS.Decay.LevelChart.smooth_inverse
#print axioms KS.Decay.LevelChart.smooth_inverse
#check KS.Decay.LevelChart.level_smooth
#print axioms KS.Decay.LevelChart.level_smooth
#check KS.Decay.ExpRows.det_pos
#print axioms KS.Decay.ExpRows.det_pos
#check KS.Decay.LevelChart.weight_pos
#print axioms KS.Decay.LevelChart.weight_pos
#check KS.Flat.HardChart.derivative_rows
#print axioms KS.Flat.HardChart.derivative_rows
#check KS.Flat.HardChart.derivative_zero
#print axioms KS.Flat.HardChart.derivative_zero
#check KS.Flat.HardChart.weight_in_y
#print axioms KS.Flat.HardChart.weight_in_y
#check KS.Decay.LevelChart.rectified_integral
#print axioms KS.Decay.LevelChart.rectified_integral
#check KS.Decay.LevelChart.rectified_lintegral
#print axioms KS.Decay.LevelChart.rectified_lintegral
#check KS.Decay.exchange_preserving
#print axioms KS.Decay.exchange_preserving
#check KS.Decay.normal_coords
#print axioms KS.Decay.normal_coords
#check KS.Decay.NormalCoords.window_integral
#print axioms KS.Decay.NormalCoords.window_integral
#check KS.Decay.LevelChart.disintegrate
#print axioms KS.Decay.LevelChart.disintegrate
#check KS.Decay.LevelChart.coarea
#print axioms KS.Decay.LevelChart.coarea
#check KS.Flat.HardChart.coarea
#print axioms KS.Flat.HardChart.coarea
#check KS.Flat.HardChart.zero_slice
#print axioms KS.Flat.HardChart.zero_slice
#check KS.Cube.linkJac_move
#print axioms KS.Cube.linkJac_move
#check KS.Cube.LinkBox.invariant
#print axioms KS.Cube.LinkBox.invariant
#check KS.Cube.LinkBox.translated
#print axioms KS.Cube.LinkBox.translated
#check KS.Cube.LinkBox.log_smooth
#print axioms KS.Cube.LinkBox.log_smooth
#check KS.Cube.colors_volume
#print axioms KS.Cube.colors_volume
#check KS.Cube.LinkBox.array_integral
#print axioms KS.Cube.LinkBox.array_integral
#check KS.Cube.LinkBox.array_log
#print axioms KS.Cube.LinkBox.array_log
#check KS.Decay.LevelChart.extend_continuous
#print axioms KS.Decay.LevelChart.extend_continuous
#check KS.Decay.LevelChart.slice_continuous
#print axioms KS.Decay.LevelChart.slice_continuous
#check KS.Decay.LevelChart.slice_integral
#print axioms KS.Decay.LevelChart.slice_integral
#check KS.Decay.LevelChart.log_pushforward
#print axioms KS.Decay.LevelChart.log_pushforward
#check KS.PatchDensity.glue
#print axioms KS.PatchDensity.glue
#check KS.Cube.LinkBox.transfer
#print axioms KS.Cube.LinkBox.transfer
#check KS.Cube.RegularPatch.density
#print axioms KS.Cube.RegularPatch.density
#check KS.Cube.moving_density
#print axioms KS.Cube.moving_density
#check KS.Flat.planted_field
#print axioms KS.Flat.planted_field
#check KS.Flat.free_deviation
#print axioms KS.Flat.free_deviation
#check KS.Flat.PatchSize.reach_inner
#print axioms KS.Flat.PatchSize.reach_inner
#check KS.Flat.block_radius
#print axioms KS.Flat.block_radius
#check KS.Cube.fiber_center
#print axioms KS.Cube.fiber_center
#check KS.Cube.fiberContent_limit
#print axioms KS.Cube.fiberContent_limit
#check KS.Flat.BlockRadius.density
#print axioms KS.Flat.BlockRadius.density
#check KS.Flat.BlockRadius.sharp
#print axioms KS.Flat.BlockRadius.sharp
#check KS.Cube.treeWeight_event
#print axioms KS.Cube.treeWeight_event
#check KS.Flat.BlockRadius.spacetime
#print axioms KS.Flat.BlockRadius.spacetime
#check KS.Trial.disintegrate
#print axioms KS.Trial.disintegrate
#check KS.Trial.uniform_disintegration
#print axioms KS.Trial.uniform_disintegration
#check KS.Trial.fiberDensity_finite
#print axioms KS.Trial.fiberDensity_finite
#check KS.Trial.fiber_real
#print axioms KS.Trial.fiber_real
#check KS.Tile.factorized_sliceMass
#print axioms KS.Tile.factorized_sliceMass
#check KS.Tile.FiberExpansion.step
#print axioms KS.Tile.FiberExpansion.step
#check KS.Tile.width_radius
#print axioms KS.Tile.width_radius
#check KS.PhysicalParameters.fiber_trace
#print axioms KS.PhysicalParameters.fiber_trace
#check KS.Flat.hessian_comp
#print axioms KS.Flat.hessian_comp
#check KS.Flat.normalEnergy_hessian
#print axioms KS.Flat.normalEnergy_hessian
#check KS.Flat.HardChart.energy_smooth
#print axioms KS.Flat.HardChart.energy_smooth
#check KS.Flat.HardChart.energy_hessian
#print axioms KS.Flat.HardChart.energy_hessian
#check KS.Flat.HardChart.identity_hessian
#print axioms KS.Flat.HardChart.identity_hessian
#check KS.Flat.constrained_gap
#print axioms KS.Flat.constrained_gap
#check KS.Axial.density_tail
#print axioms KS.Axial.density_tail
#check KS.Trial.root_tail
#print axioms KS.Trial.root_tail
#check KS.Flat.root_decay
#print axioms KS.Flat.root_decay
#check KS.Flat.trial_decay
#print axioms KS.Flat.trial_decay
#check KS.Flat.free_decay
#print axioms KS.Flat.free_decay
#check KS.Flat.free_tensor_rows
#print axioms KS.Flat.free_tensor_rows
#check KS.Flat.free_rows
#print axioms KS.Flat.free_rows
#check KS.Flat.free_grad_lipschitz
#print axioms KS.Flat.free_grad_lipschitz
#check KS.Trial.density_curvature
#print axioms KS.Trial.density_curvature
#check KS.Flat.coordinate_cost
#print axioms KS.Flat.coordinate_cost
#check KS.Flat.free_gradient
#print axioms KS.Flat.free_gradient
#check KS.Flat.gradVec_derivative
#print axioms KS.Flat.gradVec_derivative
#check KS.Flat.HardChart.projected_gradient
#print axioms KS.Flat.HardChart.projected_gradient
#check KS.Flat.HardChart.critical_kernel
#print axioms KS.Flat.HardChart.critical_kernel
#check KS.Flat.gradient_origin
#print axioms KS.Flat.gradient_origin
#check KS.Flat.uniform_gradient
#print axioms KS.Flat.uniform_gradient
#check KS.Smooth.Parametric.higher
#print axioms KS.Smooth.Parametric.higher
#check KS.Flat.mixed_continuous
#print axioms KS.Flat.mixed_continuous
#check KS.Flat.mixed_bound
#print axioms KS.Flat.mixed_bound
#check KS.Flat.hard_mixed
#print axioms KS.Flat.hard_mixed
#check KS.Flat.hard_derivatives
#print axioms KS.Flat.hard_derivatives
#check KS.Flat.hard_slot
#print axioms KS.Flat.hard_slot
#check KS.Decay.LevelChart.second
#print axioms KS.Decay.LevelChart.second
#check KS.Flat.HardChart.hessian_formula
#print axioms KS.Flat.HardChart.hessian_formula
#check KS.Flat.hard_lipschitz
#print axioms KS.Flat.hard_lipschitz
#check KS.Flat.jacobian_change_rows
#print axioms KS.Flat.jacobian_change_rows
#check KS.Flat.form_control
#print axioms KS.Flat.form_control
#check KS.Decay.RowControl.inverse
#print axioms KS.Decay.RowControl.inverse
#check KS.Flat.HardChart.tangent_control
#print axioms KS.Flat.HardChart.tangent_control
#check KS.Flat.uniform_pulled
#print axioms KS.Flat.uniform_pulled
#check KS.Flat.constrained_rows
#print axioms KS.Flat.constrained_rows
#check KS.Flat.EnergyBounds.hessian_close
#print axioms KS.Flat.EnergyBounds.hessian_close
#check KS.Flat.uniform_energy_bounds
#print axioms KS.Flat.uniform_energy_bounds
#check KS.Decay.morse_on_segment
#print axioms KS.Decay.morse_on_segment
#check KS.Decay.RowControl.velocity
#print axioms KS.Decay.RowControl.velocity
#check KS.Flat.fine_spectrum
#print axioms KS.Flat.fine_spectrum
#check KS.Flat.EnergyBounds.gap
#print axioms KS.Flat.EnergyBounds.gap
#check KS.Flat.minimum_scale
#print axioms KS.Flat.minimum_scale
#check KS.Flat.MinimumScale.averaged
#print axioms KS.Flat.MinimumScale.averaged
#check KS.Flat.MinimumScale.minimize
#print axioms KS.Flat.MinimumScale.minimize
#check KS.Flat.EnergyWell.morse
#print axioms KS.Flat.EnergyWell.morse
#check KS.Flat.uniform_minimum
#print axioms KS.Flat.uniform_minimum
#check KS.Flat.identity_minimum
#print axioms KS.Flat.identity_minimum
#check KS.Decay.penalized_gap
#print axioms KS.Decay.penalized_gap
#check KS.Decay.projected_gap
#print axioms KS.Decay.projected_gap
#check KS.Flat.penalty_rows
#print axioms KS.Flat.penalty_rows
#check KS.Flat.penalty_gap
#print axioms KS.Flat.penalty_gap
#check KS.Cube.transport_square
#print axioms KS.Cube.transport_square
#check KS.Flat.base_spin
#print axioms KS.Flat.base_spin
#check KS.Flat.rotated_hessian
#print axioms KS.Flat.rotated_hessian
#check KS.Flat.pure_penalty
#print axioms KS.Flat.pure_penalty
#check KS.Flat.pure_reference
#print axioms KS.Flat.pure_reference
#check KS.Smooth.Bound.slice_change
#print axioms KS.Smooth.Bound.slice_change
#check KS.Flat.root_interpolation
#print axioms KS.Flat.root_interpolation
#check KS.Flat.root_agreement
#print axioms KS.Flat.root_agreement
#check KS.Flat.root_locality
#print axioms KS.Flat.root_locality
#check KS.Flat.local_root_decay
#print axioms KS.Flat.local_root_decay
#check KS.Flat.free_locality
#print axioms KS.Flat.free_locality
#check KS.Flat.free_entry_locality
#print axioms KS.Flat.free_entry_locality
#check KS.Flat.AtFlat.locality
#print axioms KS.Flat.AtFlat.locality
#check KS.Flat.base_locality
#print axioms KS.Flat.base_locality
#check KS.Flat.penalty_locality
#print axioms KS.Flat.penalty_locality
#check KS.Flat.patch_near
#print axioms KS.Flat.patch_near
#check KS.Flat.penalty_patch
#print axioms KS.Flat.penalty_patch
#check KS.Flat.large_penalty
#print axioms KS.Flat.large_penalty
#check KS.Grid.cell_multiple
#print axioms KS.Grid.cell_multiple
#check KS.Flat.fine_mass_repeat
#print axioms KS.Flat.fine_mass_repeat
#check KS.Flat.free_repeat
#print axioms KS.Flat.free_repeat
#check KS.Flat.penalty_repeat
#print axioms KS.Flat.penalty_repeat
#check KS.Flat.uniform_penalty
#print axioms KS.Flat.uniform_penalty
#check KS.Flat.classical_reference_gap
#print axioms KS.Flat.classical_reference_gap
#check KS.Flat.uniform_classical_minimum
#print axioms KS.Flat.uniform_classical_minimum
#check KS.Decay.sylvester_gap
#print axioms KS.Decay.sylvester_gap
#check KS.Decay.Functions.root
#print axioms KS.Decay.Functions.root
#check KS.Decay.RootControl.difference
#print axioms KS.Decay.RootControl.difference
#check KS.Flat.fine_root_control
#print axioms KS.Flat.fine_root_control
#check KS.Decay.RootControl.smooth
#print axioms KS.Decay.RootControl.smooth
#check KS.Decay.RootControl.derivative
#print axioms KS.Decay.RootControl.derivative
#check KS.Flat.segment_smooth
#print axioms KS.Flat.segment_smooth
#check KS.Flat.morse_rows
#print axioms KS.Flat.morse_rows
#check KS.Flat.morse_slot
#print axioms KS.Flat.morse_slot
#check KS.Flat.MorseData.root_smooth
#print axioms KS.Flat.MorseData.root_smooth
#check KS.Flat.MorseData.derivative_rows
#print axioms KS.Flat.MorseData.derivative_rows
#check KS.Flat.uniform_minimum_rows
#print axioms KS.Flat.uniform_minimum_rows
#check KS.Flat.classical_morse
#print axioms KS.Flat.classical_morse
#check KS.Flat.MorseData.derivative_slot
#print axioms KS.Flat.MorseData.derivative_slot
#check KS.Flat.MorseData.forward_derivative
#print axioms KS.Flat.MorseData.forward_derivative
#check KS.Flat.MorseData.change
#print axioms KS.Flat.MorseData.change
#check KS.Decay.LevelChart.square_solve
#print axioms KS.Decay.LevelChart.square_solve
#check KS.Flat.MorseData.solve
#print axioms KS.Flat.MorseData.solve
#check KS.Flat.MorseData.inverse_on_ball
#print axioms KS.Flat.MorseData.inverse_on_ball
#check KS.Flat.MorseData.log_factor
#print axioms KS.Flat.MorseData.log_factor
#check KS.Flat.classical_coordinates
#print axioms KS.Flat.classical_coordinates
#check KS.Decay.log_det_derivative
#print axioms KS.Decay.log_det_derivative
#check KS.Decay.PencilRegular.trace_log
#print axioms KS.Decay.PencilRegular.trace_log
#check KS.Decay.LogBounds.log
#print axioms KS.Decay.LogBounds.log
#check KS.Decay.LogBounds.difference
#print axioms KS.Decay.LogBounds.difference
#check KS.Decay.LogBounds.diagonal_local
#print axioms KS.Decay.LogBounds.diagonal_local
#check KS.Flat.MorseParameters.Valid.trace_log
#print axioms KS.Flat.MorseParameters.Valid.trace_log
#check KS.Flat.MorseParameters.Valid.entry_bound
#print axioms KS.Flat.MorseParameters.Valid.entry_bound
#check KS.Flat.MorseCoordinates.gaussian
#print axioms KS.Flat.MorseCoordinates.gaussian
#check KS.Decay.OrthogonalSplit.fraction
#print axioms KS.Decay.OrthogonalSplit.fraction
#check KS.Decay.SplitLaw.event
#print axioms KS.Decay.SplitLaw.event
#check KS.Flat.MorseCoordinates.overlap
#print axioms KS.Flat.MorseCoordinates.overlap
#check KS.Flat.MorseData.represents
#print axioms KS.Flat.MorseData.represents
#check KS.Cube.selected_split
#print axioms KS.Cube.selected_split
#check KS.Cube.selected_mass
#print axioms KS.Cube.selected_mass
#check KS.Flat.Radii.outer_bound
#print axioms KS.Flat.Radii.outer_bound
#check KS.Flat.background_change
#print axioms KS.Flat.background_change
#check KS.Flat.slice_bounds
#print axioms KS.Flat.slice_bounds
#check KS.Flat.SliceBounds.transfer
#print axioms KS.Flat.SliceBounds.transfer
#check KS.Flat.SliceBounds.inside
#print axioms KS.Flat.SliceBounds.inside
#check KS.Flat.SliceBounds.coarse_margin
#print axioms KS.Flat.SliceBounds.coarse_margin
#check KS.Flat.SliceBounds.inner
#print axioms KS.Flat.SliceBounds.inner
#check KS.Flat.Radii.density_mass
#print axioms KS.Flat.Radii.density_mass
#check KS.Flat.SliceBounds.represents
#print axioms KS.Flat.SliceBounds.represents
#check KS.Flat.slice_exponent
#print axioms KS.Flat.slice_exponent
#check KS.Flat.SliceBounds.density_eq
#print axioms KS.Flat.SliceBounds.density_eq
#check KS.Flat.SliceBounds.represents_of_residual
#print axioms KS.Flat.SliceBounds.represents_of_residual
#check KS.Cube.treeWeight_pos
#print axioms KS.Cube.treeWeight_pos
#check KS.Flat.trial_card
#print axioms KS.Flat.trial_card
#check KS.Tile.sliceMass_eq
#print axioms KS.Tile.sliceMass_eq
#check KS.Tile.slice_represents
#print axioms KS.Tile.slice_represents
#check KS.Flat.rooted_by_power
#print axioms KS.Flat.rooted_by_power
#check KS.Flat.rooted_remainder
#print axioms KS.Flat.rooted_remainder
#check KS.Trial.ColorInvariant.action
#print axioms KS.Trial.ColorInvariant.action
#check KS.Trial.ColorInvariant.log_tree
#print axioms KS.Trial.ColorInvariant.log_tree
#check KS.Flat.Radii.classical_polynomial
#print axioms KS.Flat.Radii.classical_polynomial
#check KS.Flat.trim.bound
#print axioms KS.Flat.trim.bound
#check KS.Flat.trim_bounds
#print axioms KS.Flat.trim_bounds
#check KS.Flat.TrimBounds.exact
#print axioms KS.Flat.TrimBounds.exact
#check KS.Flat.TrimBounds.derivative
#print axioms KS.Flat.TrimBounds.derivative
#check KS.Flat.TrimBounds.global_smooth
#print axioms KS.Flat.TrimBounds.global_smooth
#check KS.Tile.chordScale_eq
#print axioms KS.Tile.chordScale_eq
#check KS.Tile.common_shell
#print axioms KS.Tile.common_shell
#check KS.Flat.InteriorMinimum.stationaryPoint_eq
#print axioms KS.Flat.InteriorMinimum.stationaryPoint_eq
#check KS.Tile.ShellChart.center_valid
#print axioms KS.Tile.ShellChart.center_valid
#check KS.Tile.ShellChart.step_shell
#print axioms KS.Tile.ShellChart.step_shell
#check KS.Tile.StepEstimates.expansion
#print axioms KS.Tile.StepEstimates.expansion
#check KS.PhysicalParameters.concrete_trace
#print axioms KS.PhysicalParameters.concrete_trace
#check KS.Flat.CoordinateBound.rows
#print axioms KS.Flat.CoordinateBound.rows
#check KS.Flat.PairBound.coordinates
#print axioms KS.Flat.PairBound.coordinates
#check KS.Flat.shell_rows
#print axioms KS.Flat.shell_rows
#check KS.Tile.ShellChart.bounded_of_pairs
#print axioms KS.Tile.ShellChart.bounded_of_pairs
#check KS.Flat.HardChart.site_card
#print axioms KS.Flat.HardChart.site_card
#check KS.Flat.gram_log_bounds
#print axioms KS.Flat.gram_log_bounds
#check KS.Flat.hard_weight_bound
#print axioms KS.Flat.hard_weight_bound
#check KS.Tile.SliceRadii.haar_bound
#print axioms KS.Tile.SliceRadii.haar_bound
#check KS.Tile.ShellChart.uniform_values
#print axioms KS.Tile.ShellChart.uniform_values
#check KS.Tile.ShellChart.uniform_of_pairs
#print axioms KS.Tile.ShellChart.uniform_of_pairs
#check KS.Flat.coordinate_interpolate
#print axioms KS.Flat.coordinate_interpolate
#check KS.Flat.coordinate_swap
#print axioms KS.Flat.coordinate_swap
#check KS.Flat.Anchored.iterate
#print axioms KS.Flat.Anchored.iterate
#check KS.Flat.pair_of_roots
#print axioms KS.Flat.pair_of_roots
#check KS.Flat.TrimBounds.global_sum
#print axioms KS.Flat.TrimBounds.global_sum
#check KS.Tile.ShellChart.tilt_eq
#print axioms KS.Tile.ShellChart.tilt_eq
#check KS.Tile.ShellChart.uniform_of_roots
#print axioms KS.Tile.ShellChart.uniform_of_roots
#check KS.Flat.trimBox_rows
#print axioms KS.Flat.trimBox_rows
#check KS.Flat.TrimBounds.input_rows
#print axioms KS.Flat.TrimBounds.input_rows
#check KS.Flat.TrimBounds.free_smooth
#print axioms KS.Flat.TrimBounds.free_smooth
#check KS.Flat.TrimBounds.free_rows
#print axioms KS.Flat.TrimBounds.free_rows
#check KS.Flat.TrimBounds.link_decay
#print axioms KS.Flat.TrimBounds.link_decay
#check KS.Flat.first_chain
#print axioms KS.Flat.first_chain
#check KS.Tile.ShellChart.uniform_free
#print axioms KS.Tile.ShellChart.uniform_free
#check KS.Tile.ShellChart.uniform_input
#print axioms KS.Tile.ShellChart.uniform_input
#check KS.Tile.ShellChart.inherited_first
#print axioms KS.Tile.ShellChart.inherited_first
#check KS.Tile.ShellChart.haar_first
#print axioms KS.Tile.ShellChart.haar_first
#check KS.Smooth.AtBound.comp
#print axioms KS.Smooth.AtBound.comp
#check KS.Smooth.AtBound.succ
#print axioms KS.Smooth.AtBound.succ
#check KS.Decay.cell_profile
#print axioms KS.Decay.cell_profile
#check KS.Decay.MatrixJet.mul
#print axioms KS.Decay.MatrixJet.mul
#check KS.Decay.MatrixJet.inverse
#print axioms KS.Decay.MatrixJet.inverse
#check KS.Decay.MatrixJet.implicit_bound
#print axioms KS.Decay.MatrixJet.implicit_bound
#check KS.Tile.adequate_chart
#print axioms KS.Tile.adequate_chart
#check KS.Tile.ShellChart.solution_bound
#print axioms KS.Tile.ShellChart.solution_bound
#check KS.Tile.ShellChart.solution_jet
#print axioms KS.Tile.ShellChart.solution_jet
#check KS.Tile.ShellChart.normal_jet
#print axioms KS.Tile.ShellChart.normal_jet
#check KS.Flat.free_jet
#print axioms KS.Flat.free_jet
#check KS.Flat.hessian_pullback_jet
#print axioms KS.Flat.hessian_pullback_jet
#check KS.Tile.ShellChart.energy_jet
#print axioms KS.Tile.ShellChart.energy_jet
#check KS.Tile.ShellChart.average_jet
#print axioms KS.Tile.ShellChart.average_jet
#check KS.Smooth.AtBound.mul_gain
#print axioms KS.Smooth.AtBound.mul_gain
#check KS.Decay.RootControl.step_jet
#print axioms KS.Decay.RootControl.step_jet
#check KS.Tile.ShellChart.root_jet
#print axioms KS.Tile.ShellChart.root_jet
#check KS.Tile.ShellChart.forward_bound
#print axioms KS.Tile.ShellChart.forward_bound
#check KS.Smooth.interior_jet
#print axioms KS.Smooth.interior_jet
#check KS.Tile.ShellChart.jacobian_jet
#print axioms KS.Tile.ShellChart.jacobian_jet
#check KS.Tile.ShellChart.backward_bound
#print axioms KS.Tile.ShellChart.backward_bound
#check KS.Tile.ShellChart.input_bound
#print axioms KS.Tile.ShellChart.input_bound
#check KS.Tile.ShellChart.free_bound
#print axioms KS.Tile.ShellChart.free_bound
#check KS.Tile.ShellChart.inherited_control
#print axioms KS.Tile.ShellChart.inherited_control
#check KS.Tile.ShellChart.haar_control
#print axioms KS.Tile.ShellChart.haar_control
#check KS.Tile.ShellChart.uniform_of_diagonal
#print axioms KS.Tile.ShellChart.uniform_of_diagonal
#check KS.Smooth.OnFiber.mean_bound
#print axioms KS.Smooth.OnFiber.mean_bound
#check KS.Decay.MatrixJet.log
#print axioms KS.Decay.MatrixJet.log
#check KS.Decay.RowResponse.log
#print axioms KS.Decay.RowResponse.log
#check KS.Tile.ShellChart.correction_control
#print axioms KS.Tile.ShellChart.correction_control
#check KS.Tile.ShellChart.morse_control
#print axioms KS.Tile.ShellChart.morse_control
#check KS.Tile.ShellChart.diagonal_control
#print axioms KS.Tile.ShellChart.diagonal_control
#check KS.Tile.ShellChart.uniform_perturbation
#print axioms KS.Tile.ShellChart.uniform_perturbation
#check KS.Tile.uniform_shell
#print axioms KS.Tile.uniform_shell
#check KS.Tile.common_perturbation
#print axioms KS.Tile.common_perturbation
#check KS.Tile.physical_perturbation
#print axioms KS.Tile.physical_perturbation
#check KS.PhysicalParameters.uniform_trace
#print axioms KS.PhysicalParameters.uniform_trace
#check KS.Tile.preliminary_margin
#print axioms KS.Tile.preliminary_margin
#check KS.Tile.repeated_margin
#print axioms KS.Tile.repeated_margin
#check KS.PhysicalParameters.grouped_trace
#print axioms KS.PhysicalParameters.grouped_trace
#check KS.Block.angular_transport
#print axioms KS.Block.angular_transport
#check KS.Flat.raw_restore
#print axioms KS.Flat.raw_restore
#check KS.Flat.curl_restore
#print axioms KS.Flat.curl_restore
#check KS.Flat.gaussLift_constraint
#print axioms KS.Flat.gaussLift_constraint
#check KS.Flat.gaussLift_curvature
#print axioms KS.Flat.gaussLift_curvature
#check KS.Flat.gaussLift_margin
#print axioms KS.Flat.gaussLift_margin
#check KS.SlabTime.signal_law
#print axioms KS.SlabTime.signal_law
#check KS.SlabTime.total_signal
#print axioms KS.SlabTime.total_signal
#check KS.SlabTime.total_mixed
#print axioms KS.SlabTime.total_mixed
#check KS.SlabTime.assigned_endpoint
#print axioms KS.SlabTime.assigned_endpoint
#check KS.SlabTime.IntegralMode.moments
#print axioms KS.SlabTime.IntegralMode.moments
#check KS.SlabTime.pinned_magnetic
#print axioms KS.SlabTime.pinned_magnetic
#check KS.SlabTime.signal_magnetic
#print axioms KS.SlabTime.signal_magnetic
#check KS.SlabTime.plane_magnetic
#print axioms KS.SlabTime.plane_magnetic
#check KS.SlabTime.assigned_spectral
#print axioms KS.SlabTime.assigned_spectral
#check KS.Modes.alias_orthogonal
#print axioms KS.Modes.alias_orthogonal
#check KS.Modes.parseval_weight
#print axioms KS.Modes.parseval_weight
#check KS.SlabTime.SlabLaw.unique
#print axioms KS.SlabTime.SlabLaw.unique
#check KS.SlabTime.normalized
#print axioms KS.SlabTime.normalized
#check KS.SlabTime.power_curl
#print axioms KS.SlabTime.power_curl
#check KS.Modes.full_expansion
#print axioms KS.Modes.full_expansion
#check KS.Modes.Expansion.micro_action
#print axioms KS.Modes.Expansion.micro_action
#check KS.Modes.micro_minimum
#print axioms KS.Modes.micro_minimum
#check KS.Modes.angular_action
#print axioms KS.Modes.angular_action
#check KS.Flat.power_down
#print axioms KS.Flat.power_down
#check KS.Flat.gaussLift_value
#print axioms KS.Flat.gaussLift_value
#check KS.Flat.gaussLift_minimum
#print axioms KS.Flat.gaussLift_minimum
#check KS.Flat.gaussLift_quad
#print axioms KS.Flat.gaussLift_quad
#check KS.Flat.gaussLift_stationary
#print axioms KS.Flat.gaussLift_stationary
#check KS.Flat.gaussLift_euler
#print axioms KS.Flat.gaussLift_euler
#check KS.Flat.gaussian_kernel_gap
#print axioms KS.Flat.gaussian_kernel_gap
#check KS.Flat.gaussLift_unique
#print axioms KS.Flat.gaussLift_unique
#check KS.Flat.gaussLift_pythagoras
#print axioms KS.Flat.gaussLift_pythagoras
#check KS.Flat.HardChart.multiplier
#print axioms KS.Flat.HardChart.multiplier
#check KS.Tile.ShellChart.equilibrium
#print axioms KS.Tile.ShellChart.equilibrium
#check KS.Flat.stationary_iff
#print axioms KS.Flat.stationary_iff
#check KS.Flat.Equilibrium.gauge
#print axioms KS.Flat.Equilibrium.gauge
#check KS.Flat.invariant_vanish
#print axioms KS.Flat.invariant_vanish
#check KS.Flat.Equilibrium.enlarge
#print axioms KS.Flat.Equilibrium.enlarge
#check KS.Flat.increment_agreement
#print axioms KS.Flat.increment_agreement
#check KS.Flat.local_gradient
#print axioms KS.Flat.local_gradient
#check KS.Flat.local_multiplier
#print axioms KS.Flat.local_multiplier
#check KS.Flat.flat_hard_error
#print axioms KS.Flat.flat_hard_error
#check KS.Flat.flat_grad_error
#print axioms KS.Flat.flat_grad_error
#check KS.Cube.recenter_force
#print axioms KS.Cube.recenter_force
#check KS.Flat.absolute_background
#print axioms KS.Flat.absolute_background
#check KS.Flat.absolute_gradient
#print axioms KS.Flat.absolute_gradient
#check KS.Flat.block_residual
#print axioms KS.Flat.block_residual
#check KS.Flat.force_residual
#print axioms KS.Flat.force_residual
#check KS.Flat.MatchAt.transpose
#print axioms KS.Flat.MatchAt.transpose
#check KS.Decay.euler_error
#print axioms KS.Decay.euler_error
#check KS.Flat.uniform_euler_rows
#print axioms KS.Flat.uniform_euler_rows
#check KS.Flat.EulerRows.stability
#print axioms KS.Flat.EulerRows.stability
#check KS.Flat.patch_comparison
#print axioms KS.Flat.patch_comparison
#check KS.Flat.FaceBox.chord
#print axioms KS.Flat.FaceBox.chord
#check KS.Flat.taper_step
#print axioms KS.Flat.taper_step
#check KS.Flat.TreePatch.linear_input
#print axioms KS.Flat.TreePatch.linear_input
#check KS.Flat.tree_patch
#print axioms KS.Flat.tree_patch
#check KS.Flat.TreePatch.cutoff
#print axioms KS.Flat.TreePatch.cutoff
#check KS.Flat.patch_plaquette
#print axioms KS.Flat.patch_plaquette
#check KS.Flat.comparison_radius
#print axioms KS.Flat.comparison_radius
#check KS.Flat.interior_plaquette
#print axioms KS.Flat.interior_plaquette
#check KS.Flat.equilibrium_curvature
#print axioms KS.Flat.equilibrium_curvature
#check KS.Tile.ShellChart.minimum_curvature
#print axioms KS.Tile.ShellChart.minimum_curvature
#check KS.Tile.sufficient_group
#print axioms KS.Tile.sufficient_group
#check KS.Tile.ShellChart.curvature_gain
#print axioms KS.Tile.ShellChart.curvature_gain
#check KS.Tile.eventual_margin
#print axioms KS.Tile.eventual_margin
#check KS.Block.Schedule.sufficient
#print axioms KS.Block.Schedule.sufficient
#check KS.PhysicalParameters.localized_trace
#print axioms KS.PhysicalParameters.localized_trace
#check KS.Shell.RegularTest.ray_part
#print axioms KS.Shell.RegularTest.ray_part
#check KS.Shell.Contraction.step
#print axioms KS.Shell.Contraction.step
#check KS.Shell.PairWord.expand
#print axioms KS.Shell.PairWord.expand
#check KS.Shell.PairWord.vertex_le
#print axioms KS.Shell.PairWord.vertex_le
#check KS.Shell.Perturbation.formula
#print axioms KS.Shell.Perturbation.formula
#check KS.Shell.Perturbation.loop_formula
#print axioms KS.Shell.Perturbation.loop_formula
#check KS.Shell.loopSource_congr
#print axioms KS.Shell.loopSource_congr
#check KS.Shell.Perturbation.triangular
#print axioms KS.Shell.Perturbation.triangular
#check KS.Tile.ShellChart.minimum_sum
#print axioms KS.Tile.ShellChart.minimum_sum
#check KS.Tile.ShellChart.jacobian_sum
#print axioms KS.Tile.ShellChart.jacobian_sum
#check KS.Tile.ShellChart.root_formula
#print axioms KS.Tile.ShellChart.root_formula
#check KS.Tile.ShellChart.uniform_formula
#print axioms KS.Tile.ShellChart.uniform_formula
#check KS.Tile.physical_formula
#print axioms KS.Tile.physical_formula
#check KS.Tile.physical_local_step
#print axioms KS.Tile.physical_local_step
#check KS.Shell.SpatialJet.shift
#print axioms KS.Shell.SpatialJet.shift
#check KS.Shell.Contraction.next
#print axioms KS.Shell.Contraction.next
#check KS.Shell.PairWord.estimate
#print axioms KS.Shell.PairWord.estimate
#check KS.Shell.weighted_source
#print axioms KS.Shell.weighted_source
#check KS.Shell.source_tail
#print axioms KS.Shell.source_tail
#check KS.Tile.ShellChart.pair_control
#print axioms KS.Tile.ShellChart.pair_control
#check KS.Tile.ShellChart.vertex_control
#print axioms KS.Tile.ShellChart.vertex_control
#check KS.Tile.ShellChart.pair_tail
#print axioms KS.Tile.ShellChart.pair_tail
#check KS.Shell.PairWord.contribution_match
#print axioms KS.Shell.PairWord.contribution_match
#check KS.Shell.near_comparison
#print axioms KS.Shell.near_comparison
#check KS.Shell.source_comparison
#print axioms KS.Shell.source_comparison
#check KS.Shell.TensorMatch.vertex
#print axioms KS.Shell.TensorMatch.vertex
#check KS.Flat.ScalarMatch.all
#print axioms KS.Flat.ScalarMatch.all
#check KS.Flat.coordinate_root_compare
#print axioms KS.Flat.coordinate_root_compare
#check KS.Tile.ShellChart.matched_tensors
#print axioms KS.Tile.ShellChart.matched_tensors
#check KS.Tile.ShellChart.pair_comparison
#print axioms KS.Tile.ShellChart.pair_comparison
#check KS.Tile.ShellChart.output_comparison
#print axioms KS.Tile.ShellChart.output_comparison
#check KS.Tile.Box.copyFine_parts
#print axioms KS.Tile.Box.copyFine_parts
#check KS.Tile.Box.alignment_centered
#print axioms KS.Tile.Box.alignment_centered
#check KS.Tile.Box.alignment_rel
#print axioms KS.Tile.Box.alignment_rel
#check KS.Tile.Box.paired_trim
#print axioms KS.Tile.Box.paired_trim
#check KS.Tile.Box.paired_support
#print axioms KS.Tile.Box.paired_support
#check KS.Decay.Transfers.inverse
#print axioms KS.Decay.Transfers.inverse
#check KS.Decay.Transfers.log
#print axioms KS.Decay.Transfers.log
#check KS.Decay.BoxMap.deep_rows
#print axioms KS.Decay.BoxMap.deep_rows
#check KS.Tile.Box.Agrees.constraint
#print axioms KS.Tile.Box.Agrees.constraint
#check KS.Tile.Box.Agrees.transfer
#print axioms KS.Tile.Box.Agrees.transfer
#check KS.Tile.ShellChart.gram_comparison
#print axioms KS.Tile.ShellChart.gram_comparison
#check KS.Tile.Box.Agrees.section_transfer
#print axioms KS.Tile.Box.Agrees.section_transfer
#check KS.Tile.Box.Agrees.kernel_transfer
#print axioms KS.Tile.Box.Agrees.kernel_transfer
#check KS.Decay.LevelChart.interior
#print axioms KS.Decay.LevelChart.interior
#check KS.Tile.Box.Agrees.solve
#print axioms KS.Tile.Box.Agrees.solve
#check KS.Tile.ShellChart.solution_transfer
#print axioms KS.Tile.ShellChart.solution_transfer
#check KS.Tile.Box.Agrees.truncate
#print axioms KS.Tile.Box.Agrees.truncate
#check KS.Tile.Box.Agrees.partial
#print axioms KS.Tile.Box.Agrees.partial
#check KS.Decay.BoxMap.decay_sum
#print axioms KS.Decay.BoxMap.decay_sum
#check KS.Tile.Box.free_transfer
#print axioms KS.Tile.Box.free_transfer
#check KS.Tile.Box.rooted_transfer
#print axioms KS.Tile.Box.rooted_transfer
#check KS.Decay.InteriorError.jacobian
#print axioms KS.Decay.InteriorError.jacobian
#check KS.Tile.Box.hard_control
#print axioms KS.Tile.Box.hard_control
#check KS.Tile.Box.HardControl.tangent
#print axioms KS.Tile.Box.HardControl.tangent
#check KS.Tile.Box.HardControl.logarithm
#print axioms KS.Tile.Box.HardControl.logarithm
#check KS.Tile.ShellChart.gradient_transfer
#print axioms KS.Tile.ShellChart.gradient_transfer
#check KS.Flat.MorseCoordinates.gradient
#print axioms KS.Flat.MorseCoordinates.gradient
#check KS.Tile.ShellChart.displacement_from_gradient
#print axioms KS.Tile.ShellChart.displacement_from_gradient
#check KS.Tile.ShellChart.center_transfer
#print axioms KS.Tile.ShellChart.center_transfer
#check KS.Tile.ShellChart.classical_comparison
#print axioms KS.Tile.ShellChart.classical_comparison
#check KS.Tile.ShellChart.classical_output
#print axioms KS.Tile.ShellChart.classical_output
#check KS.Decay.BoxMap.derivative
#print axioms KS.Decay.BoxMap.derivative
#check KS.Tile.ShellChart.hessian_transfer
#print axioms KS.Tile.ShellChart.hessian_transfer
#check KS.Tile.ShellChart.average_transfer
#print axioms KS.Tile.ShellChart.average_transfer
#check KS.Decay.Mixed.square_transfer
#print axioms KS.Decay.Mixed.square_transfer
#check KS.Flat.mixed_control
#print axioms KS.Flat.mixed_control
#check KS.Tile.ShellChart.forward_transfer
#print axioms KS.Tile.ShellChart.forward_transfer
#check KS.Tile.ShellChart.backward_transfer
#print axioms KS.Tile.ShellChart.backward_transfer
#check KS.Tile.ShellChart.jacobian_transfer
#print axioms KS.Tile.ShellChart.jacobian_transfer
#check KS.Tile.ShellChart.morse_comparison
#print axioms KS.Tile.ShellChart.morse_comparison
#check KS.Tile.ShellChart.input_transfer
#print axioms KS.Tile.ShellChart.input_transfer
#check KS.Tile.ShellChart.haar_transfer
#print axioms KS.Tile.ShellChart.haar_transfer
#check KS.Tile.ShellChart.correction_transfer
#print axioms KS.Tile.ShellChart.correction_transfer
#check KS.Tile.ShellChart.term_transfer
#print axioms KS.Tile.ShellChart.term_transfer
#check KS.Tile.ShellChart.matched_data
#print axioms KS.Tile.ShellChart.matched_data
#check KS.Tile.ShellChart.output_locality
#print axioms KS.Tile.ShellChart.output_locality
#check KS.Decay.Rotation.partial_trace
#print axioms KS.Decay.Rotation.partial_trace
#check KS.Decay.Rotation.color_preserves
#print axioms KS.Decay.Rotation.color_preserves
#check KS.Shell.rotate_act
#print axioms KS.Shell.rotate_act
#check KS.Shell.PairWord.rotate_batch
#print axioms KS.Shell.PairWord.rotate_batch
#check KS.Shell.loopSource_rotate
#print axioms KS.Shell.loopSource_rotate
#check KS.Decay.Rotation.Carries.projection
#print axioms KS.Decay.Rotation.Carries.projection
#check KS.Tile.ShellChart.FrameComparison.solution
#print axioms KS.Tile.ShellChart.FrameComparison.solution
#check KS.Tile.ShellChart.FrameComparison.center_eq
#print axioms KS.Tile.ShellChart.FrameComparison.center_eq
#check KS.Decay.Rotation.Carries.log
#print axioms KS.Decay.Rotation.Carries.log
#check KS.Decay.Rotation.Carries.root
#print axioms KS.Decay.Rotation.Carries.root
#check KS.Tile.ShellChart.FrameComparison.inverse
#print axioms KS.Tile.ShellChart.FrameComparison.inverse
#check KS.Cube.haar_spin
#print axioms KS.Cube.haar_spin
#check KS.Tile.ShellChart.FrameComparison.potentials
#print axioms KS.Tile.ShellChart.FrameComparison.potentials
#check KS.Tile.ShellChart.FrameComparison.site_jacobian
#print axioms KS.Tile.ShellChart.FrameComparison.site_jacobian
#check KS.Tile.ShellChart.output_gauge
#print axioms KS.Tile.ShellChart.output_gauge
#check KS.Tile.ShellChart.gauge_locality
#print axioms KS.Tile.ShellChart.gauge_locality
#check KS.Tile.Box.periodic_read
#print axioms KS.Tile.Box.periodic_read
#check KS.Tile.Box.frame_read
#print axioms KS.Tile.Box.frame_read
#check KS.Tile.Box.tree_small
#print axioms KS.Tile.Box.tree_small
#check KS.Tile.ShellChart.cover_control
#print axioms KS.Tile.ShellChart.cover_control
#check KS.Tile.ShellChart.CoverControl.limit
#print axioms KS.Tile.ShellChart.CoverControl.limit
#check KS.Tile.ShellChart.CoverControl.locality
#print axioms KS.Tile.ShellChart.CoverControl.locality
#check KS.Tile.ShellChart.CoverControl.color
#print axioms KS.Tile.ShellChart.CoverControl.color
#check KS.Tile.ShellChart.CoverControl.tree_compare
#print axioms KS.Tile.ShellChart.CoverControl.tree_compare
#check KS.Tile.logBox_fits
#print axioms KS.Tile.logBox_fits
#check KS.Tile.ShellChart.CoverControl.physical_ray
#print axioms KS.Tile.ShellChart.CoverControl.physical_ray
#check KS.Axial.near_form
#print axioms KS.Axial.near_form
#check KS.Axial.no_fixed_field
#print axioms KS.Axial.no_fixed_field
#check KS.Tile.ShellChart.CoverControl.first_zero
#print axioms KS.Tile.ShellChart.CoverControl.first_zero
#check KS.Trial.radial_coefficient
#print axioms KS.Trial.radial_coefficient
#check KS.Tile.ShellChart.BackgroundBounds.segment_coefficient
#print axioms KS.Tile.ShellChart.BackgroundBounds.segment_coefficient
#check KS.Tile.ShellChart.BackgroundBounds.localized
#print axioms KS.Tile.ShellChart.BackgroundBounds.localized
#check KS.Tile.assigned_steps
#print axioms KS.Tile.assigned_steps
#check KS.PhysicalParameters.assigned_trace
#print axioms KS.PhysicalParameters.assigned_trace
#check KS.Block.Schedule.quadratic_at
#print axioms KS.Block.Schedule.quadratic_at
#check KS.Tile.ShellChart.sum_slope
#print axioms KS.Tile.ShellChart.sum_slope
#check KS.Tile.ShellChart.compensated_zero
#print axioms KS.Tile.ShellChart.compensated_zero
#check KS.Tile.ShellChart.compensated_succ
#print axioms KS.Tile.ShellChart.compensated_succ
#check KS.Tile.ShellChart.stationary_gauge
#print axioms KS.Tile.ShellChart.stationary_gauge
#check KS.Tile.ShellChart.slope_transfer
#print axioms KS.Tile.ShellChart.slope_transfer
#check KS.Tile.ShellChart.compensation_locality
#print axioms KS.Tile.ShellChart.compensation_locality
#check KS.Tile.ShellChart.stationary_control
#print axioms KS.Tile.ShellChart.stationary_control
#check KS.Tile.ShellChart.matches_of_stationary
#print axioms KS.Tile.ShellChart.matches_of_stationary
#check KS.Smooth.AtBound.series
#print axioms KS.Smooth.AtBound.series
#check KS.Smooth.interior_limit
#print axioms KS.Smooth.interior_limit
#check KS.Tile.ShellChart.CoverControl.convergence
#print axioms KS.Tile.ShellChart.CoverControl.convergence
#check KS.Tile.ShellChart.CoverControl.background_bounds
#print axioms KS.Tile.ShellChart.CoverControl.background_bounds
#check KS.Tile.ShellChart.CoverControl.derivative_limit
#print axioms KS.Tile.ShellChart.CoverControl.derivative_limit
#check KS.Tile.ShellChart.CoverControl.periodic_iff
#print axioms KS.Tile.ShellChart.CoverControl.periodic_iff
#check KS.Tile.ShellChart.stationary_tensors
#print axioms KS.Tile.ShellChart.stationary_tensors
#check KS.Smooth.AtBound.apply_vanishing
#print axioms KS.Smooth.AtBound.apply_vanishing
#check KS.Smooth.implicit_bound
#print axioms KS.Smooth.implicit_bound
#check KS.Smooth.selected_bound
#print axioms KS.Smooth.selected_bound
#check KS.Smooth.vertical_hessian
#print axioms KS.Smooth.vertical_hessian
#check KS.Smooth.minimum_bound
#print axioms KS.Smooth.minimum_bound
#check KS.Tile.ShellChart.parameter_center
#print axioms KS.Tile.ShellChart.parameter_center
#check KS.Tile.ShellChart.cube_center_bound
#print axioms KS.Tile.ShellChart.cube_center_bound
#check KS.Tile.ShellChart.center_of_sites
#print axioms KS.Tile.ShellChart.center_of_sites
#check KS.Tile.ShellChart.cube_variation
#print axioms KS.Tile.ShellChart.cube_variation
#check KS.Tile.ShellChart.compensated_bound
#print axioms KS.Tile.ShellChart.compensated_bound
#check KS.Tile.ShellChart.classical_on_cubes
#print axioms KS.Tile.ShellChart.classical_on_cubes
#check KS.Decay.parameter_level_solution
#print axioms KS.Decay.parameter_level_solution
#check KS.Decay.parameter_level
#print axioms KS.Decay.parameter_level
#check KS.Tile.ShellChart.absolute_bound
#print axioms KS.Tile.ShellChart.absolute_bound
#check KS.Tile.ShellChart.joint_hard
#print axioms KS.Tile.ShellChart.joint_hard
#check KS.Tile.ShellChart.joint_root
#print axioms KS.Tile.ShellChart.joint_root
#check KS.Tile.ShellChart.base_bound
#print axioms KS.Tile.ShellChart.base_bound
#check KS.Smooth.EntryBound.inverse
#print axioms KS.Smooth.EntryBound.inverse
#check KS.Tile.ShellChart.splitting_bounds
#print axioms KS.Tile.ShellChart.splitting_bounds
#check KS.Tile.ShellChart.penalty_bound
#print axioms KS.Tile.ShellChart.penalty_bound
#check KS.Tile.ShellChart.solve_chart
#print axioms KS.Tile.ShellChart.solve_chart
#check KS.Tile.ShellChart.equation_bound
#print axioms KS.Tile.ShellChart.equation_bound
#check KS.Tile.ShellChart.solve_bound
#print axioms KS.Tile.ShellChart.solve_bound
#check KS.Tile.ShellChart.cube_energy
#print axioms KS.Tile.ShellChart.cube_energy
#check KS.Tile.ShellChart.joint_classical
#print axioms KS.Tile.ShellChart.joint_classical
#check KS.Tile.ShellChart.center_derivatives
#print axioms KS.Tile.ShellChart.center_derivatives
#check KS.Tile.ShellChart.classical_derivatives
#print axioms KS.Tile.ShellChart.classical_derivatives
#check KS.Smooth.OnFiber.bounded_near
#print axioms KS.Smooth.OnFiber.bounded_near
#check KS.Smooth.EntryBound.logarithm
#print axioms KS.Smooth.EntryBound.logarithm
#check KS.Smooth.EntryBound.squareRoot
#print axioms KS.Smooth.EntryBound.squareRoot
#check KS.Smooth.centered_bound
#print axioms KS.Smooth.centered_bound
#check KS.Tile.ShellChart.average_derivatives
#print axioms KS.Tile.ShellChart.average_derivatives
#check KS.Tile.ShellChart.root_derivatives
#print axioms KS.Tile.ShellChart.root_derivatives
#check KS.Tile.ShellChart.forward_derivatives
#print axioms KS.Tile.ShellChart.forward_derivatives
#check KS.Tile.ShellChart.jacobian_derivatives
#print axioms KS.Tile.ShellChart.jacobian_derivatives
#check KS.Tile.ShellChart.shift_derivatives
#print axioms KS.Tile.ShellChart.shift_derivatives
#check KS.Tile.ShellChart.argument_graph
#print axioms KS.Tile.ShellChart.argument_graph
#check KS.Tile.ShellChart.free_graph
#print axioms KS.Tile.ShellChart.free_graph
#check KS.Tile.ShellChart.morse_log_derivatives
#print axioms KS.Tile.ShellChart.morse_log_derivatives
#check KS.Tile.ShellChart.correction_derivatives
#print axioms KS.Tile.ShellChart.correction_derivatives
#check KS.Tile.ShellChart.gram_root_derivatives
#print axioms KS.Tile.ShellChart.gram_root_derivatives
#check KS.Tile.ShellChart.term_derivatives
#print axioms KS.Tile.ShellChart.term_derivatives
#check KS.Tile.ShellChart.tilt_derivatives
#print axioms KS.Tile.ShellChart.tilt_derivatives
#check KS.Tile.ShellChart.origin_derivatives
#print axioms KS.Tile.ShellChart.origin_derivatives
#check KS.Shell.ray_bound
#print axioms KS.Shell.ray_bound
#check KS.Shell.word_bound
#print axioms KS.Shell.word_bound
#check KS.Shell.loop_parameter_bound
#print axioms KS.Shell.loop_parameter_bound
#check KS.Tile.ShellChart.source_derivatives
#print axioms KS.Tile.ShellChart.source_derivatives
#check KS.Tile.ShellChart.positive_derivatives
#print axioms KS.Tile.ShellChart.positive_derivatives
#check KS.Tile.ShellChart.periodic_derivatives
#print axioms KS.Tile.ShellChart.periodic_derivatives
#check KS.Tile.ShellChart.background_estimate
#print axioms KS.Tile.ShellChart.background_estimate
#check KS.Tile.ShellChart.stationary_iff
#print axioms KS.Tile.ShellChart.stationary_iff
#check KS.Tile.ShellChart.matches_of_periodic
#print axioms KS.Tile.ShellChart.matches_of_periodic
#check KS.PhysicalParameters.periodic_trace
#print axioms KS.PhysicalParameters.periodic_trace
#check KS.Tile.ShellChart.CoverControl.leg_decay
#print axioms KS.Tile.ShellChart.CoverControl.leg_decay
#check KS.Axial.ProbeDecay.mass
#print axioms KS.Axial.ProbeDecay.mass
#check KS.Axial.ProbeDecay.evaluate
#print axioms KS.Axial.ProbeDecay.evaluate
#check KS.Tile.ShellChart.Assignment.TaylorDecay.represents
#print axioms KS.Tile.ShellChart.Assignment.TaylorDecay.represents
#check KS.Tile.ShellChart.CoverControl.represents_color
#print axioms KS.Tile.ShellChart.CoverControl.represents_color
#check KS.Tile.ShellChart.stationary_output
#print axioms KS.Tile.ShellChart.stationary_output
#check KS.Axial.Canonical.same
#print axioms KS.Axial.Canonical.same
#check KS.Rooted.SameTensor.density
#print axioms KS.Rooted.SameTensor.density
#check KS.Block.Schedule.reweight_diagonal
#print axioms KS.Block.Schedule.reweight_diagonal
#check KS.Block.orbit_iff
#print axioms KS.Block.orbit_iff
#check KS.Block.Schedule.axial_gaussian
#print axioms KS.Block.Schedule.axial_gaussian
#check KS.Block.AxialOrbit.change
#print axioms KS.Block.AxialOrbit.change
#check KS.Block.Interaction.change_density
#print axioms KS.Block.Interaction.change_density
#check KS.Block.Schedule.make_room
#print axioms KS.Block.Schedule.make_room
#check KS.Block.Schedule.Allows.quadratic_rate
#print axioms KS.Block.Schedule.Allows.quadratic_rate
#check KS.Block.Schedule.Allows.diagonal_rate
#print axioms KS.Block.Schedule.Allows.diagonal_rate
#check KS.Block.MeshRate.solution
#print axioms KS.Block.MeshRate.solution
#check KS.Block.Schedule.solve_unique
#print axioms KS.Block.Schedule.solve_unique
#check KS.Block.Schedule.solve_canonical
#print axioms KS.Block.Schedule.solve_canonical
#check KS.Block.Schedule.solve_change
#print axioms KS.Block.Schedule.solve_change
#check KS.Smooth.Subexponential.choose_period
#print axioms KS.Smooth.Subexponential.choose_period
#check KS.Tile.ShellChart.CoverControl.cubic_error
#print axioms KS.Tile.ShellChart.CoverControl.cubic_error
#check KS.Tile.ShellChart.CoverControl.normalized_rate
#print axioms KS.Tile.ShellChart.CoverControl.normalized_rate
#check KS.Tile.ShellChart.CoverControl.extracted_rate
#print axioms KS.Tile.ShellChart.CoverControl.extracted_rate
#check KS.Smooth.first_fraction
#print axioms KS.Smooth.first_fraction
#check KS.Smooth.higher_rate
#print axioms KS.Smooth.higher_rate
#check KS.Block.cubic_comparison
#print axioms KS.Block.cubic_comparison
#check KS.Tile.ShellChart.Assignment.ValueRate.derivative
#print axioms KS.Tile.ShellChart.Assignment.ValueRate.derivative
#check KS.Tile.ShellChart.stationary_rate
#print axioms KS.Tile.ShellChart.stationary_rate
#check KS.Tile.ShellChart.stationary_origin
#print axioms KS.Tile.ShellChart.stationary_origin
#check KS.Block.Interaction.ComparedAt.normalized
#print axioms KS.Block.Interaction.ComparedAt.normalized
#check KS.Tile.ShellChart.site_comparison
#print axioms KS.Tile.ShellChart.site_comparison
#check KS.Tile.ShellChart.energy_comparison
#print axioms KS.Tile.ShellChart.energy_comparison
#check KS.Tile.ShellChart.center_comparison
#print axioms KS.Tile.ShellChart.center_comparison
#check KS.Block.Schedule.Allows.quadratic_compared
#print axioms KS.Block.Schedule.Allows.quadratic_compared
#check KS.Tile.ShellChart.centered_site_comparison
#print axioms KS.Tile.ShellChart.centered_site_comparison
#check KS.Tile.ShellChart.slope_comparison
#print axioms KS.Tile.ShellChart.slope_comparison
#check KS.Tile.ShellChart.classical_rate
#print axioms KS.Tile.ShellChart.classical_rate
#check KS.Tile.ShellChart.classical_array_rate
#print axioms KS.Tile.ShellChart.classical_array_rate
#check KS.Tile.ShellChart.shifted_hessian
#print axioms KS.Tile.ShellChart.shifted_hessian
#check KS.Tile.ShellChart.average_comparison
#print axioms KS.Tile.ShellChart.average_comparison
#check KS.Tile.ShellChart.root_comparison
#print axioms KS.Tile.ShellChart.root_comparison
#check KS.Tile.ShellChart.forward_comparison
#print axioms KS.Tile.ShellChart.forward_comparison
#check KS.Tile.ShellChart.shift_comparison
#print axioms KS.Tile.ShellChart.shift_comparison
#check KS.Tile.ShellChart.argument_comparison
#print axioms KS.Tile.ShellChart.argument_comparison
#check KS.Tile.ShellChart.free_comparison
#print axioms KS.Tile.ShellChart.free_comparison
#check KS.Tile.ShellChart.jacobian_comparison
#print axioms KS.Tile.ShellChart.jacobian_comparison
#check KS.Tile.ShellChart.log_change
#print axioms KS.Tile.ShellChart.log_change
#check KS.Tile.ShellChart.common_log
#print axioms KS.Tile.ShellChart.common_log
#check KS.Tile.ShellChart.shifted_log_comparison
#print axioms KS.Tile.ShellChart.shifted_log_comparison
#check KS.Tile.ShellChart.hard_log_comparison
#print axioms KS.Tile.ShellChart.hard_log_comparison
#check KS.Tile.ShellChart.bond_comparison
#print axioms KS.Tile.ShellChart.bond_comparison
#check KS.Tile.ShellChart.inherited_comparison
#print axioms KS.Tile.ShellChart.inherited_comparison
#check KS.Tile.ShellChart.term_comparison
#print axioms KS.Tile.ShellChart.term_comparison
#check KS.Tile.ShellChart.origin_comparison
#print axioms KS.Tile.ShellChart.origin_comparison
#check KS.Tile.ShellChart.tilt_comparison
#print axioms KS.Tile.ShellChart.tilt_comparison
#check KS.Shell.loop_change
#print axioms KS.Shell.loop_change
#check KS.Tile.ShellChart.pair_ratio_comparison
#print axioms KS.Tile.ShellChart.pair_ratio_comparison
#check KS.Tile.ShellChart.positive_rate
#print axioms KS.Tile.ShellChart.positive_rate
#check KS.Tile.ShellChart.output_array_rate
#print axioms KS.Tile.ShellChart.output_array_rate
#check KS.Tile.ShellChart.compared_output
#print axioms KS.Tile.ShellChart.compared_output
#check KS.Tile.ShellChart.charts_compared
#print axioms KS.Tile.ShellChart.charts_compared
#check KS.Block.InitialJets.start
#print axioms KS.Block.InitialJets.start
#check KS.Block.PartialOrbit.correction
#print axioms KS.Block.PartialOrbit.correction
#check KS.Block.fill_realization
#print axioms KS.Block.fill_realization
#check KS.Block.preserve_matched
#print axioms KS.Block.preserve_matched
#check KS.Block.fill_matched
#print axioms KS.Block.fill_matched
#check KS.Block.Interaction.Matched.color
#print axioms KS.Block.Interaction.Matched.color
#check KS.Block.PartialOrbit.advance
#print axioms KS.Block.PartialOrbit.advance
#check KS.Block.InitialJets.reach
#print axioms KS.Block.InitialJets.reach
#check KS.Block.MatchedOrbit.periodic
#print axioms KS.Block.MatchedOrbit.periodic
#check KS.Block.InitialJets.construct
#print axioms KS.Block.InitialJets.construct
#check KS.Flat.gaussLift_smul
#print axioms KS.Flat.gaussLift_smul
#check KS.Tile.ShellChart.linear_equilibrium
#print axioms KS.Tile.ShellChart.linear_equilibrium
#check KS.Tile.ShellChart.minimum_derivative
#print axioms KS.Tile.ShellChart.minimum_derivative
#check KS.Flat.weightedColors_derivative
#print axioms KS.Flat.weightedColors_derivative
#check KS.Flat.density_tangent
#print axioms KS.Flat.density_tangent
#check KS.Smooth.leading_difference
#print axioms KS.Smooth.leading_difference
#check KS.Tile.ShellChart.density_limit
#print axioms KS.Tile.ShellChart.density_limit
#check KS.Tile.ShellChart.higher_limit
#print axioms KS.Tile.ShellChart.higher_limit
#check KS.Smooth.polynomial_dir
#print axioms KS.Smooth.polynomial_dir
#check KS.Smooth.Vanishes.corrected
#print axioms KS.Smooth.Vanishes.corrected
#check KS.Tile.ShellChart.solve_germ
#print axioms KS.Tile.ShellChart.solve_germ
#check KS.Tile.ShellChart.density_order
#print axioms KS.Tile.ShellChart.density_order
#check KS.Tile.ShellChart.site_gradient_difference
#print axioms KS.Tile.ShellChart.site_gradient_difference
#check KS.Tile.ShellChart.center_difference
#print axioms KS.Tile.ShellChart.center_difference
#check KS.Tile.ShellChart.same_center
#print axioms KS.Tile.ShellChart.same_center
#check KS.Tile.ShellChart.corrected_difference
#print axioms KS.Tile.ShellChart.corrected_difference
#check KS.Tile.ShellChart.layer_limit
#print axioms KS.Tile.ShellChart.layer_limit
#check KS.Tile.ShellChart.gaussian_test
#print axioms KS.Tile.ShellChart.gaussian_test
#check KS.Tile.ShellChart.classical_test
#print axioms KS.Tile.ShellChart.classical_test
#check KS.Tile.ShellChart.cube_test_limit
#print axioms KS.Tile.ShellChart.cube_test_limit
#check KS.Cube.LinkBox.scale_eq
#print axioms KS.Cube.LinkBox.scale_eq
#check KS.Tile.ShellChart.SameSlice.inputs
#print axioms KS.Tile.ShellChart.SameSlice.inputs
#check KS.Tile.ShellChart.SameSlice.fluctuations
#print axioms KS.Tile.ShellChart.SameSlice.fluctuations
#check KS.Tile.ShellChart.cube_response
#print axioms KS.Tile.ShellChart.cube_response
#check KS.Block.GaussianTangent.law
#print axioms KS.Block.GaussianTangent.law
#check KS.Block.TransportTangent.law
#print axioms KS.Block.TransportTangent.law
#check KS.Block.InitialJets.construct_of_tangents
#print axioms KS.Block.InitialJets.construct_of_tangents
#check KS.Tile.ShellChart.probe_limit
#print axioms KS.Tile.ShellChart.probe_limit
#check KS.Tile.ShellChart.collect_children
#print axioms KS.Tile.ShellChart.collect_children
#check KS.Tile.ShellChart.child_evaluation
#print axioms KS.Tile.ShellChart.child_evaluation
#check KS.Tile.ShellChart.transport_limit
#print axioms KS.Tile.ShellChart.transport_limit
#check KS.Block.physical_response
#print axioms KS.Block.physical_response
#check KS.Block.InitialJets.construct_of_gaussian
#print axioms KS.Block.InitialJets.construct_of_gaussian
#check KS.SlabTime.probe_quadratic
#print axioms KS.SlabTime.probe_quadratic
#check KS.Tile.ShellChart.probe_independent
#print axioms KS.Tile.ShellChart.probe_independent
#check KS.Tile.ShellChart.quadratic_probe
#print axioms KS.Tile.ShellChart.quadratic_probe
#check KS.SlabTime.signal_nested
#print axioms KS.SlabTime.signal_nested
#check KS.SlabTime.assigned_nested
#print axioms KS.SlabTime.assigned_nested
#check KS.Tile.ShellChart.quadratic_block
#print axioms KS.Tile.ShellChart.quadratic_block
#check KS.Block.physical_gaussian
#print axioms KS.Block.physical_gaussian
#check KS.Block.InitialJets.build_orbit
#print axioms KS.Block.InitialJets.build_orbit
#check KS.Block.MatchedOrbit.steps
#print axioms KS.Block.MatchedOrbit.steps
#check KS.Trial.raw_same
#print axioms KS.Trial.raw_same
#check KS.Microscopic.Start.change
#print axioms KS.Microscopic.Start.change
#check KS.Microscopic.Start.of_seed
#print axioms KS.Microscopic.Start.of_seed
#check KS.Block.MatchedOrbit.rules
#print axioms KS.Block.MatchedOrbit.rules
#check KS.Block.Evolution.rules
#print axioms KS.Block.Evolution.rules
#check KS.Block.Schedule.gaussian_input
#print axioms KS.Block.Schedule.gaussian_input
#check KS.PhysicalParameters.short_schedule
#print axioms KS.PhysicalParameters.short_schedule
#check KS.PhysicalParameters.start_power
#print axioms KS.PhysicalParameters.start_power
#check KS.PhysicalParameters.orbit_trace
#print axioms KS.PhysicalParameters.orbit_trace
#check KS.Hamiltonian.Poly.Bond.exchange
#print axioms KS.Hamiltonian.Poly.Bond.exchange
#check KS.Hamiltonian.Poly.Bond.energy_delta
#print axioms KS.Hamiltonian.Poly.Bond.energy_delta
#check KS.Hamiltonian.Poly.Bond.Bound.comp
#print axioms KS.Hamiltonian.Poly.Bond.Bound.comp
#check KS.Hamiltonian.Poly.Family.heat_exchange
#print axioms KS.Hamiltonian.Poly.Family.heat_exchange
#check KS.Hamiltonian.Poly.Family.free_displacement
#print axioms KS.Hamiltonian.Poly.Family.free_displacement
#check KS.Hamiltonian.Poly.Family.collar
#print axioms KS.Hamiltonian.Poly.Family.collar
#check KS.Hamiltonian.Poly.Family.moving_derivative
#print axioms KS.Hamiltonian.Poly.Family.moving_derivative
#check KS.Hamiltonian.Poly.Family.kernel_sandwich
#print axioms KS.Hamiltonian.Poly.Family.kernel_sandwich
#check KS.Hamiltonian.Poly.Family.convolve_limit
#print axioms KS.Hamiltonian.Poly.Family.convolve_limit
#check KS.Hamiltonian.Poly.Family.integrated_error
#print axioms KS.Hamiltonian.Poly.Family.integrated_error
#check KS.Hamiltonian.Poly.Family.compare_parametrix
#print axioms KS.Hamiltonian.Poly.Family.compare_parametrix
#check KS.Hamiltonian.Poly.Family.fifth_profile
#print axioms KS.Hamiltonian.Poly.Family.fifth_profile
#check KS.Microscopic.SlabTest.onChart
#print axioms KS.Microscopic.SlabTest.onChart
#check KS.Microscopic.physical_chart
#print axioms KS.Microscopic.physical_chart
#check KS.Microscopic.Start.of_local
#print axioms KS.Microscopic.Start.of_local
#check KS.Microscopic.terminal_integral
#print axioms KS.Microscopic.terminal_integral
#check KS.Microscopic.concentrate
#print axioms KS.Microscopic.concentrate
#check KS.Microscopic.starts_of_chart
#print axioms KS.Microscopic.starts_of_chart
#check KS.Microscopic.Regular.lap_exp
#print axioms KS.Microscopic.Regular.lap_exp
#check KS.Microscopic.Regular.graph
#print axioms KS.Microscopic.Regular.graph
#check KS.Microscopic.cutoff_operator
#print axioms KS.Microscopic.cutoff_operator
#check KS.Microscopic.uniform_time_derivative
#print axioms KS.Microscopic.uniform_time_derivative
#check KS.Microscopic.LogTime.wave_deriv
#print axioms KS.Microscopic.LogTime.wave_deriv
#check KS.Microscopic.LogTime.build
#print axioms KS.Microscopic.LogTime.build
#check KS.Microscopic.Collar.bound
#print axioms KS.Microscopic.Collar.bound
#check KS.Microscopic.Collar.regular
#print axioms KS.Microscopic.Collar.regular
#check KS.Microscopic.Collar.choose
#print axioms KS.Microscopic.Collar.choose
#check KS.Microscopic.Collar.change_action
#print axioms KS.Microscopic.Collar.change_action
#check KS.Microscopic.Collar.compare
#print axioms KS.Microscopic.Collar.compare
#check KS.Microscopic.Collar.normLog_deriv
#print axioms KS.Microscopic.Collar.normLog_deriv
#check KS.Microscopic.Collar.initial
#print axioms KS.Microscopic.Collar.initial
#check KS.Microscopic.Collar.gain
#print axioms KS.Microscopic.Collar.gain
#check KS.Microscopic.Collar.slab
#print axioms KS.Microscopic.Collar.slab
#check KS.Microscopic.WKB.square_series
#print axioms KS.Microscopic.WKB.square_series
#check KS.Microscopic.WKB.dimensionless
#print axioms KS.Microscopic.WKB.dimensionless
#check KS.Microscopic.WKB.interior
#print axioms KS.Microscopic.WKB.interior
#check KS.Microscopic.WKB.Pointwise.localBounds
#print axioms KS.Microscopic.WKB.Pointwise.localBounds
#check KS.Microscopic.WKB.Pointwise.gradient
#print axioms KS.Microscopic.WKB.Pointwise.gradient
#check KS.Microscopic.WKB.log_time
#print axioms KS.Microscopic.WKB.log_time
#check KS.Microscopic.WKB.Fields.Bounds.correction
#print axioms KS.Microscopic.WKB.Fields.Bounds.correction
#check KS.Microscopic.WKB.Fields.test
#print axioms KS.Microscopic.WKB.Fields.test
#check KS.Microscopic.WKB.Fields.kernel_log
#print axioms KS.Microscopic.WKB.Fields.kernel_log
#check KS.Microscopic.WKB.Fields.log_periodic
#print axioms KS.Microscopic.WKB.Fields.log_periodic
#check KS.Microscopic.WKB.Identified.log_error
#print axioms KS.Microscopic.WKB.Identified.log_error
#check KS.Microscopic.WKB.start_of_width
#print axioms KS.Microscopic.WKB.start_of_width
#check KS.Microscopic.WKB.start
#print axioms KS.Microscopic.WKB.start
#check KS.Microscopic.Path.Slope.recover
#print axioms KS.Microscopic.Path.Slope.recover
#check KS.Microscopic.Path.Pair.force_bound
#print axioms KS.Microscopic.Path.Pair.force_bound
#check KS.Microscopic.Path.step_sub
#print axioms KS.Microscopic.Path.step_sub
#check KS.Microscopic.Path.Window.exists
#print axioms KS.Microscopic.Path.Window.exists
#check KS.Microscopic.Path.Solves.unique
#print axioms KS.Microscopic.Path.Solves.unique
#check KS.Microscopic.Path.Solves.iterate
#print axioms KS.Microscopic.Path.Solves.iterate
#check KS.Microscopic.Path.window
#print axioms KS.Microscopic.Path.window
#check KS.Microscopic.Path.project
#print axioms KS.Microscopic.Path.project
#check KS.Microscopic.Path.Solves.unit
#print axioms KS.Microscopic.Path.Solves.unit
#check KS.Microscopic.Path.Solves.endpoints
#print axioms KS.Microscopic.Path.Solves.endpoints
#check KS.Microscopic.Path.Solves.speed_le
#print axioms KS.Microscopic.Path.Solves.speed_le
#check KS.Microscopic.Path.Solves.free
#print axioms KS.Microscopic.Path.Solves.free
#check KS.Microscopic.Path.scaled_position
#print axioms KS.Microscopic.Path.scaled_position
#check KS.Microscopic.Path.Window.restrict
#print axioms KS.Microscopic.Path.Window.restrict
#check KS.Microscopic.Path.reference_solves
#print axioms KS.Microscopic.Path.reference_solves
#check KS.Microscopic.Path.quadratic_velocity
#print axioms KS.Microscopic.Path.quadratic_velocity
#check KS.Microscopic.Path.quadratic_path
#print axioms KS.Microscopic.Path.quadratic_path
#check KS.Microscopic.Path.Window.composition
#print axioms KS.Microscopic.Path.Window.composition
#check KS.Microscopic.Path.Window.final_speed
#print axioms KS.Microscopic.Path.Window.final_speed
#check KS.Smooth.half_inverse
#print axioms KS.Smooth.half_inverse
#check KS.Smooth.contract_bound
#print axioms KS.Smooth.contract_bound
#check KS.Microscopic.Path.Within.run_jet
#print axioms KS.Microscopic.Path.Within.run_jet
#check KS.Microscopic.Path.Within.location
#print axioms KS.Microscopic.Path.Within.location
#check KS.Microscopic.Path.magnetic_deriv
#print axioms KS.Microscopic.Path.magnetic_deriv
#check KS.Microscopic.Path.magnetic_base
#print axioms KS.Microscopic.Path.magnetic_base
#check KS.Microscopic.Path.Critical.conservation
#print axioms KS.Microscopic.Path.Critical.conservation
#check KS.Microscopic.Path.Critical.first_variation
#print axioms KS.Microscopic.Path.Critical.first_variation
#check KS.Microscopic.Path.terminal_deriv
#print axioms KS.Microscopic.Path.terminal_deriv
#check KS.Microscopic.Path.action_time
#print axioms KS.Microscopic.Path.action_time
#check KS.Microscopic.Path.action_endpoint
#print axioms KS.Microscopic.Path.action_endpoint
#check KS.Microscopic.Path.Within.hamilton
#print axioms KS.Microscopic.Path.Within.hamilton
#check KS.Microscopic.Path.Within.drive_bound
#print axioms KS.Microscopic.Path.Within.drive_bound
#check KS.Microscopic.Path.Along.compose
#print axioms KS.Microscopic.Path.Along.compose
#check KS.Microscopic.Path.averaging_identity
#print axioms KS.Microscopic.Path.averaging_identity
#check KS.Microscopic.Path.Safe.shorter
#print axioms KS.Microscopic.Path.Safe.shorter
#check KS.Microscopic.Path.Within.pull_jet
#print axioms KS.Microscopic.Path.Within.pull_jet
#check KS.Microscopic.Path.Good.first_bound
#print axioms KS.Microscopic.Path.Good.first_bound
#check KS.Microscopic.Path.Good.next_bound
#print axioms KS.Microscopic.Path.Good.next_bound
#check KS.Microscopic.Path.Good.first_transport
#print axioms KS.Microscopic.Path.Good.first_transport
#check KS.Microscopic.Path.Good.next_transport
#print axioms KS.Microscopic.Path.Good.next_transport
#check KS.Microscopic.Path.Within.component_jet
#print axioms KS.Microscopic.Path.Within.component_jet
#check KS.Microscopic.Path.Good.transport
#print axioms KS.Microscopic.Path.Good.transport
#check KS.Microscopic.Path.diagonal_component
#print axioms KS.Microscopic.Path.diagonal_component
#check KS.Microscopic.Path.divergence_diag
#print axioms KS.Microscopic.Path.divergence_diag
#check KS.Microscopic.Path.layers_good
#print axioms KS.Microscopic.Path.layers_good
#check KS.Microscopic.Path.initial_ray
#print axioms KS.Microscopic.Path.initial_ray
#check KS.Microscopic.Path.higher_ray
#print axioms KS.Microscopic.Path.higher_ray
#check KS.Microscopic.Path.coeff_origin
#print axioms KS.Microscopic.Path.coeff_origin
#check KS.Microscopic.Path.Safe.coeff_time
#print axioms KS.Microscopic.Path.Safe.coeff_time
#check KS.Microscopic.Path.Safe.transport
#print axioms KS.Microscopic.Path.Safe.transport
#check KS.Microscopic.Path.free_action
#print axioms KS.Microscopic.Path.free_action
#check KS.Microscopic.Path.Within.integrated
#print axioms KS.Microscopic.Path.Within.integrated
#check KS.Microscopic.Path.action_correction
#print axioms KS.Microscopic.Path.action_correction
#check KS.Microscopic.Path.Within.faceTerm_jet
#print axioms KS.Microscopic.Path.Within.faceTerm_jet
#check KS.Microscopic.Path.Within.correction_sum
#print axioms KS.Microscopic.Path.Within.correction_sum
#check KS.Microscopic.Path.TimeSmooth.restriction
#print axioms KS.Microscopic.Path.TimeSmooth.restriction
#check KS.Microscopic.Path.admissible
#print axioms KS.Microscopic.Path.admissible
#check KS.Microscopic.Path.Interior.transport
#print axioms KS.Microscopic.Path.Interior.transport
#check KS.Microscopic.Path.Interior.action_bound
#print axioms KS.Microscopic.Path.Interior.action_bound
#check KS.Microscopic.Path.column_jet
#print axioms KS.Microscopic.Path.column_jet
#check KS.Microscopic.Path.physical_second
#print axioms KS.Microscopic.Path.physical_second
#check KS.Microscopic.Path.Columns.change
#print axioms KS.Microscopic.Path.Columns.change
#check KS.Microscopic.Path.Estimates.test
#print axioms KS.Microscopic.Path.Estimates.test
#check KS.Microscopic.Path.AllPeriods.uniform
#print axioms KS.Microscopic.Path.AllPeriods.uniform
#check KS.Microscopic.Path.AllPeriods.start
#print axioms KS.Microscopic.Path.AllPeriods.start
#check KS.Microscopic.Path.Fits.equal
#print axioms KS.Microscopic.Path.Fits.equal
#check KS.Microscopic.Path.Match.iterates
#print axioms KS.Microscopic.Path.Match.iterates
#check KS.Microscopic.Path.Match.velocity
#print axioms KS.Microscopic.Path.Match.velocity
#check KS.Microscopic.Path.Match.location
#print axioms KS.Microscopic.Path.Match.location
#check KS.Microscopic.Path.Match.pull_near
#print axioms KS.Microscopic.Path.Match.pull_near
#check KS.Microscopic.Path.Zone.shorter
#print axioms KS.Microscopic.Path.Zone.shorter
#check KS.Microscopic.Path.margin
#print axioms KS.Microscopic.Path.margin
#check KS.Microscopic.Path.NearData.adjust
#print axioms KS.Microscopic.Path.NearData.adjust
#check KS.Microscopic.Path.Local.approximate
#print axioms KS.Microscopic.Path.Local.approximate
#check KS.Microscopic.Path.Local.direction
#print axioms KS.Microscopic.Path.Local.direction
#check KS.Microscopic.Path.Local.left
#print axioms KS.Microscopic.Path.Local.left
#check KS.Microscopic.Path.seed_local
#print axioms KS.Microscopic.Path.seed_local
#check KS.Microscopic.Path.Local.first
#print axioms KS.Microscopic.Path.Local.first
#check KS.Microscopic.Path.Local.next
#print axioms KS.Microscopic.Path.Local.next
#check KS.Microscopic.Path.first_local
#print axioms KS.Microscopic.Path.first_local
#check KS.Microscopic.Path.Local.far_jet
#print axioms KS.Microscopic.Path.Local.far_jet
#check KS.Microscopic.Path.growth_sum
#print axioms KS.Microscopic.Path.growth_sum
#check KS.Microscopic.Path.Local.columns
#print axioms KS.Microscopic.Path.Local.columns
#check KS.Microscopic.Path.compare_sites
#print axioms KS.Microscopic.Path.compare_sites
#check KS.Microscopic.Path.Local.sum_left
#print axioms KS.Microscopic.Path.Local.sum_left
#check KS.Microscopic.Path.source_local
#print axioms KS.Microscopic.Path.source_local
#check KS.Microscopic.Path.siteTotal_local
#print axioms KS.Microscopic.Path.siteTotal_local
#check KS.Microscopic.Path.layer_local
#print axioms KS.Microscopic.Path.layer_local
#check KS.Microscopic.Path.normalized_columns
#print axioms KS.Microscopic.Path.normalized_columns
#check KS.Microscopic.Path.normalized_finite
#print axioms KS.Microscopic.Path.normalized_finite
#check KS.Microscopic.Path.Match.correction_change
#print axioms KS.Microscopic.Path.Match.correction_change
#check KS.Microscopic.Path.face_local
#print axioms KS.Microscopic.Path.face_local
#check KS.Microscopic.Path.correction_columns
#print axioms KS.Microscopic.Path.correction_columns
#check KS.Microscopic.Path.estimates
#print axioms KS.Microscopic.Path.estimates
#check KS.Microscopic.Path.uniform_test
#print axioms KS.Microscopic.Path.uniform_test
#check KS.Microscopic.Path.uniform
#print axioms KS.Microscopic.Path.uniform
#check KS.Microscopic.Path.start_identified
#print axioms KS.Microscopic.Path.start_identified
#check KS.PhysicalParameters.microscopic_schedule
#print axioms KS.PhysicalParameters.microscopic_schedule
#check KS.PhysicalParameters.identified_power
#print axioms KS.PhysicalParameters.identified_power
#check KS.PhysicalParameters.identified_trace
#print axioms KS.PhysicalParameters.identified_trace
#check KS.Microscopic.Path.kernel_profile
#print axioms KS.Microscopic.Path.kernel_profile
#check KS.Microscopic.Path.short_kernel
#print axioms KS.Microscopic.Path.short_kernel
#check KS.Microscopic.Path.Within.spin_run
#print axioms KS.Microscopic.Path.Within.spin_run
#check KS.Microscopic.Path.layer_invariant
#print axioms KS.Microscopic.Path.layer_invariant
#check KS.Microscopic.Path.density_local
#print axioms KS.Microscopic.Path.density_local
#check KS.Microscopic.Path.slab_balance
#print axioms KS.Microscopic.Path.slab_balance
#check KS.Microscopic.Path.slab_gauge
#print axioms KS.Microscopic.Path.slab_gauge
#check KS.Microscopic.Path.slab_decay
#print axioms KS.Microscopic.Path.slab_decay
#check KS.Tile.ShellChart.direct_balance
#print axioms KS.Tile.ShellChart.direct_balance
#check KS.Tile.ShellChart.stationary_balance
#print axioms KS.Tile.ShellChart.stationary_balance
#check KS.Microscopic.Path.slab_derivatives
#print axioms KS.Microscopic.Path.slab_derivatives
#check KS.Microscopic.Path.slab_control
#print axioms KS.Microscopic.Path.slab_control
#check KS.Microscopic.Path.slab_identified
#print axioms KS.Microscopic.Path.slab_identified
#check KS.Microscopic.Path.microscopic_identification
#print axioms KS.Microscopic.Path.microscopic_identification
#check KS.Microscopic.Path.tangent_test
#print axioms KS.Microscopic.Path.tangent_test
#check KS.Microscopic.Path.Maxwell.rates
#print axioms KS.Microscopic.Path.Maxwell.rates
#check KS.Microscopic.Path.wave_maxwell
#print axioms KS.Microscopic.Path.wave_maxwell
#check KS.Microscopic.Path.probe_limit_energy
#print axioms KS.Microscopic.Path.probe_limit_energy
#check KS.Microscopic.Path.wave_value
#print axioms KS.Microscopic.Path.wave_value
#check KS.Microscopic.Path.quadratic_test
#print axioms KS.Microscopic.Path.quadratic_test
#check KS.Microscopic.Path.initial_data
#print axioms KS.Microscopic.Path.initial_data
#check KS.Microscopic.Path.initial_orbit
#print axioms KS.Microscopic.Path.initial_orbit
#check KS.PhysicalParameters.trajectory_exists
#print axioms KS.PhysicalParameters.trajectory_exists
#check KS.PhysicalParameters.Trajectory.rules
#print axioms KS.PhysicalParameters.Trajectory.rules
#check KS.PhysicalParameters.Trajectory.failure
#print axioms KS.PhysicalParameters.Trajectory.failure
#check KS.PhysicalParameters.Trajectory.refinement
#print axioms KS.PhysicalParameters.Trajectory.refinement
#check KS.PhysicalParameters.blocked_power
#print axioms KS.PhysicalParameters.blocked_power
#check KS.Gauge.sample_separated
#print axioms KS.Gauge.sample_separated
#check KS.Gauge.boundary_pole
#print axioms KS.Gauge.boundary_pole
#check KS.Gauge.extend_rim
#print axioms KS.Gauge.extend_rim
#check KS.Gauge.extend_edges
#print axioms KS.Gauge.extend_edges
#check KS.Gauge.axial_cell
#print axioms KS.Gauge.axial_cell
#check KS.Gauge.fill_cell
#print axioms KS.Gauge.fill_cell
#check KS.Gauge.Row.on_side
#print axioms KS.Gauge.Row.on_side
#check KS.Gauge.Tiling.contains_edge
#print axioms KS.Gauge.Tiling.contains_edge
#check KS.Gauge.Tiling.advance_small
#print axioms KS.Gauge.Tiling.advance_small
#check KS.Gauge.skeleton_bound
#print axioms KS.Gauge.skeleton_bound
#check KS.Gauge.periodic_cells
#print axioms KS.Gauge.periodic_cells
#check KS.Gauge.small_box
#print axioms KS.Gauge.small_box
#check KS.Gauge.small_gauge
#print axioms KS.Gauge.small_gauge
#check KS.Gauge.chord_angle
#print axioms KS.Gauge.chord_angle
#check KS.Gauge.global_small_gauge
#print axioms KS.Gauge.global_small_gauge
#check KS.Reconstruction.open_selection
#print axioms KS.Reconstruction.open_selection
#check KS.Reconstruction.choose_frame
#print axioms KS.Reconstruction.choose_frame
#check KS.Reconstruction.initial_choice
#print axioms KS.Reconstruction.initial_choice
#check KS.Reconstruction.Selection.rescale
#print axioms KS.Reconstruction.Selection.rescale
#check KS.Reconstruction.initial_connection
#print axioms KS.Reconstruction.initial_connection
#check KS.Model.replay_kept
#print axioms KS.Model.replay_kept
#check KS.PhysicalParameters.Trajectory.replay_support
#print axioms KS.PhysicalParameters.Trajectory.replay_support
#check KS.PhysicalParameters.Trajectory.replay_initial
#print axioms KS.PhysicalParameters.Trajectory.replay_initial
#check KS.Shell.common_tv
#print axioms KS.Shell.common_tv
#check KS.Shell.Overlap.clip_tv
#print axioms KS.Shell.Overlap.clip_tv
#check KS.Shell.LocalSlope.bound
#print axioms KS.Shell.LocalSlope.bound
#check KS.Shell.clipped_coupling
#print axioms KS.Shell.clipped_coupling
#check KS.Shell.Overlap.clipped_draw
#print axioms KS.Shell.Overlap.clipped_draw
#check KS.Shell.Overlap.shrinking_draw
#print axioms KS.Shell.Overlap.shrinking_draw
#check KS.Shell.Perturbation.slope_change
#print axioms KS.Shell.Perturbation.slope_change
#check KS.Shell.uniform_draw
#print axioms KS.Shell.uniform_draw
#check KS.Smooth.interior_family
#print axioms KS.Smooth.interior_family
#check KS.Tile.ShellChart.tilt_first_zero
#print axioms KS.Tile.ShellChart.tilt_first_zero
#check KS.Tile.ShellChart.potential_first_zero
#print axioms KS.Tile.ShellChart.potential_first_zero
#check KS.Tile.ShellChart.axis_slope_locality
#print axioms KS.Tile.ShellChart.axis_slope_locality
#check KS.Tile.ShellChart.cube_slope_bounds
#print axioms KS.Tile.ShellChart.cube_slope_bounds
#check KS.Tile.ShellChart.small_slope
#print axioms KS.Tile.ShellChart.small_slope
#check KS.Tile.ShellChart.potential_slope
#print axioms KS.Tile.ShellChart.potential_slope
#check KS.Tile.ShellChart.chart_draw
#print axioms KS.Tile.ShellChart.chart_draw
#check KS.Flat.TrimBounds.decode
#print axioms KS.Flat.TrimBounds.decode
#check KS.Flat.TrimBounds.overlap
#print axioms KS.Flat.TrimBounds.overlap
#check KS.Tile.ShellChart.physical_overlap
#print axioms KS.Tile.ShellChart.physical_overlap
#check KS.Tile.ShellChart.physical_draw
#print axioms KS.Tile.ShellChart.physical_draw
#check KS.Flat.BlockRadius.open_density
#print axioms KS.Flat.BlockRadius.open_density
#check KS.Cube.selected_event
#print axioms KS.Cube.selected_event
#check KS.Transport.EventDensity.conditional_map
#print axioms KS.Transport.EventDensity.conditional_map
#check KS.Flat.BlockRadius.aligned_events
#print axioms KS.Flat.BlockRadius.aligned_events
#check KS.Trial.event_density
#print axioms KS.Trial.event_density
#check KS.Trial.backward_law
#print axioms KS.Trial.backward_law
#check KS.Tile.Route.Steps.forward_ac
#print axioms KS.Tile.Route.Steps.forward_ac
#check KS.Tile.Route.Steps.reverse_law
#print axioms KS.Tile.Route.Steps.reverse_law
#check KS.Decay.Rotation.lintegral_op
#print axioms KS.Decay.Rotation.lintegral_op
#check KS.Tile.ShellChart.FrameComparison.selected
#print axioms KS.Tile.ShellChart.FrameComparison.selected
#check KS.Tile.ShellChart.GaugePair.links
#print axioms KS.Tile.ShellChart.GaugePair.links
#check KS.Tile.ShellChart.GaugePair.density
#print axioms KS.Tile.ShellChart.GaugePair.density
#check KS.Tile.ShellChart.GaugePair.free_map
#print axioms KS.Tile.ShellChart.GaugePair.free_map
#check KS.Tile.ShellChart.GaugePair.normalized
#print axioms KS.Tile.ShellChart.GaugePair.normalized
#check KS.Tile.ShellChart.GaugePair.transfer
#print axioms KS.Tile.ShellChart.GaugePair.transfer
#check KS.Tile.ShellChart.gauge_pair_radius
#print axioms KS.Tile.ShellChart.gauge_pair_radius
#check KS.Tile.ShellChart.step_bound
#print axioms KS.Tile.ShellChart.step_bound
#check KS.Tile.drawCost_le
#print axioms KS.Tile.drawCost_le
#check KS.Tile.common_recovery
#print axioms KS.Tile.common_recovery
#check KS.Tile.recovery_bounds
#print axioms KS.Tile.recovery_bounds
#check KS.Tile.Route.Steps.recovered
#print axioms KS.Tile.Route.Steps.recovered
#check KS.PhysicalParameters.Trajectory.replay_draws
#print axioms KS.PhysicalParameters.Trajectory.replay_draws
#check KS.Transport.Score.fiber_compare
#print axioms KS.Transport.Score.fiber_compare
#check KS.Transport.replace_preserving
#print axioms KS.Transport.replace_preserving
#check KS.Transport.remaining_integral
#print axioms KS.Transport.remaining_integral
#check KS.Tile.Route.chance_integral
#print axioms KS.Tile.Route.chance_integral
#check KS.Tile.Route.Steps.exact_endpoint
#print axioms KS.Tile.Route.Steps.exact_endpoint
#check KS.Tile.Route.Tracking.step
#print axioms KS.Tile.Route.Tracking.step
#check KS.Tile.Route.Tracking.transfer
#print axioms KS.Tile.Route.Tracking.transfer
#check KS.Tile.Route.sum_envelope
#print axioms KS.Tile.Route.sum_envelope
#check KS.Tile.Route.clipping_tail
#print axioms KS.Tile.Route.clipping_tail
#check KS.Tile.Route.overflow_tail
#print axioms KS.Tile.Route.overflow_tail
#check KS.Tile.Route.Tracking.tail
#print axioms KS.Tile.Route.Tracking.tail
#check KS.Model.unsuccessful_measurable
#print axioms KS.Model.unsuccessful_measurable
#check KS.PhysicalParameters.Trajectory.tracking_bound
#print axioms KS.PhysicalParameters.Trajectory.tracking_bound
#check KS.PhysicalParameters.Trajectory.histories_of_normals
#print axioms KS.PhysicalParameters.Trajectory.histories_of_normals
#check KS.PhysicalParameters.Trajectory.refinement_of_normals
#print axioms KS.PhysicalParameters.Trajectory.refinement_of_normals
#check KS.Smooth.displaced_bound
#print axioms KS.Smooth.displaced_bound
#check KS.Tile.ShellChart.displaced_average
#print axioms KS.Tile.ShellChart.displaced_average
#check KS.Tile.ShellChart.displaced_forward
#print axioms KS.Tile.ShellChart.displaced_forward
#check KS.Tile.ShellChart.displaced_shift
#print axioms KS.Tile.ShellChart.displaced_shift
#check KS.Tile.ShellChart.displaced_free_graph
#print axioms KS.Tile.ShellChart.displaced_free_graph
#check KS.Tile.ShellChart.displaced_angles
#print axioms KS.Tile.ShellChart.displaced_angles
#check KS.Smooth.ball_cubic
#print axioms KS.Smooth.ball_cubic
#check KS.Smooth.coefficient_tail
#print axioms KS.Smooth.coefficient_tail
#check KS.Tile.ShellChart.reconstruction_locality
#print axioms KS.Tile.ShellChart.reconstruction_locality
#check KS.Tile.ShellChart.angle_locality
#print axioms KS.Tile.ShellChart.angle_locality
#check KS.Tile.ShellChart.angle_bounds
#print axioms KS.Tile.ShellChart.angle_bounds
#check KS.Tile.ShellChart.local_derivatives
#print axioms KS.Tile.ShellChart.local_derivatives
#check KS.Tile.ShellChart.local_approximation
#print axioms KS.Tile.ShellChart.local_approximation
#check KS.Tile.ShellChart.taylor_control
#print axioms KS.Tile.ShellChart.taylor_control
#check KS.Tile.ShellChart.truncation_bound
#print axioms KS.Tile.ShellChart.truncation_bound
#check KS.Tile.ShellChart.weighted_rows
#print axioms KS.Tile.ShellChart.weighted_rows
#check KS.Tile.ShellChart.first_sum
#print axioms KS.Tile.ShellChart.first_sum
#check KS.Tile.ShellChart.second_sum
#print axioms KS.Tile.ShellChart.second_sum
#check KS.Smooth.SeparateGerm.second
#print axioms KS.Smooth.SeparateGerm.second
#check KS.Reconstruction.bilinear_integrable
#print axioms KS.Reconstruction.bilinear_integrable
#check KS.Tile.ShellChart.taylor_spin
#print axioms KS.Tile.ShellChart.taylor_spin
#check KS.Tile.ShellChart.second_centered
#print axioms KS.Tile.ShellChart.second_centered
#check KS.Tile.ShellChart.quadratic_centered
#print axioms KS.Tile.ShellChart.quadratic_centered
#check KS.Tile.ShellChart.restoration_angles
#print axioms KS.Tile.ShellChart.restoration_angles
#check KS.Tile.ShellChart.restoration_inverse
#print axioms KS.Tile.ShellChart.restoration_inverse
#check KS.Tile.ShellChart.TaylorControl.restored
#print axioms KS.Tile.ShellChart.TaylorControl.restored
#check KS.Tile.ShellChart.TaylorControl.perturbed
#print axioms KS.Tile.ShellChart.TaylorControl.perturbed
#check KS.Flat.liftPotential_grad
#print axioms KS.Flat.liftPotential_grad
#check KS.Flat.liftPotential_rows
#print axioms KS.Flat.liftPotential_rows
#check KS.Flat.liftPotential_period
#print axioms KS.Flat.liftPotential_period
#check KS.Tile.ShellChart.first_background
#print axioms KS.Tile.ShellChart.first_background
#check KS.Tile.ShellChart.first_commensurate
#print axioms KS.Tile.ShellChart.first_commensurate
#check KS.Tile.ShellChart.first_interpolation
#print axioms KS.Tile.ShellChart.first_interpolation
#check KS.Block.prolong_one
#print axioms KS.Block.prolong_one
#check KS.Block.prolong_comp
#print axioms KS.Block.prolong_comp
#check KS.Block.prolong_constant
#print axioms KS.Block.prolong_constant
#check KS.Flat.physical_rows
#print axioms KS.Flat.physical_rows
#check KS.Tile.ShellChart.gauge_control
#print axioms KS.Tile.ShellChart.gauge_control
#check KS.Cube.adjust_first
#print axioms KS.Cube.adjust_first
#check KS.Cube.adjustSecond_spin
#print axioms KS.Cube.adjustSecond_spin
#check KS.Smooth.substitute_cubic
#print axioms KS.Smooth.substitute_cubic
#check KS.Tile.ShellChart.adjustedFirst_split
#print axioms KS.Tile.ShellChart.adjustedFirst_split
#check KS.Tile.ShellChart.adjusted_control
#print axioms KS.Tile.ShellChart.adjusted_control
#check KS.Tile.ShellChart.AdjustedControl.replay
#print axioms KS.Tile.ShellChart.AdjustedControl.replay
#check KS.Tile.ShellChart.AdjustedControl.perturbed
#print axioms KS.Tile.ShellChart.AdjustedControl.perturbed
#check KS.Tile.ShellChart.adjustedSecond_color
#print axioms KS.Tile.ShellChart.adjustedSecond_color
#check KS.Tile.ShellChart.noise_half
#print axioms KS.Tile.ShellChart.noise_half
#check KS.Tile.ShellChart.adjusted_centered
#print axioms KS.Tile.ShellChart.adjusted_centered
#check KS.Tile.ShellChart.adjusted_rows
#print axioms KS.Tile.ShellChart.adjusted_rows
#check KS.Tile.ShellChart.AdjustedRows.noise
#print axioms KS.Tile.ShellChart.AdjustedRows.noise
#check KS.Tile.ShellChart.adjustedSecond_sum
#print axioms KS.Tile.ShellChart.adjustedSecond_sum
#check KS.Tile.grouped_adjustment
#print axioms KS.Tile.grouped_adjustment
#check KS.Reconstruction.interpolate_comp
#print axioms KS.Reconstruction.interpolate_comp
#check KS.Reconstruction.interpolate_le
#print axioms KS.Reconstruction.interpolate_le
#check KS.Tile.Route.gaussian_update
#print axioms KS.Tile.Route.gaussian_update
#check KS.Tile.Route.quadratic_step
#print axioms KS.Tile.Route.quadratic_step
#check KS.Tile.Route.successor_represents
#print axioms KS.Tile.Route.successor_represents
#check KS.Tile.Route.step_expansion
#print axioms KS.Tile.Route.step_expansion
#check KS.Tile.Route.duhamel
#print axioms KS.Tile.Route.duhamel
#check KS.Tile.Route.gaussian_size
#print axioms KS.Tile.Route.gaussian_size
#check KS.Tile.Route.JointSize.residual_step
#print axioms KS.Tile.Route.JointSize.residual_step
#check KS.Tile.Route.budget_exists
#print axioms KS.Tile.Route.budget_exists
#check KS.Tile.Route.Segment.stable
#print axioms KS.Tile.Route.Segment.stable
#check KS.Tile.Route.Segment.t3
#print axioms KS.Tile.Route.Segment.t3
#check KS.Tile.Route.segment_tracking
#print axioms KS.Tile.Route.segment_tracking
#check KS.Tile.Route.RepresentsSegment.discrepancy
#print axioms KS.Tile.Route.RepresentsSegment.discrepancy
#check KS.PhysicalParameters.Trajectory.normals_of_fields
#print axioms KS.PhysicalParameters.Trajectory.normals_of_fields
#check KS.PhysicalParameters.Trajectory.refinement_of_fields
#print axioms KS.PhysicalParameters.Trajectory.refinement_of_fields
#check KS.Tile.Route.flatten_preserves
#print axioms KS.Tile.Route.flatten_preserves
#check KS.Tile.Route.gaussian_rotate
#print axioms KS.Tile.Route.gaussian_rotate
#check KS.Tile.Route.source_centered
#print axioms KS.Tile.Route.source_centered
#check KS.Tile.Route.quadratic_centered
#print axioms KS.Tile.Route.quadratic_centered
#check KS.Tile.Route.ColorForm.same_color
#print axioms KS.Tile.Route.ColorForm.same_color
#check KS.Tile.Route.coeff_sum
#print axioms KS.Tile.Route.coeff_sum
#check KS.Shell.Chaos.linear_even
#print axioms KS.Shell.Chaos.linear_even
#check KS.Shell.Chaos.form_stein
#print axioms KS.Shell.Chaos.form_stein
#check KS.Shell.Chaos.quadratic_even
#print axioms KS.Shell.Chaos.quadratic_even
#check KS.Shell.Chaos.quadratic_tail
#print axioms KS.Shell.Chaos.quadratic_tail
#check KS.Tile.Route.linear_test
#print axioms KS.Tile.Route.linear_test
#check KS.Tile.Route.ColorForm.test
#print axioms KS.Tile.Route.ColorForm.test
#check KS.Tile.Route.simultaneous
#print axioms KS.Tile.Route.simultaneous
#check KS.Reconstruction.Averaging.averaged_squares
#print axioms KS.Reconstruction.Averaging.averaged_squares
#check KS.Reconstruction.Averaging.averaged_product
#print axioms KS.Reconstruction.Averaging.averaged_product
#check KS.Reconstruction.Spatial.Family.interpolate
#print axioms KS.Reconstruction.Spatial.Family.interpolate
#check KS.Reconstruction.Spatial.Family.noise
#print axioms KS.Reconstruction.Spatial.Family.noise
#check KS.Reconstruction.Spatial.Family.response
#print axioms KS.Reconstruction.Spatial.Family.response
#check KS.Reconstruction.Spatial.Family.matrix
#print axioms KS.Reconstruction.Spatial.Family.matrix
#check KS.Tile.Route.kernels_exist
#print axioms KS.Tile.Route.kernels_exist
#check KS.Tile.Route.linear_part_family
#print axioms KS.Tile.Route.linear_part_family
#check KS.Tile.Route.pair_part_family
#print axioms KS.Tile.Route.pair_part_family
#check KS.Tile.Route.pair_color
#print axioms KS.Tile.Route.pair_color
#check KS.Tile.Route.split_field
#print axioms KS.Tile.Route.split_field
#check KS.Tile.Route.Controlled.residual_le
#print axioms KS.Tile.Route.Controlled.residual_le
#check KS.Tile.Route.pair_series
#print axioms KS.Tile.Route.pair_series
#check KS.Tile.Route.bracket_series
#print axioms KS.Tile.Route.bracket_series
#check KS.Reconstruction.Averaging.Profile.smooth
#print axioms KS.Reconstruction.Averaging.Profile.smooth
#check KS.Tile.Route.linear_bound
#print axioms KS.Tile.Route.linear_bound
#check KS.Tile.Route.linear_cut_bound
#print axioms KS.Tile.Route.linear_cut_bound
#check KS.Tile.Route.pair_band_bound
#print axioms KS.Tile.Route.pair_band_bound
#check KS.Tile.Route.product_bound
#print axioms KS.Tile.Route.product_bound
#check KS.Tile.Route.gaussian_moment
#print axioms KS.Tile.Route.gaussian_moment
#check KS.Tile.Route.cut_moment
#print axioms KS.Tile.Route.cut_moment
#check KS.Tile.Route.pair_moment
#print axioms KS.Tile.Route.pair_moment
#check KS.Tile.Route.bracket_moment
#print axioms KS.Tile.Route.bracket_moment
#check KS.Tile.Route.Moment.tail
#print axioms KS.Tile.Route.Moment.tail
#check KS.Reconstruction.Walk.forward_contract
#print axioms KS.Reconstruction.Walk.forward_contract
#check KS.Reconstruction.Walk.forward_gradient
#print axioms KS.Reconstruction.Walk.forward_gradient
#check KS.SpatialHeat.heat_add
#print axioms KS.SpatialHeat.heat_add
#check KS.SpatialHeat.heat_deriv
#print axioms KS.SpatialHeat.heat_deriv
#check KS.SpatialHeat.heat_contract
#print axioms KS.SpatialHeat.heat_contract
#check KS.SpatialHeat.word_heat
#print axioms KS.SpatialHeat.word_heat
#check KS.SpatialHeat.torus_est
#print axioms KS.SpatialHeat.torus_est
#check KS.SpatialHeat.heat_kernel
#print axioms KS.SpatialHeat.heat_kernel
#check KS.Maximal.plane_bound
#print axioms KS.Maximal.plane_bound
#check KS.Maximal.MeanBound.integral
#print axioms KS.Maximal.MeanBound.integral
#check KS.Maximal.weighted_path
#print axioms KS.Maximal.weighted_path
#check KS.Maximal.time_bound
#print axioms KS.Maximal.time_bound
#check KS.SpatialHeat.rate_eq
#print axioms KS.SpatialHeat.rate_eq
#check KS.SpatialHeat.evolve_deriv
#print axioms KS.SpatialHeat.evolve_deriv
#check KS.Maximal.HeatBounds.moment
#print axioms KS.Maximal.HeatBounds.moment
#check KS.Tile.Route.Readout.Tests.uniform
#print axioms KS.Tile.Route.Readout.Tests.uniform
#check KS.Tile.Route.gaussian_uniform
#print axioms KS.Tile.Route.gaussian_uniform
#check KS.Tile.Route.cut_uniform
#print axioms KS.Tile.Route.cut_uniform
#check KS.Tile.Route.pair_uniform
#print axioms KS.Tile.Route.pair_uniform
#check KS.Maximal.double_slack
#print axioms KS.Maximal.double_slack
#check KS.Maximal.DoubleData.maximum
#print axioms KS.Maximal.DoubleData.maximum
#check KS.Tile.Route.gaussian_products
#print axioms KS.Tile.Route.gaussian_products
#check KS.Maximal.DoubleData.bracket
#print axioms KS.Maximal.DoubleData.bracket
#check KS.Tile.Route.bracket_uniform
#print axioms KS.Tile.Route.bracket_uniform
#check KS.SpatialHeat.Control.word_product
#print axioms KS.SpatialHeat.Control.word_product
#check KS.SpatialHeat.Control.product_error
#print axioms KS.SpatialHeat.Control.product_error
#check KS.Tile.Route.correction_uniform
#print axioms KS.Tile.Route.correction_uniform
#check KS.Tile.Route.physical_product_uniform
#print axioms KS.Tile.Route.physical_product_uniform
#check KS.Tile.Route.physical_cut_uniform
#print axioms KS.Tile.Route.physical_cut_uniform
#check KS.SpatialHeat.compare_path
#print axioms KS.SpatialHeat.compare_path
#check KS.SpatialHeat.triangle_center
#print axioms KS.SpatialHeat.triangle_center
#check KS.SpatialHeat.defect_high
#print axioms KS.SpatialHeat.defect_high
#check KS.SpatialHeat.restrict_laplace
#print axioms KS.SpatialHeat.restrict_laplace
#check KS.SpatialHeat.Gradient.compare
#print axioms KS.SpatialHeat.Gradient.compare
#check KS.SpatialHeat.Gradient.compare_near
#print axioms KS.SpatialHeat.Gradient.compare_near
#check KS.Block.StepBound.average
#print axioms KS.Block.StepBound.average
#check KS.Block.block_prolong
#print axioms KS.Block.block_prolong
#check KS.Reconstruction.interpolate_steps
#print axioms KS.Reconstruction.interpolate_steps
#check KS.Reconstruction.retained_average
#print axioms KS.Reconstruction.retained_average
#check KS.Reconstruction.retained_compare
#print axioms KS.Reconstruction.retained_compare
#check KS.Tile.Route.pairBand_size
#print axioms KS.Tile.Route.pairBand_size
#check KS.Tile.Route.Controlled.size
#print axioms KS.Tile.Route.Controlled.size
#check KS.Tile.Route.Controlled.compare_retained
#print axioms KS.Tile.Route.Controlled.compare_retained
#check KS.Tile.Route.cut_of_level
#print axioms KS.Tile.Route.cut_of_level
#check KS.Tile.Route.match_all
#print axioms KS.Tile.Route.match_all
#check KS.Tile.Route.match_uniform_power
#print axioms KS.Tile.Route.match_uniform_power
#check KS.SpatialFlow.Prepared.value_mesh
#print axioms KS.SpatialFlow.Prepared.value_mesh
#check KS.SpatialFlow.Stencil.Bound.quadraticData
#print axioms KS.SpatialFlow.Stencil.Bound.quadraticData
#check KS.SpatialFlow.heatDerivative
#print axioms KS.SpatialFlow.heatDerivative
#check KS.Tile.Route.pair_data_uniform
#print axioms KS.Tile.Route.pair_data_uniform
#check KS.Tile.Route.sample_links
#print axioms KS.Tile.Route.sample_links
#check KS.PhysicalParameters.Trajectory.fields_of_spatial
#print axioms KS.PhysicalParameters.Trajectory.fields_of_spatial
#check KS.PhysicalParameters.refinement_of_spatial
#print axioms KS.PhysicalParameters.refinement_of_spatial
#check KS.WilsonHeat.gradient_eq
#print axioms KS.WilsonHeat.gradient_eq
#check KS.WilsonHeat.force_X
#print axioms KS.WilsonHeat.force_X
#check KS.WilsonHeat.force_Y
#print axioms KS.WilsonHeat.force_Y
#check KS.WilsonHeat.Motion.square
#print axioms KS.WilsonHeat.Motion.square
#check KS.WilsonHeat.rate_at_peak
#print axioms KS.WilsonHeat.rate_at_peak
#check KS.finite_maximum
#print axioms KS.finite_maximum
#check KS.WilsonHeat.Evolves.maximum
#print axioms KS.WilsonHeat.Evolves.maximum
#check KS.WilsonHeat.wilson_curvature
#print axioms KS.WilsonHeat.wilson_curvature
#check KS.WilsonHeat.braid
#print axioms KS.WilsonHeat.braid
#check KS.WilsonHeat.plus_lap
#print axioms KS.WilsonHeat.plus_lap
#check KS.WilsonHeat.equation
#print axioms KS.WilsonHeat.equation
#check KS.WilsonHeat.Motion.heat
#print axioms KS.WilsonHeat.Motion.heat
#check KS.WilsonHeat.HeatAt.plus_deriv
#print axioms KS.WilsonHeat.HeatAt.plus_deriv
#check KS.WilsonHeat.Second.source
#print axioms KS.WilsonHeat.Second.source
#check KS.WilsonHeat.bound_source
#print axioms KS.WilsonHeat.bound_source
#check KS.WilsonHeat.First.bound_source₁
#print axioms KS.WilsonHeat.First.bound_source₁
#check KS.WilsonHeat.Second.bound_source₂
#print axioms KS.WilsonHeat.Second.bound_source₂
#check KS.affine_maximum
#print axioms KS.affine_maximum
#check KS.WilsonHeat.dissipation
#print axioms KS.WilsonHeat.dissipation
#check KS.WilsonHeat.profile_differential
#print axioms KS.WilsonHeat.profile_differential
#check KS.WilsonHeat.smoothing
#print axioms KS.WilsonHeat.smoothing
#check KS.WilsonHeat.Evolves.preserve
#print axioms KS.WilsonHeat.Evolves.preserve
#check KS.WilsonHeat.Evolves.gradient
#print axioms KS.WilsonHeat.Evolves.gradient
#check KS.WilsonHeat.Evolves.smooth
#print axioms KS.WilsonHeat.Evolves.smooth
#check KS.WilsonHeat.link_distance
#print axioms KS.WilsonHeat.link_distance
#check KS.WilsonHeat.Evolves.window
#print axioms KS.WilsonHeat.Evolves.window
#check KS.WilsonHeat.physical_motion
#print axioms KS.WilsonHeat.physical_motion
#check KS.WilsonHeat.physical_regularity
#print axioms KS.WilsonHeat.physical_regularity
#check KS.WilsonHeat.exact_block
#print axioms KS.WilsonHeat.exact_block
#check KS.WilsonHeat.LinkSlope.block
#print axioms KS.WilsonHeat.LinkSlope.block
#check KS.WilsonHeat.walk_taylor
#print axioms KS.WilsonHeat.walk_taylor
#check KS.WilsonHeat.Second.blockRate
#print axioms KS.WilsonHeat.Second.blockRate
#check KS.WilsonHeat.Motion.block_deriv
#print axioms KS.WilsonHeat.Motion.block_deriv
#check KS.WilsonHeat.rect_right
#print axioms KS.WilsonHeat.rect_right
#check KS.WilsonHeat.rect_up
#print axioms KS.WilsonHeat.rect_up
#check KS.WilsonHeat.rect_linear
#print axioms KS.WilsonHeat.rect_linear
#check KS.WilsonHeat.block_normalized
#print axioms KS.WilsonHeat.block_normalized
#check KS.WilsonHeat.expand_triple
#print axioms KS.WilsonHeat.expand_triple
#check KS.WilsonHeat.average_move
#print axioms KS.WilsonHeat.average_move
#check KS.WilsonHeat.block_minus
#print axioms KS.WilsonHeat.block_minus
#check KS.WilsonHeat.block_wind
#print axioms KS.WilsonHeat.block_wind
#check KS.WilsonHeat.Motion.consistency
#print axioms KS.WilsonHeat.Motion.consistency
#check KS.WilsonHeat.Evolves.consistency
#print axioms KS.WilsonHeat.Evolves.consistency
#check KS.SpatialFlow.Local.law_smooth
#print axioms KS.SpatialFlow.Local.law_smooth
#check KS.SpatialFlow.Local.rate_apply
#print axioms KS.SpatialFlow.Local.rate_apply
#check KS.SpatialFlow.Local.laplace_apply
#print axioms KS.SpatialFlow.Local.laplace_apply
#check KS.SpatialFlow.Local.coeff_zero
#print axioms KS.SpatialFlow.Local.coeff_zero
#check KS.SpatialFlow.Local.flat_second
#print axioms KS.SpatialFlow.Local.flat_second
#check KS.SpatialFlow.Local.stencil_bounded
#print axioms KS.SpatialFlow.Local.stencil_bounded
#check KS.SpatialFlow.Local.stencil_scaled
#print axioms KS.SpatialFlow.Local.stencil_scaled
#check KS.Smooth.ball_fourth
#print axioms KS.Smooth.ball_fourth
#check KS.SpatialFlow.Local.rate_split
#print axioms KS.SpatialFlow.Local.rate_split
#check KS.SpatialFlow.Local.tame_exists
#print axioms KS.SpatialFlow.Local.tame_exists
#check KS.SpatialFlow.Local.Tame.tail_third
#print axioms KS.SpatialFlow.Local.Tame.tail_third
#check KS.SpatialFlow.Local.Tame.quadratic_compare
#print axioms KS.SpatialFlow.Local.Tame.quadratic_compare
#check KS.SpatialFlow.Local.Tame.nonlinear_diff
#print axioms KS.SpatialFlow.Local.Tame.nonlinear_diff
#check KS.SpatialFlow.Local.Tame.nonlinear_gradient
#print axioms KS.SpatialFlow.Local.Tame.nonlinear_gradient
#check KS.WilsonHeat.driven_gauge
#print axioms KS.WilsonHeat.driven_gauge
#check KS.WilsonHeat.Motion.moving
#print axioms KS.WilsonHeat.Motion.moving
#check KS.SpatialFlow.Local.framed_exists
#print axioms KS.SpatialFlow.Local.framed_exists
#check KS.SpatialFlow.Local.Framed.inside
#print axioms KS.SpatialFlow.Local.Framed.inside
#check KS.SpatialFlow.Local.Framed.derivative
#print axioms KS.SpatialFlow.Local.Framed.derivative
#check KS.SpatialFlow.Local.Framed.parabolic
#print axioms KS.SpatialFlow.Local.Framed.parabolic
#check KS.SpatialFlow.Forced.duhamel
#print axioms KS.SpatialFlow.Forced.duhamel
#check KS.SpatialFlow.Prepared.second_later
#print axioms KS.SpatialFlow.Prepared.second_later
#check KS.SpatialFlow.Prepared.second_early
#print axioms KS.SpatialFlow.Prepared.second_early
#check KS.SpatialFlow.Local.scale_threshold
#print axioms KS.SpatialFlow.Local.scale_threshold
#check KS.SpatialFlow.Local.Initial.forcing_bound
#print axioms KS.SpatialFlow.Local.Initial.forcing_bound
#check KS.SpatialFlow.Local.Initial.bootstrap
#print axioms KS.SpatialFlow.Local.Initial.bootstrap
#check KS.SpatialFlow.Local.Initial.evolve
#print axioms KS.SpatialFlow.Local.Initial.evolve
#check KS.SpatialFlow.Local.Early.remainder_estimate
#print axioms KS.SpatialFlow.Local.Early.remainder_estimate
#check KS.SpatialFlow.Local.Early.second
#print axioms KS.SpatialFlow.Local.Early.second
#check KS.SpatialFlow.Local.Early.source_gradient
#print axioms KS.SpatialFlow.Local.Early.source_gradient
#check KS.SpatialFlow.longD_error
#print axioms KS.SpatialFlow.longD_error
#check KS.SpatialFlow.Slope.commutator_para
#print axioms KS.SpatialFlow.Slope.commutator_para
#check KS.SpatialFlow.convError_bound
#print axioms KS.SpatialFlow.convError_bound
#check KS.SpatialFlow.Forced.sampled
#print axioms KS.SpatialFlow.Forced.sampled
#check KS.SpatialFlow.Local.stencil_compare
#print axioms KS.SpatialFlow.Local.stencil_compare
#check KS.SpatialFlow.Local.Tame.remainder_compare
#print axioms KS.SpatialFlow.Local.Tame.remainder_compare
#check KS.SpatialFlow.Local.Early.defect
#print axioms KS.SpatialFlow.Local.Early.defect
#check KS.SpatialFlow.Local.Restart.initial_gap
#print axioms KS.SpatialFlow.Local.Restart.initial_gap
#check KS.SpatialFlow.Local.Restart.identity
#print axioms KS.SpatialFlow.Local.Restart.identity
#check KS.SpatialFlow.Local.Restart.response_integral
#print axioms KS.SpatialFlow.Local.Restart.response_integral
#check KS.SpatialFlow.Local.Restart.control
#print axioms KS.SpatialFlow.Local.Restart.control
#check KS.SpatialFlow.Local.Restart.H10
#print axioms KS.SpatialFlow.Local.Restart.H10
#check KS.SpatialFlow.Local.compare_start
#print axioms KS.SpatialFlow.Local.compare_start
#check KS.SpatialFlow.Local.geometry_threshold
#print axioms KS.SpatialFlow.Local.geometry_threshold
#check KS.SpatialFlow.Local.Geometry.coord_slope
#print axioms KS.SpatialFlow.Local.Geometry.coord_slope
#check KS.SpatialFlow.Local.Geometry.gaugeRate_diff
#print axioms KS.SpatialFlow.Local.Geometry.gaugeRate_diff
#check KS.SpatialFlow.Local.Geometry.relative_bound
#print axioms KS.SpatialFlow.Local.Geometry.relative_bound
#check KS.SpatialFlow.Local.Geometry.reference_rate
#print axioms KS.SpatialFlow.Local.Geometry.reference_rate
#check KS.SpatialFlow.Local.Framed.gap_deriv
#print axioms KS.SpatialFlow.Local.Framed.gap_deriv
#check KS.SpatialFlow.duhamel_restart
#print axioms KS.SpatialFlow.duhamel_restart
#check KS.SpatialFlow.Local.Window.source
#print axioms KS.SpatialFlow.Local.Window.source
#check KS.SpatialFlow.Local.Window.segment
#print axioms KS.SpatialFlow.Local.Window.segment
#check KS.SpatialFlow.Local.Window.iterate
#print axioms KS.SpatialFlow.Local.Window.iterate
#check KS.SpatialFlow.Local.Window.stability
#print axioms KS.SpatialFlow.Local.Window.stability
#check KS.SpatialFlow.Local.rotate_nsmul
#print axioms KS.SpatialFlow.Local.rotate_nsmul
#check KS.SpatialFlow.Local.Geometry.sample_chord
#print axioms KS.SpatialFlow.Local.Geometry.sample_chord
#check KS.SpatialFlow.Local.Geometry.start_gap
#print axioms KS.SpatialFlow.Local.Geometry.start_gap
#check KS.WilsonHeat.LinkSlope.curvature
#print axioms KS.WilsonHeat.LinkSlope.curvature
#check KS.SpatialFlow.Local.Scale.smoothing_short
#print axioms KS.SpatialFlow.Local.Scale.smoothing_short
#check KS.SpatialFlow.Local.Scale.second_power
#print axioms KS.SpatialFlow.Local.Scale.second_power
#check KS.SpatialFlow.Local.Scale.rate_power
#print axioms KS.SpatialFlow.Local.Scale.rate_power
#check KS.SpatialFlow.Local.Scale.cut_short
#print axioms KS.SpatialFlow.Local.Scale.cut_short
#check KS.SpatialFlow.Local.Scale.waiting
#print axioms KS.SpatialFlow.Local.Scale.waiting
#check KS.SpatialFlow.Local.Early.cut_links
#print axioms KS.SpatialFlow.Local.Early.cut_links
#check KS.SpatialFlow.Local.Early.cut_curvature
#print axioms KS.SpatialFlow.Local.Early.cut_curvature
#check KS.SpatialFlow.Local.fine_enough
#print axioms KS.SpatialFlow.Local.fine_enough
#check KS.SpatialFlow.Local.controls_threshold
#print axioms KS.SpatialFlow.Local.controls_threshold
#check KS.SpatialFlow.Local.Early.window
#print axioms KS.SpatialFlow.Local.Early.window
#check KS.SpatialFlow.Local.Restart.cut_gap
#print axioms KS.SpatialFlow.Local.Restart.cut_gap
#check KS.SpatialFlow.Local.compare_physical
#print axioms KS.SpatialFlow.Local.compare_physical
#check KS.SpatialFlow.Local.AlignedPaths.insertion
#print axioms KS.SpatialFlow.Local.AlignedPaths.insertion
#check KS.SpatialFlow.Local.insertion_bound
#print axioms KS.SpatialFlow.Local.insertion_bound
#check KS.SpatialFlow.Local.spatial_estimate
#print axioms KS.SpatialFlow.Local.spatial_estimate
#check KS.PhysicalParameters.spatial_refinement
#print axioms KS.PhysicalParameters.spatial_refinement
#check KS.Model.loop_multiplier
#print axioms KS.Model.loop_multiplier
#check KS.Model.insertionOperator_prod
#print axioms KS.Model.insertionOperator_prod
#check KS.Model.product_trace_ratio
#print axioms KS.Model.product_trace_ratio
#check KS.PhysicalParameters.correlation_refinement
#print axioms KS.PhysicalParameters.correlation_refinement
#check KS.PhysicalParameters.tendsto_trace
#print axioms KS.PhysicalParameters.tendsto_trace
#check KS.PhysicalParameters.theorem_P
#print axioms KS.PhysicalParameters.theorem_P
#check KS.PhysicalParameters.trace_summable
#print axioms KS.PhysicalParameters.trace_summable
#check KS.PhysicalParameters.product_refinement
#print axioms KS.PhysicalParameters.product_refinement
#check KS.PhysicalParameters.covariance_refinement
#print axioms KS.PhysicalParameters.covariance_refinement
#check KS.PhysicalParameters.tendsto_covariance
#print axioms KS.PhysicalParameters.tendsto_covariance
#check KS.PhysicalParameters.covariance_error
#print axioms KS.PhysicalParameters.covariance_error
#check KS.PhysicalParameters.connected_refinement
#print axioms KS.PhysicalParameters.connected_refinement
#check KS.Model.canonical_correlation
#print axioms KS.Model.canonical_correlation
#check KS.Model.correlation_refinement
#print axioms KS.Model.correlation_refinement
#check KS.Model.physical_trace_refinement
#print axioms KS.Model.physical_trace_refinement
#check KS.Model.physical_connected_refinement
#print axioms KS.Model.physical_connected_refinement
#check KS.HasRefinementLimit.sum
#print axioms KS.HasRefinementLimit.sum
#check KS.HasRefinementLimit.prod
#print axioms KS.HasRefinementLimit.prod
#check KS.PhysicalParameters.cumulant_refinement
#print axioms KS.PhysicalParameters.cumulant_refinement
#check KS.PhysicalParameters.tendsto_cumulant
#print axioms KS.PhysicalParameters.tendsto_cumulant
#check KS.jointCumulant_one
#print axioms KS.jointCumulant_one
#check KS.jointCumulant_two
#print axioms KS.jointCumulant_two
#check KS.PhysicalParameters.cumulant_two
#print axioms KS.PhysicalParameters.cumulant_two
#check KS.Model.trace_refinement
#check KS.Model.response_trace_refinement
#check KS.Model.trace_ratio
#print axioms KS.Gibbs.trace_mul
#print axioms KS.Model.insertion_trace
#print axioms KS.Model.gibbs_trace_pos
#print axioms KS.Model.trace_ratio
#print axioms KS.Model.trace_refinement
#print axioms KS.Model.response_trace_refinement
#check KS.Model.spatial_refinement
#check KS.Model.response_refinement
#print axioms KS.Response.of_bounded_tilt
#print axioms KS.Response.q1
#print axioms KS.Response.tv_from_response
#print axioms KS.Model.response_refinement
#print KS.RefinementBound
#check KS.Model.connected_refinement
#check KS.Model.euclidean
#check KS.Model.subdivision
#check KS.transfer_P
#print axioms KS.Energy.exists_continuous_flow
#print axioms KS.Energy.trajectory_unique
#print axioms KS.Energy.Solves.equivariant
#print axioms KS.Hamiltonian.casimir_coeff
#print axioms KS.Hamiltonian.Heat.action
#print axioms KS.Kernel.cycle
#print axioms KS.Transfer.heatDiagonal
#print axioms KS.Hamiltonian.Heat.factorization
#print axioms KS.Model.partition
#print axioms KS.Model.subdivision
#print axioms KS.Model.spatial_refinement
#print axioms KS.Model.connected_refinement
#check KS.Decay.regular_refinements
#check KS.Decay.all_refinements
#check KS.Decay.Phase.Solved.morse
#check KS.assembled_P
#print axioms KS.Decay.flat_reserve
#print axioms KS.Decay.common_rates
#print axioms KS.Decay.gram_all_tori
#print axioms KS.Decay.GramChart.projection
#print axioms KS.Decay.solve_constraint
#print axioms KS.Decay.constraint_derivative
#print axioms KS.Decay.all_refinements
#print axioms KS.Decay.all_functions
#print axioms KS.Decay.uniform_phase
#print axioms KS.Decay.regular_refinements
#print axioms KS.Decay.Controlled.minimum
#print axioms KS.Decay.Phase.Solved.morse
#print axioms KS.Decay.Controlled.local_change_le
#print axioms KS.Decay.Rows.nearIdentity
#print axioms KS.Tent.vertex_alias_sum
#print axioms KS.Tent.link_gram
#print axioms KS.Tent.hodge
#print axioms KS.JetData.uniform
#print axioms KS.JetPair.uniform
#print axioms KS.Microscopic.dyadic
#print axioms KS.Chessboard.BoardHistory.history
#print axioms KS.Regular.ofFineBoard
#print axioms KS.Reconstruction.success_rare_map
#print axioms KS.FlowTransfer.Reference.ofContour
#print axioms KS.FlowTransfer.Sampled.ofTransport
#print axioms KS.FlowTransfer.good
#print axioms KS.Reconstructed.observable
#print axioms KS.HeatFactorization.heatDiagonal
#print axioms KS.Construction.estimates
#print axioms KS.assembled_P
#check KS.theorem_P
#check KS.spectral_P
#check KS.thermal_convergence
#check KS.Estimates.L1
#check KS.Conclusion.absolute_errors
#print axioms KS.theorem_P
#print axioms KS.spectral_P
#print axioms KS.thermal_convergence
#print axioms KS.connected_wilson
#print axioms KS.Locality.resolvent_local
#print axioms KS.Compression.weighted_sum
#print axioms KS.Estimates.L1
#print axioms KS.Conclusion.absolute_errors

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut ns : Array Name := #[]
  let mut modules := 0
  let mut theorems := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`KSRefinement).isPrefixOf m && m != `KSRefinement then
      modules := modules + 1
      for c in d.constants do
        unless c.isUnsafe do ns := ns.push c.name
        if c.isTheorem then theorems := theorems + 1
  for target in #[
      `KS.theorem_P,
      `KS.thermal_convergence,
      `KS.Decay.regular_refinements,
      `KS.assembled_P,
      `KS.Model.spatial_refinement,
      `KS.Model.subdivision,
      `KS.Model.response_refinement,
      `KS.Model.trace_ratio,
      `KS.Model.trace_refinement,
      `KS.Hamiltonian.Poly.selfadjoint,
      `KS.Hamiltonian.Poly.compact,
      `KS.Hamiltonian.Poly.physical_selfadjoint,
      `KS.Hamiltonian.Poly.family,
      `KS.Hamiltonian.Poly.spectrum,
      `KS.Hamiltonian.Poly.Family.generator,
      `KS.Hamiltonian.Poly.Family.strict,
      `KS.Hamiltonian.Poly.heat,
      `KS.PhysicalParameters.exact_trace,
      `KS.PhysicalParameters.subdivision,
      `KS.Hamiltonian.Poly.Graph.in_operator,
      `KS.Hamiltonian.Spectrum.physical_eigen,
      `KS.Hamiltonian.Heat.unique,
      `KS.Model.trace_independent,
      `KS.PhysicalParameters.trace_refinement,
      `KS.PhysicalParameters.response_trace_refinement,
      `KS.Cover.curvature,
      `KS.Cover.tree_compose,
      `KS.Cover.circulation_mass,
      `KS.Cover.box_bijective,
      `KS.Rooted.Hierarchy.exact_product,
      `KS.Rooted.Hierarchy.products,
      `KS.Rooted.Hierarchy.comparison,
      `KS.Cover.GaussianLifts.hierarchy,
      `KS.Cover.GaussianLifts.uniform,
      `KS.Envelope.assignment,
      `KS.Envelope.critical_displacement,
      `KS.Envelope.root_variation,
      `KS.Envelope.coefficients,
      `KS.Rooted.form_bound,
      `KS.Rooted.LiftBound.substitute,
      `KS.Rooted.Hierarchy.Assignment.step,
      `KS.Fiber.G1,
      `KS.Fiber.G1_sum,
      `KS.Fiber.Quadratic.projected_zero,
      `KS.Fiber.Quadratic.G2,
      `KS.Fiber.Quadratic.effective,
      `KS.Slab.hessian_action,
      `KS.Slab.G2,
      `KS.Slab.constraints,
      `KS.Slab.lift_bound,
      `KS.Disk.persist,
      `KS.Strip.denominator,
      `KS.Strip.gram_lower,
      `KS.Strip.system_real,
      `KS.Strip.width_pos,
      `KS.Strip.inverse_holo,
      `KS.Strip.inverse_bound_H2,
      `KS.Strip.lift_real,
      `KS.Strip.summation,
      `KS.Strip.reconstruct_periodic,
      `KS.Brillouin.decay,
      `KS.Slab.physical_eq,
      `KS.Slab.covariant,
      `KS.Slab.kernel_bound,
      `KS.Slab.gradient_bound,
      `KS.Slab.holder,
      `KS.Slab.differences,
      `KS.Slab.G3,
      `KS.Brillouin.inversion,
      `KS.Slab.plane_action,
      `KS.Slab.gauge,
      `KS.Slab.reproduce,
      `KS.Grouping.nested,
      `KS.Block.block_reconstruct,
      `KS.Block.G4,
      `KS.Block.differences,
      `KS.Block.holder,
      `KS.Block.gauge,
      `KS.Block.curvature,
      `KS.Block.lifts,
      `KS.Block.products,
      `KS.Slab.G5,
      `KS.Dyadic.G6,
      `KS.Dyadic.gauge_sum,
      `KS.Dyadic.residual_pair,
      `KS.Dyadic.physical_error,
      `KS.Dyadic.increment_error,
      `KS.Block.derivative_comparison,
      `KS.Block.close,
      `KS.Block.compared,
      `KS.Block.uniform,
      `KS.SlabTime.path_minimum,
      `KS.SlabTime.gap,
      `KS.SlabTime.rooted_comparison,
      `KS.SlabTime.coefficient_probe,
      `KS.SlabTime.coefficient_symmetric,
      `KS.SlabTime.coefficient_comparison,
      `KS.Block.Geometry.diagonal_products,
      `KS.Block.Geometry.gaussian_change,
      `KS.Block.Inputs.identifies,
      `KS.Block.Inputs.pair,
      `KS.Block.Inputs.uniform,
      `KS.Block.Inputs.difference,
      `KS.Block.Inputs.restart,
      `KS.Block.Schedule.decompose,
      `KS.Block.Interaction.unique_path,
      `KS.Block.Interaction.initial,
      `KS.Block.Interaction.comparison,
      `KS.PhysicalParameters.small_aspect,
      `KS.PhysicalParameters.slab_trace,
      `KS.Block.Schedule.quadratic_rule,
      `KS.Block.Schedule.transport_rule,
      `KS.Cluster.Network.estimate,
      `KS.Cluster.Network.local_rule,
      `KS.Cluster.Network.source,
      `KS.Cluster.output_norm,
      `KS.Axial.exp_logQ,
      `KS.Axial.logQ_equivariant,
      `KS.Axial.χ_gauge,
      `KS.Axial.tree_identity,
      `KS.Axial.monomial_uniform,
      `KS.Axial.derivative_cost,
      `KS.Axial.tensor_eq,
      `KS.Block.Diagram.local_rule,
      `KS.Block.System.bounded,
      `KS.Block.System.comparison,
      `KS.Axial.Regular.tree,
      `KS.Axial.Regular.color_le,
      `KS.Grid.sample_lift,
      `KS.Trial.sensitivity,
      `KS.Trial.ShellPair.evaluate,
      `KS.PhysicalParameters.trial_trace,
      `KS.PhysicalParameters.diagram_trace,
      `KS.Trial.prob,
      `KS.Trial.transfer,
      `KS.Trial.rounded,
      `KS.Binary.quotient,
      `KS.Binary.measurable_endpoint,
      `KS.Binary.endpoint_comp,
      `KS.Binary.endpoint_gauge,
      `KS.Binary.endpoint_quotient,
      `KS.Binary.observable_endpoint,
      `KS.Binary.Agree.iterate,
      `KS.Binary.raw_plane,
      `KS.Binary.raw_reflections,
      `KS.Binary.raw_face_gap,
      `KS.Grid.R1,
      `KS.Grid.grouped_R1,
      `KS.Tile.bad_local,
      `KS.Tile.cover_iff,
      `KS.Tile.disseminated,
      `KS.Tile.Layout.energy,
      `KS.Tile.Layout.R2,
      `KS.Tile.Route.boards,
      `KS.Tile.Route.R4,
      `KS.Tile.Route.common_failure,
      `KS.Plane.bad_iff,
      `KS.Plane.endpoint_reflection,
      `KS.Torus.board,
      `KS.Reflection.Faces.Cut.kernel,
      `KS.Tile.Layout.single_board,
      `KS.Tile.Layout.groups,
      `KS.Tile.Layout.R3,
      `KS.Tile.Route.reflections,
      `KS.Tile.Route.unrestricted_R4,
      `KS.Tile.Route.boardLaw,
      `KS.Hamiltonian.Poly.Family.local_error,
      `KS.Hamiltonian.Poly.Family.uniform_kernel,
      `KS.Hamiltonian.Poly.Family.trotter_le,
      `KS.Hamiltonian.Poly.Family.event_limit,
      `KS.Hamiltonian.Poly.Family.free_product,
      `KS.Hamiltonian.Poly.Family.single_inv,
      `KS.RP.Factors.compose,
      `KS.Torus.trotter_factor,
      `KS.Hamiltonian.Heat.reflection_positive,
      `KS.Model.reflection_positive,
      `KS.Model.R3,
      `KS.Model.R4,
      `KS.Model.common_failure,
      `KS.Micro.kernel_bound,
      `KS.Micro.partition_bound,
      `KS.Micro.W_eq,
      `KS.Micro.slab_moment,
      `KS.Model.microscopic,
      `KS.Model.Initial.history,
      `KS.Model.bounded_history,
      `KS.Block.block_extend,
      `KS.SlabTime.extraction,
      `KS.SlabTime.assigned_tree,
      `KS.SlabTime.gaussian_value,
      `KS.SlabTime.colorPower_gauge,
      `KS.Axial.mismatch_word,
      `KS.SlabTime.gaussian_coercivity,
      `KS.Trial.sector_bound,
      `KS.Trial.control,
      `KS.Trial.tiny_volume,
      `KS.Trial.Control.trial_moment,
      `KS.Transport.Endpoint.moment,
      `KS.Trial.Control.regular_moment,
      `KS.Model.retained_moments,
      `KS.Model.uniform_history,
      `KS.Transport.Ratio.density,
      `KS.Tile.Route.stopped_step,
      `KS.Tile.Route.Steps.stopped,
      `KS.Tile.Rules.steps,
      `KS.Tile.Rules.endpoint,
      `KS.Model.grid_tv,
      `KS.Model.grid_power,
      `KS.Transport.Ratio.reverse,
      `KS.Tile.Route.Steps.backward,
      `KS.Tile.Route.Steps.marginal,
      `KS.Model.replay_terminal,
      `KS.Model.replay_comparison,
      `KS.Model.Success.observation,
      `KS.ProductLaw.piDensity,
      `KS.Shell.law_density,
      `KS.Shell.weighted_stein,
      `KS.Shell.thermodynamic,
      `KS.Shell.ibp,
      `KS.Quantile.draw,
      `KS.Shell.coupled_family,
      `KS.Shell.coupling,
      `KS.Shell.clipping,
      `KS.Shell.mixed_moment,
      `KS.Shell.Wick.recursion,
      `KS.Shell.Wick.tilted_recursion,
      `KS.Shell.Approx.increase,
      `KS.Shell.entry_reduction,
      `KS.Shell.radial_step,
      `KS.Shell.Admissible.radial_error,
      `KS.Shell.Pure.insertion,
      `KS.Shell.Pure.test,
      `KS.Shell.Perturbation.admissible,
      `KS.Shell.Pure.pairings,
      `KS.Shell.Perturbation.step,
      `KS.Shell.Perturbation.pure,
      `KS.Shell.Perturbation.insertion,
      `KS.Shell.Perturbation.energy,
      `KS.Shell.Approx.integrate,
      `KS.Shell.Perturbation.logarithm,
      `KS.Shell.fifth_order,
      `KS.Shell.normal_survival,
      `KS.Shell.tilted_box,
      `KS.Shell.Overlap.masses,
      `KS.Shell.Overlap.log_error,
      `KS.Shell.exit_order,
      `KS.Shell.regular_fifth_order,
      `KS.Shell.corrected_law,
      `KS.Shell.Overlap.sample,
      `KS.Shell.regular_draw,
      `KS.Shell.history_inside,
      `KS.Model.compare_blocked,
      `KS.Model.blocked_limit,
      `KS.Model.replay_limit,
      `KS.PhysicalParameters.replay_trace,
      `KS.Trial.first_omission,
      `KS.Axial.restore,
      `KS.Trial.Localized.action_error,
      `KS.Microscopic.Coefficients.log_total,
      `KS.Tile.SeedData.initial,
      `KS.Shell.coefficient_eq,
      `KS.Shell.canonical_fifth_order,
      `KS.Shell.Represents.effective,
      `KS.Tile.StepData.integrate,
      `KS.Tile.Charts.rules,
      `KS.Model.regular_limit,
      `KS.PhysicalParameters.chart_trace,
      `KS.Block.raw_tangent,
      `KS.Binary.Varies.raw_frame,
      `KS.Binary.Varies.child,
      `KS.Binary.commute,
      `KS.Binary.Varies.log_rate,
      `KS.Binary.grouped_local,
      `KS.Binary.physical,
      `KS.Cube.fixed_raw,
      `KS.Cube.ref_regular,
      `KS.Cube.ref_flat,
      `KS.Cube.deviation_bound,
      `KS.Cube.forcing_bound,
      `KS.Cube.box_iff,
      `KS.Cube.domain,
      `KS.Cube.frame_congr,
      `KS.Cube.grid_gauge,
      `KS.Cube.periodic_domain,
      `KS.Cube.tree_haar,
      `KS.Cube.restore_haar,
      `KS.Cube.weighted_free,
      `KS.Cube.trial_forward,
      `KS.Model.tree_split,
      `KS.Stencil.Form.energy,
      `KS.Flat.straight_pulse,
      `KS.Flat.raw_group_grad,
      `KS.Flat.raw_section,
      `KS.Flat.section_tree,
      `KS.Flat.section_shift,
      `KS.Flat.fill_curl,
      `KS.Flat.zero_block,
      `KS.Flat.locate_bijective,
      `KS.Flat.section_energy,
      `KS.Flat.error_energy,
      `KS.Flat.kernel_energy,
      `KS.Flat.matrix_section,
      `KS.Flat.uniform_gram,
      `KS.Flat.uniform_kernel,
      `KS.Flat.uniform_hessian,
      `KS.Binary.Varies.group_rate,
      `KS.Binary.total_group,
      `KS.Flat.hard_rate,
      `KS.Flat.hard_derivative,
      `KS.Flat.plaquette_derivative,
      `KS.Flat.smooth_box,
      `KS.Flat.gaussian_lower,
      `KS.Flat.gaussian_gap,
      `KS.SlabTime.assigned_difference,
      `KS.Flat.cubic_power,
      `KS.Trial.remainder_closed,
      `KS.Flat.trial_bound,
      `KS.Flat.classical_gap,
      `KS.Smooth.density_bound,
      `KS.Trial.root_derivatives,
      `KS.Flat.local_derivatives,
      `KS.Flat.trial_derivatives,
      `KS.Flat.hessian_of_cubic,
      `KS.Flat.constraint_jacobian,
      `KS.Flat.classical_hessian,
      `KS.Flat.derivative_gaps,
      `KS.Flat.twisted_rate,
      `KS.Flat.uniform_near_flat,
      `KS.Flat.variation_size,
      `KS.Flat.variation_change,
      `KS.Flat.section_error,
      `KS.Flat.jacobian_defect,
      `KS.Flat.hard_band,
      `KS.Flat.push_band,
      `KS.Decay.approximate_gram,
      `KS.Flat.small_gram,
      `KS.Flat.jacobian_rows,
      `KS.Flat.difference_rows,
      `KS.Decay.gram_inv_rows,
      `KS.Decay.normal_right,
      `KS.Decay.normal_projection,
      `KS.Flat.orthogonal_rows,
      `KS.Decay.lifted_derivative,
      `KS.Decay.rectify_constraint,
      `KS.Decay.LevelChart.inverse,
      `KS.Decay.LevelChart.solve,
      `KS.Flat.hard_exact,
      `KS.Flat.hard_chart,
      `KS.Flat.HardChart.solution_lipschitz,
      `KS.Flat.hard_solution,
      `KS.Decay.LevelChart.smooth_inverse,
      `KS.Decay.LevelChart.level_smooth,
      `KS.Decay.ExpRows.det_pos,
      `KS.Decay.LevelChart.weight_pos,
      `KS.Flat.HardChart.derivative_rows,
      `KS.Flat.HardChart.derivative_zero,
      `KS.Flat.HardChart.weight_in_y,
      `KS.Decay.LevelChart.rectified_integral,
      `KS.Decay.LevelChart.rectified_lintegral,
      `KS.Decay.exchange_preserving,
      `KS.Decay.normal_coords,
      `KS.Decay.NormalCoords.window_integral,
      `KS.Decay.LevelChart.disintegrate,
      `KS.Decay.LevelChart.coarea,
      `KS.Flat.HardChart.coarea,
      `KS.Flat.HardChart.zero_slice,
      `KS.Cube.linkJac_move,
      `KS.Cube.LinkBox.invariant,
      `KS.Cube.LinkBox.translated,
      `KS.Cube.LinkBox.log_smooth,
      `KS.Cube.colors_volume,
      `KS.Cube.LinkBox.array_integral,
      `KS.Cube.LinkBox.array_log,
      `KS.Decay.LevelChart.extend_continuous,
      `KS.Decay.LevelChart.slice_continuous,
      `KS.Decay.LevelChart.slice_integral,
      `KS.Decay.LevelChart.log_pushforward,
      `KS.PatchDensity.glue,
      `KS.Cube.LinkBox.transfer,
      `KS.Cube.RegularPatch.density,
      `KS.Cube.moving_density,
      `KS.Flat.planted_field,
      `KS.Flat.free_deviation,
      `KS.Flat.PatchSize.reach_inner,
      `KS.Flat.block_radius,
      `KS.Cube.fiber_center,
      `KS.Cube.fiberContent_limit,
      `KS.Flat.BlockRadius.density,
      `KS.Flat.BlockRadius.sharp,
      `KS.Cube.treeWeight_event,
      `KS.Flat.BlockRadius.spacetime,
      `KS.Trial.disintegrate,
      `KS.Trial.uniform_disintegration,
      `KS.Trial.fiberDensity_finite,
      `KS.Trial.fiber_real,
      `KS.Tile.factorized_sliceMass,
      `KS.Tile.FiberExpansion.step,
      `KS.Tile.width_radius,
      `KS.PhysicalParameters.fiber_trace,
      `KS.Flat.hessian_comp,
      `KS.Flat.normalEnergy_hessian,
      `KS.Flat.HardChart.energy_smooth,
      `KS.Flat.HardChart.energy_hessian,
      `KS.Flat.HardChart.identity_hessian,
      `KS.Flat.constrained_gap,
      `KS.Axial.density_tail,
      `KS.Trial.root_tail,
      `KS.Flat.root_decay,
      `KS.Flat.trial_decay,
      `KS.Flat.free_decay,
      `KS.Flat.free_tensor_rows,
      `KS.Flat.free_rows,
      `KS.Flat.free_grad_lipschitz,
      `KS.Trial.density_curvature,
      `KS.Flat.coordinate_cost,
      `KS.Flat.free_gradient,
      `KS.Flat.gradVec_derivative,
      `KS.Flat.HardChart.projected_gradient,
      `KS.Flat.HardChart.critical_kernel,
      `KS.Flat.gradient_origin,
      `KS.Flat.uniform_gradient,
      `KS.Smooth.Parametric.higher,
      `KS.Flat.mixed_continuous,
      `KS.Flat.mixed_bound,
      `KS.Flat.hard_mixed,
      `KS.Flat.hard_derivatives,
      `KS.Flat.hard_slot,
      `KS.Decay.LevelChart.second,
      `KS.Flat.HardChart.hessian_formula,
      `KS.Flat.hard_lipschitz,
      `KS.Flat.jacobian_change_rows,
      `KS.Flat.form_control,
      `KS.Decay.RowControl.inverse,
      `KS.Flat.HardChart.tangent_control,
      `KS.Flat.uniform_pulled,
      `KS.Flat.constrained_rows,
      `KS.Flat.EnergyBounds.hessian_close,
      `KS.Flat.uniform_energy_bounds,
      `KS.Decay.morse_on_segment,
      `KS.Decay.RowControl.velocity,
      `KS.Flat.fine_spectrum,
      `KS.Flat.EnergyBounds.gap,
      `KS.Flat.minimum_scale,
      `KS.Flat.MinimumScale.averaged,
      `KS.Flat.MinimumScale.minimize,
      `KS.Flat.EnergyWell.morse,
      `KS.Flat.uniform_minimum,
      `KS.Flat.identity_minimum,
      `KS.Decay.penalized_gap,
      `KS.Decay.projected_gap,
      `KS.Flat.penalty_rows,
      `KS.Flat.penalty_gap,
      `KS.Cube.transport_square,
      `KS.Flat.base_spin,
      `KS.Flat.rotated_hessian,
      `KS.Flat.pure_penalty,
      `KS.Flat.pure_reference,
      `KS.Smooth.Bound.slice_change,
      `KS.Flat.root_interpolation,
      `KS.Flat.root_agreement,
      `KS.Flat.root_locality,
      `KS.Flat.local_root_decay,
      `KS.Flat.free_locality,
      `KS.Flat.free_entry_locality,
      `KS.Flat.AtFlat.locality,
      `KS.Flat.base_locality,
      `KS.Flat.penalty_locality,
      `KS.Flat.patch_near,
      `KS.Flat.penalty_patch,
      `KS.Flat.large_penalty,
      `KS.Grid.cell_multiple,
      `KS.Flat.fine_mass_repeat,
      `KS.Flat.free_repeat,
      `KS.Flat.penalty_repeat,
      `KS.Flat.uniform_penalty,
      `KS.Flat.classical_reference_gap,
      `KS.Flat.uniform_classical_minimum,
      `KS.Decay.sylvester_gap,
      `KS.Decay.Functions.root,
      `KS.Decay.RootControl.difference,
      `KS.Flat.fine_root_control,
      `KS.Decay.RootControl.smooth,
      `KS.Decay.RootControl.derivative,
      `KS.Flat.segment_smooth,
      `KS.Flat.morse_rows,
      `KS.Flat.morse_slot,
      `KS.Flat.MorseData.root_smooth,
      `KS.Flat.MorseData.derivative_rows,
      `KS.Flat.uniform_minimum_rows,
      `KS.Flat.classical_morse,
      `KS.Flat.MorseData.derivative_slot,
      `KS.Flat.MorseData.forward_derivative,
      `KS.Flat.MorseData.change,
      `KS.Decay.LevelChart.square_solve,
      `KS.Flat.MorseData.solve,
      `KS.Flat.MorseData.inverse_on_ball,
      `KS.Flat.MorseData.log_factor,
      `KS.Flat.classical_coordinates,
      `KS.Decay.log_det_derivative,
      `KS.Decay.PencilRegular.trace_log,
      `KS.Decay.LogBounds.log,
      `KS.Decay.LogBounds.difference,
      `KS.Decay.LogBounds.diagonal_local,
      `KS.Flat.MorseParameters.Valid.trace_log,
      `KS.Flat.MorseParameters.Valid.entry_bound,
      `KS.Flat.MorseCoordinates.gaussian,
      `KS.Decay.OrthogonalSplit.fraction,
      `KS.Decay.SplitLaw.event,
      `KS.Flat.MorseCoordinates.overlap,
      `KS.Flat.MorseData.represents,
      `KS.Cube.selected_split,
      `KS.Cube.selected_mass,
      `KS.Flat.Radii.outer_bound,
      `KS.Flat.background_change,
      `KS.Flat.slice_bounds,
      `KS.Flat.SliceBounds.transfer,
      `KS.Flat.SliceBounds.inside,
      `KS.Flat.SliceBounds.coarse_margin,
      `KS.Flat.SliceBounds.inner,
      `KS.Flat.Radii.density_mass,
      `KS.Flat.SliceBounds.represents,
      `KS.Flat.slice_exponent,
      `KS.Flat.SliceBounds.density_eq,
      `KS.Flat.SliceBounds.represents_of_residual,
      `KS.Cube.treeWeight_pos,
      `KS.Flat.trial_card,
      `KS.Tile.sliceMass_eq,
      `KS.Tile.slice_represents,
      `KS.Flat.rooted_by_power,
      `KS.Flat.rooted_remainder,
      `KS.Trial.ColorInvariant.action,
      `KS.Trial.ColorInvariant.log_tree,
      `KS.Flat.Radii.classical_polynomial,
      `KS.Flat.trim.bound,
      `KS.Flat.trim_bounds,
      `KS.Flat.TrimBounds.exact,
      `KS.Flat.TrimBounds.derivative,
      `KS.Flat.TrimBounds.global_smooth,
      `KS.Tile.chordScale_eq,
      `KS.Tile.common_shell,
      `KS.Flat.InteriorMinimum.stationaryPoint_eq,
      `KS.Tile.ShellChart.center_valid,
      `KS.Tile.ShellChart.step_shell,
      `KS.Tile.StepEstimates.expansion,
      `KS.PhysicalParameters.concrete_trace,
      `KS.Flat.CoordinateBound.rows,
      `KS.Flat.PairBound.coordinates,
      `KS.Flat.shell_rows,
      `KS.Tile.ShellChart.bounded_of_pairs,
      `KS.Flat.HardChart.site_card,
      `KS.Flat.gram_log_bounds,
      `KS.Flat.hard_weight_bound,
      `KS.Tile.SliceRadii.haar_bound,
      `KS.Tile.ShellChart.uniform_values,
      `KS.Tile.ShellChart.uniform_of_pairs,
      `KS.Flat.coordinate_interpolate,
      `KS.Flat.coordinate_swap,
      `KS.Flat.Anchored.iterate,
      `KS.Flat.pair_of_roots,
      `KS.Flat.TrimBounds.global_sum,
      `KS.Tile.ShellChart.tilt_eq,
      `KS.Tile.ShellChart.uniform_of_roots,
      `KS.Flat.trimBox_rows,
      `KS.Flat.TrimBounds.input_rows,
      `KS.Flat.TrimBounds.free_smooth,
      `KS.Flat.TrimBounds.free_rows,
      `KS.Flat.TrimBounds.link_decay,
      `KS.Flat.first_chain,
      `KS.Tile.ShellChart.uniform_free,
      `KS.Tile.ShellChart.uniform_input,
      `KS.Tile.ShellChart.inherited_first,
      `KS.Tile.ShellChart.haar_first,
      `KS.Smooth.AtBound.comp,
      `KS.Smooth.AtBound.succ,
      `KS.Decay.cell_profile,
      `KS.Decay.MatrixJet.mul,
      `KS.Decay.MatrixJet.inverse,
      `KS.Decay.MatrixJet.implicit_bound,
      `KS.Tile.adequate_chart,
      `KS.Tile.ShellChart.solution_bound,
      `KS.Tile.ShellChart.solution_jet,
      `KS.Tile.ShellChart.normal_jet,
      `KS.Flat.free_jet,
      `KS.Flat.hessian_pullback_jet,
      `KS.Tile.ShellChart.energy_jet,
      `KS.Tile.ShellChart.average_jet,
      `KS.Smooth.AtBound.mul_gain,
      `KS.Decay.RootControl.step_jet,
      `KS.Tile.ShellChart.root_jet,
      `KS.Tile.ShellChart.forward_bound,
      `KS.Smooth.interior_jet,
      `KS.Tile.ShellChart.jacobian_jet,
      `KS.Tile.ShellChart.backward_bound,
      `KS.Tile.ShellChart.input_bound,
      `KS.Tile.ShellChart.free_bound,
      `KS.Tile.ShellChart.inherited_control,
      `KS.Tile.ShellChart.haar_control,
      `KS.Tile.ShellChart.uniform_of_diagonal,
      `KS.Smooth.OnFiber.mean_bound,
      `KS.Decay.MatrixJet.log,
      `KS.Decay.RowResponse.log,
      `KS.Tile.ShellChart.correction_control,
      `KS.Tile.ShellChart.morse_control,
      `KS.Tile.ShellChart.diagonal_control,
      `KS.Tile.ShellChart.uniform_perturbation,
      `KS.Tile.uniform_shell,
      `KS.Tile.common_perturbation,
      `KS.Tile.physical_perturbation,
      `KS.PhysicalParameters.uniform_trace,
      `KS.Tile.preliminary_margin,
      `KS.Tile.repeated_margin,
      `KS.PhysicalParameters.grouped_trace,
      `KS.Block.angular_transport,
      `KS.Flat.raw_restore,
      `KS.Flat.curl_restore,
      `KS.Flat.gaussLift_constraint,
      `KS.Flat.gaussLift_curvature,
      `KS.Flat.gaussLift_margin,
      `KS.SlabTime.signal_law,
      `KS.SlabTime.total_signal,
      `KS.SlabTime.total_mixed,
      `KS.SlabTime.assigned_endpoint,
      `KS.SlabTime.IntegralMode.moments,
      `KS.SlabTime.pinned_magnetic,
      `KS.SlabTime.signal_magnetic,
      `KS.SlabTime.plane_magnetic,
      `KS.SlabTime.assigned_spectral,
      `KS.Modes.alias_orthogonal,
      `KS.Modes.parseval_weight,
      `KS.SlabTime.SlabLaw.unique,
      `KS.SlabTime.normalized,
      `KS.SlabTime.power_curl,
      `KS.Modes.full_expansion,
      `KS.Modes.Expansion.micro_action,
      `KS.Modes.micro_minimum,
      `KS.Modes.angular_action,
      `KS.Flat.power_down,
      `KS.Flat.gaussLift_value,
      `KS.Flat.gaussLift_minimum,
      `KS.Flat.gaussLift_quad,
      `KS.Flat.gaussLift_stationary,
      `KS.Flat.gaussLift_euler,
      `KS.Flat.gaussian_kernel_gap,
      `KS.Flat.gaussLift_unique,
      `KS.Flat.gaussLift_pythagoras,
      `KS.Flat.HardChart.multiplier,
      `KS.Tile.ShellChart.equilibrium,
      `KS.Flat.stationary_iff,
      `KS.Flat.Equilibrium.gauge,
      `KS.Flat.invariant_vanish,
      `KS.Flat.Equilibrium.enlarge,
      `KS.Flat.increment_agreement,
      `KS.Flat.local_gradient,
      `KS.Flat.local_multiplier,
      `KS.Flat.flat_hard_error,
      `KS.Flat.flat_grad_error,
      `KS.Cube.recenter_force,
      `KS.Flat.absolute_background,
      `KS.Flat.absolute_gradient,
      `KS.Flat.block_residual,
      `KS.Flat.force_residual,
      `KS.Flat.MatchAt.transpose,
      `KS.Decay.euler_error,
      `KS.Flat.uniform_euler_rows,
      `KS.Flat.EulerRows.stability,
      `KS.Flat.patch_comparison,
      `KS.Flat.FaceBox.chord,
      `KS.Flat.taper_step,
      `KS.Flat.TreePatch.linear_input,
      `KS.Flat.tree_patch,
      `KS.Flat.TreePatch.cutoff,
      `KS.Flat.patch_plaquette,
      `KS.Flat.comparison_radius,
      `KS.Flat.interior_plaquette,
      `KS.Flat.equilibrium_curvature,
      `KS.Tile.ShellChart.minimum_curvature,
      `KS.Tile.sufficient_group,
      `KS.Tile.ShellChart.curvature_gain,
      `KS.Tile.eventual_margin,
      `KS.Block.Schedule.sufficient,
      `KS.PhysicalParameters.localized_trace,
      `KS.Shell.RegularTest.ray_part,
      `KS.Shell.Contraction.step,
      `KS.Shell.PairWord.expand,
      `KS.Shell.PairWord.vertex_le,
      `KS.Shell.Perturbation.formula,
      `KS.Shell.Perturbation.loop_formula,
      `KS.Shell.loopSource_congr,
      `KS.Shell.Perturbation.triangular,
      `KS.Tile.ShellChart.minimum_sum,
      `KS.Tile.ShellChart.jacobian_sum,
      `KS.Tile.ShellChart.root_formula,
      `KS.Tile.ShellChart.uniform_formula,
      `KS.Tile.physical_formula,
      `KS.Tile.physical_local_step,
      `KS.Shell.SpatialJet.shift,
      `KS.Shell.Contraction.next,
      `KS.Shell.PairWord.estimate,
      `KS.Shell.weighted_source,
      `KS.Shell.source_tail,
      `KS.Tile.ShellChart.pair_control,
      `KS.Tile.ShellChart.vertex_control,
      `KS.Tile.ShellChart.pair_tail,
      `KS.Shell.PairWord.contribution_match,
      `KS.Shell.near_comparison,
      `KS.Shell.source_comparison,
      `KS.Shell.TensorMatch.vertex,
      `KS.Flat.ScalarMatch.all,
      `KS.Flat.coordinate_root_compare,
      `KS.Tile.ShellChart.matched_tensors,
      `KS.Tile.ShellChart.pair_comparison,
      `KS.Tile.ShellChart.output_comparison,
      `KS.Tile.Box.copyFine_parts,
      `KS.Tile.Box.alignment_centered,
      `KS.Tile.Box.alignment_rel,
      `KS.Tile.Box.paired_trim,
      `KS.Tile.Box.paired_support,
      `KS.Decay.Transfers.inverse,
      `KS.Decay.Transfers.log,
      `KS.Decay.BoxMap.deep_rows,
      `KS.Tile.Box.Agrees.constraint,
      `KS.Tile.Box.Agrees.transfer,
      `KS.Tile.ShellChart.gram_comparison,
      `KS.Tile.Box.Agrees.section_transfer,
      `KS.Tile.Box.Agrees.kernel_transfer,
      `KS.Decay.LevelChart.interior,
      `KS.Tile.Box.Agrees.solve,
      `KS.Tile.ShellChart.solution_transfer,
      `KS.Tile.Box.Agrees.truncate,
      `KS.Tile.Box.Agrees.partial,
      `KS.Decay.BoxMap.decay_sum,
      `KS.Tile.Box.free_transfer,
      `KS.Tile.Box.rooted_transfer,
      `KS.Decay.InteriorError.jacobian,
      `KS.Tile.Box.hard_control,
      `KS.Tile.Box.HardControl.tangent,
      `KS.Tile.Box.HardControl.logarithm,
      `KS.Tile.ShellChart.gradient_transfer,
      `KS.Flat.MorseCoordinates.gradient,
      `KS.Tile.ShellChart.displacement_from_gradient,
      `KS.Tile.ShellChart.center_transfer,
      `KS.Tile.ShellChart.classical_comparison,
      `KS.Tile.ShellChart.classical_output,
      `KS.Decay.BoxMap.derivative,
      `KS.Tile.ShellChart.hessian_transfer,
      `KS.Tile.ShellChart.average_transfer,
      `KS.Decay.Mixed.square_transfer,
      `KS.Flat.mixed_control,
      `KS.Tile.ShellChart.forward_transfer,
      `KS.Tile.ShellChart.backward_transfer,
      `KS.Tile.ShellChart.jacobian_transfer,
      `KS.Tile.ShellChart.morse_comparison,
      `KS.Tile.ShellChart.input_transfer,
      `KS.Tile.ShellChart.haar_transfer,
      `KS.Tile.ShellChart.correction_transfer,
      `KS.Tile.ShellChart.term_transfer,
      `KS.Tile.ShellChart.matched_data,
      `KS.Tile.ShellChart.output_locality,
      `KS.Decay.Rotation.partial_trace,
      `KS.Decay.Rotation.color_preserves,
      `KS.Shell.rotate_act,
      `KS.Shell.PairWord.rotate_batch,
      `KS.Shell.loopSource_rotate,
      `KS.Decay.Rotation.Carries.projection,
      `KS.Tile.ShellChart.FrameComparison.solution,
      `KS.Tile.ShellChart.FrameComparison.center_eq,
      `KS.Decay.Rotation.Carries.log,
      `KS.Decay.Rotation.Carries.root,
      `KS.Tile.ShellChart.FrameComparison.inverse,
      `KS.Cube.haar_spin,
      `KS.Tile.ShellChart.FrameComparison.potentials,
      `KS.Tile.ShellChart.FrameComparison.site_jacobian,
      `KS.Tile.ShellChart.output_gauge,
      `KS.Tile.ShellChart.gauge_locality,
      `KS.Tile.Box.periodic_read,
      `KS.Tile.Box.frame_read,
      `KS.Tile.Box.tree_small,
      `KS.Tile.ShellChart.cover_control,
      `KS.Tile.ShellChart.CoverControl.limit,
      `KS.Tile.ShellChart.CoverControl.locality,
      `KS.Tile.ShellChart.CoverControl.color,
      `KS.Tile.ShellChart.CoverControl.tree_compare,
      `KS.Tile.logBox_fits,
      `KS.Tile.ShellChart.CoverControl.physical_ray,
      `KS.Axial.near_form,
      `KS.Axial.no_fixed_field,
      `KS.Tile.ShellChart.CoverControl.first_zero,
      `KS.Trial.radial_coefficient,
      `KS.Tile.ShellChart.BackgroundBounds.segment_coefficient,
      `KS.Tile.ShellChart.BackgroundBounds.localized,
      `KS.Tile.assigned_steps,
      `KS.PhysicalParameters.assigned_trace,
      `KS.Block.Schedule.quadratic_at,
      `KS.Tile.ShellChart.sum_slope,
      `KS.Tile.ShellChart.compensated_zero,
      `KS.Tile.ShellChart.compensated_succ,
      `KS.Tile.ShellChart.stationary_gauge,
      `KS.Tile.ShellChart.slope_transfer,
      `KS.Tile.ShellChart.compensation_locality,
      `KS.Tile.ShellChart.stationary_control,
      `KS.Tile.ShellChart.matches_of_stationary,
      `KS.Smooth.AtBound.series,
      `KS.Smooth.interior_limit,
      `KS.Tile.ShellChart.CoverControl.convergence,
      `KS.Tile.ShellChart.CoverControl.background_bounds,
      `KS.Tile.ShellChart.CoverControl.derivative_limit,
      `KS.Tile.ShellChart.CoverControl.periodic_iff,
      `KS.Tile.ShellChart.stationary_tensors,
      `KS.Smooth.AtBound.apply_vanishing,
      `KS.Smooth.implicit_bound,
      `KS.Smooth.selected_bound,
      `KS.Smooth.vertical_hessian,
      `KS.Smooth.minimum_bound,
      `KS.Tile.ShellChart.parameter_center,
      `KS.Tile.ShellChart.cube_center_bound,
      `KS.Tile.ShellChart.center_of_sites,
      `KS.Tile.ShellChart.cube_variation,
      `KS.Tile.ShellChart.compensated_bound,
      `KS.Tile.ShellChart.classical_on_cubes,
      `KS.Decay.parameter_level_solution,
      `KS.Decay.parameter_level,
      `KS.Tile.ShellChart.absolute_bound,
      `KS.Tile.ShellChart.joint_hard,
      `KS.Tile.ShellChart.joint_root,
      `KS.Tile.ShellChart.base_bound,
      `KS.Smooth.EntryBound.inverse,
      `KS.Tile.ShellChart.splitting_bounds,
      `KS.Tile.ShellChart.penalty_bound,
      `KS.Tile.ShellChart.solve_chart,
      `KS.Tile.ShellChart.equation_bound,
      `KS.Tile.ShellChart.solve_bound,
      `KS.Tile.ShellChart.cube_energy,
      `KS.Tile.ShellChart.joint_classical,
      `KS.Tile.ShellChart.center_derivatives,
      `KS.Tile.ShellChart.classical_derivatives,
      `KS.Smooth.OnFiber.bounded_near,
      `KS.Smooth.EntryBound.logarithm,
      `KS.Smooth.EntryBound.squareRoot,
      `KS.Smooth.centered_bound,
      `KS.Tile.ShellChart.average_derivatives,
      `KS.Tile.ShellChart.root_derivatives,
      `KS.Tile.ShellChart.forward_derivatives,
      `KS.Tile.ShellChart.jacobian_derivatives,
      `KS.Tile.ShellChart.shift_derivatives,
      `KS.Tile.ShellChart.argument_graph,
      `KS.Tile.ShellChart.free_graph,
      `KS.Tile.ShellChart.morse_log_derivatives,
      `KS.Tile.ShellChart.correction_derivatives,
      `KS.Tile.ShellChart.gram_root_derivatives,
      `KS.Tile.ShellChart.term_derivatives,
      `KS.Tile.ShellChart.tilt_derivatives,
      `KS.Tile.ShellChart.origin_derivatives,
      `KS.Shell.ray_bound,
      `KS.Shell.word_bound,
      `KS.Shell.loop_parameter_bound,
      `KS.Tile.ShellChart.source_derivatives,
      `KS.Tile.ShellChart.positive_derivatives,
      `KS.Tile.ShellChart.periodic_derivatives,
      `KS.Tile.ShellChart.background_estimate,
      `KS.Tile.ShellChart.stationary_iff,
      `KS.Tile.ShellChart.matches_of_periodic,
      `KS.PhysicalParameters.periodic_trace,
      `KS.Tile.ShellChart.CoverControl.leg_decay,
      `KS.Axial.ProbeDecay.mass,
      `KS.Axial.ProbeDecay.evaluate,
      `KS.Tile.ShellChart.Assignment.TaylorDecay.represents,
      `KS.Tile.ShellChart.CoverControl.represents_color,
      `KS.Tile.ShellChart.stationary_output,
      `KS.Axial.Canonical.same,
      `KS.Rooted.SameTensor.density,
      `KS.Block.Schedule.reweight_diagonal,
      `KS.Block.orbit_iff,
      `KS.Block.Schedule.axial_gaussian,
      `KS.Block.AxialOrbit.change,
      `KS.Block.Interaction.change_density,
      `KS.Block.Schedule.make_room,
      `KS.Block.Schedule.Allows.quadratic_rate,
      `KS.Block.Schedule.Allows.diagonal_rate,
      `KS.Block.MeshRate.solution,
      `KS.Block.Schedule.solve_unique,
      `KS.Block.Schedule.solve_canonical,
      `KS.Block.Schedule.solve_change,
      `KS.Smooth.Subexponential.choose_period,
      `KS.Tile.ShellChart.CoverControl.cubic_error,
      `KS.Tile.ShellChart.CoverControl.normalized_rate,
      `KS.Tile.ShellChart.CoverControl.extracted_rate,
      `KS.Smooth.first_fraction,
      `KS.Smooth.higher_rate,
      `KS.Block.cubic_comparison,
      `KS.Tile.ShellChart.Assignment.ValueRate.derivative,
      `KS.Tile.ShellChart.stationary_rate,
      `KS.Tile.ShellChart.stationary_origin,
      `KS.Block.Interaction.ComparedAt.normalized,
      `KS.Tile.ShellChart.site_comparison,
      `KS.Tile.ShellChart.energy_comparison,
      `KS.Tile.ShellChart.center_comparison,
      `KS.Block.Schedule.Allows.quadratic_compared,
      `KS.Tile.ShellChart.centered_site_comparison,
      `KS.Tile.ShellChart.slope_comparison,
      `KS.Tile.ShellChart.classical_rate,
      `KS.Tile.ShellChart.classical_array_rate,
      `KS.Tile.ShellChart.shifted_hessian,
      `KS.Tile.ShellChart.average_comparison,
      `KS.Tile.ShellChart.root_comparison,
      `KS.Tile.ShellChart.forward_comparison,
      `KS.Tile.ShellChart.shift_comparison,
      `KS.Tile.ShellChart.argument_comparison,
      `KS.Tile.ShellChart.free_comparison,
      `KS.Tile.ShellChart.jacobian_comparison,
      `KS.Tile.ShellChart.log_change,
      `KS.Tile.ShellChart.common_log,
      `KS.Tile.ShellChart.shifted_log_comparison,
      `KS.Tile.ShellChart.hard_log_comparison,
      `KS.Tile.ShellChart.bond_comparison,
      `KS.Tile.ShellChart.inherited_comparison,
      `KS.Tile.ShellChart.term_comparison,
      `KS.Tile.ShellChart.origin_comparison,
      `KS.Tile.ShellChart.tilt_comparison,
      `KS.Shell.loop_change,
      `KS.Tile.ShellChart.pair_ratio_comparison,
      `KS.Tile.ShellChart.positive_rate,
      `KS.Tile.ShellChart.output_array_rate,
      `KS.Tile.ShellChart.compared_output,
      `KS.Tile.ShellChart.charts_compared,
      `KS.Block.InitialJets.start,
      `KS.Block.PartialOrbit.correction,
      `KS.Block.fill_realization,
      `KS.Block.preserve_matched,
      `KS.Block.fill_matched,
      `KS.Block.Interaction.Matched.color,
      `KS.Block.PartialOrbit.advance,
      `KS.Block.InitialJets.reach,
      `KS.Block.MatchedOrbit.periodic,
      `KS.Block.InitialJets.construct,
      `KS.Flat.gaussLift_smul,
      `KS.Tile.ShellChart.linear_equilibrium,
      `KS.Tile.ShellChart.minimum_derivative,
      `KS.Flat.weightedColors_derivative,
      `KS.Flat.density_tangent,
      `KS.Smooth.leading_difference,
      `KS.Tile.ShellChart.density_limit,
      `KS.Tile.ShellChart.higher_limit,
      `KS.Smooth.polynomial_dir,
      `KS.Smooth.Vanishes.corrected,
      `KS.Tile.ShellChart.solve_germ,
      `KS.Tile.ShellChart.density_order,
      `KS.Tile.ShellChart.site_gradient_difference,
      `KS.Tile.ShellChart.center_difference,
      `KS.Tile.ShellChart.same_center,
      `KS.Tile.ShellChart.corrected_difference,
      `KS.Tile.ShellChart.layer_limit,
      `KS.Tile.ShellChart.gaussian_test,
      `KS.Tile.ShellChart.classical_test,
      `KS.Tile.ShellChart.cube_test_limit,
      `KS.Cube.LinkBox.scale_eq,
      `KS.Tile.ShellChart.SameSlice.inputs,
      `KS.Tile.ShellChart.SameSlice.fluctuations,
      `KS.Tile.ShellChart.cube_response,
      `KS.Block.GaussianTangent.law,
      `KS.Block.TransportTangent.law,
      `KS.Block.InitialJets.construct_of_tangents,
      `KS.Tile.ShellChart.probe_limit,
      `KS.Tile.ShellChart.collect_children,
      `KS.Tile.ShellChart.child_evaluation,
      `KS.Tile.ShellChart.transport_limit,
      `KS.Block.physical_response,
      `KS.Block.InitialJets.construct_of_gaussian,
      `KS.SlabTime.probe_quadratic,
      `KS.Tile.ShellChart.probe_independent,
      `KS.Tile.ShellChart.quadratic_probe,
      `KS.SlabTime.signal_nested,
      `KS.SlabTime.assigned_nested,
      `KS.Tile.ShellChart.quadratic_block,
      `KS.Block.physical_gaussian,
      `KS.Block.InitialJets.build_orbit,
      `KS.Block.MatchedOrbit.steps,
      `KS.Trial.raw_same,
      `KS.Microscopic.Start.change,
      `KS.Microscopic.Start.of_seed,
      `KS.Block.MatchedOrbit.rules,
      `KS.Block.Evolution.rules,
      `KS.Block.Schedule.gaussian_input,
      `KS.PhysicalParameters.short_schedule,
      `KS.PhysicalParameters.start_power,
      `KS.PhysicalParameters.orbit_trace,
      `KS.Hamiltonian.Poly.Bond.exchange,
      `KS.Hamiltonian.Poly.Bond.energy_delta,
      `KS.Hamiltonian.Poly.Bond.Bound.comp,
      `KS.Hamiltonian.Poly.Family.heat_exchange,
      `KS.Hamiltonian.Poly.Family.free_displacement,
      `KS.Hamiltonian.Poly.Family.collar,
      `KS.Hamiltonian.Poly.Family.moving_derivative,
      `KS.Hamiltonian.Poly.Family.kernel_sandwich,
      `KS.Hamiltonian.Poly.Family.convolve_limit,
      `KS.Hamiltonian.Poly.Family.integrated_error,
      `KS.Hamiltonian.Poly.Family.compare_parametrix,
      `KS.Hamiltonian.Poly.Family.fifth_profile,
      `KS.Microscopic.SlabTest.onChart,
      `KS.Microscopic.physical_chart,
      `KS.Microscopic.Start.of_local,
      `KS.Microscopic.terminal_integral,
      `KS.Microscopic.concentrate,
      `KS.Microscopic.starts_of_chart,
      `KS.Microscopic.Regular.lap_exp,
      `KS.Microscopic.Regular.graph,
      `KS.Microscopic.cutoff_operator,
      `KS.Microscopic.uniform_time_derivative,
      `KS.Microscopic.LogTime.wave_deriv,
      `KS.Microscopic.LogTime.build,
      `KS.Microscopic.Collar.bound,
      `KS.Microscopic.Collar.regular,
      `KS.Microscopic.Collar.choose,
      `KS.Microscopic.Collar.change_action,
      `KS.Microscopic.Collar.compare,
      `KS.Microscopic.Collar.normLog_deriv,
      `KS.Microscopic.Collar.initial,
      `KS.Microscopic.Collar.gain,
      `KS.Microscopic.Collar.slab,
      `KS.Microscopic.WKB.square_series,
      `KS.Microscopic.WKB.dimensionless,
      `KS.Microscopic.WKB.interior,
      `KS.Microscopic.WKB.Pointwise.localBounds,
      `KS.Microscopic.WKB.Pointwise.gradient,
      `KS.Microscopic.WKB.log_time,
      `KS.Microscopic.WKB.Fields.Bounds.correction,
      `KS.Microscopic.WKB.Fields.test,
      `KS.Microscopic.WKB.Fields.kernel_log,
      `KS.Microscopic.WKB.Fields.log_periodic,
      `KS.Microscopic.WKB.Identified.log_error,
      `KS.Microscopic.WKB.start_of_width,
      `KS.Microscopic.WKB.start,
      `KS.Microscopic.Path.Slope.recover,
      `KS.Microscopic.Path.Pair.force_bound,
      `KS.Microscopic.Path.step_sub,
      `KS.Microscopic.Path.Window.exists,
      `KS.Microscopic.Path.Solves.unique,
      `KS.Microscopic.Path.Solves.iterate,
      `KS.Microscopic.Path.window,
      `KS.Microscopic.Path.project,
      `KS.Microscopic.Path.Solves.unit,
      `KS.Microscopic.Path.Solves.endpoints,
      `KS.Microscopic.Path.Solves.speed_le,
      `KS.Microscopic.Path.Solves.free,
      `KS.Microscopic.Path.scaled_position,
      `KS.Microscopic.Path.Window.restrict,
      `KS.Microscopic.Path.reference_solves,
      `KS.Microscopic.Path.quadratic_velocity,
      `KS.Microscopic.Path.quadratic_path,
      `KS.Microscopic.Path.Window.composition,
      `KS.Microscopic.Path.Window.final_speed,
      `KS.Smooth.half_inverse,
      `KS.Smooth.contract_bound,
      `KS.Microscopic.Path.Within.run_jet,
      `KS.Microscopic.Path.Within.location,
      `KS.Microscopic.Path.magnetic_deriv,
      `KS.Microscopic.Path.magnetic_base,
      `KS.Microscopic.Path.Critical.conservation,
      `KS.Microscopic.Path.Critical.first_variation,
      `KS.Microscopic.Path.terminal_deriv,
      `KS.Microscopic.Path.action_time,
      `KS.Microscopic.Path.action_endpoint,
      `KS.Microscopic.Path.Within.hamilton,
      `KS.Microscopic.Path.Within.drive_bound,
      `KS.Microscopic.Path.Along.compose,
      `KS.Microscopic.Path.averaging_identity,
      `KS.Microscopic.Path.Safe.shorter,
      `KS.Microscopic.Path.Within.pull_jet,
      `KS.Microscopic.Path.Good.first_bound,
      `KS.Microscopic.Path.Good.next_bound,
      `KS.Microscopic.Path.Good.first_transport,
      `KS.Microscopic.Path.Good.next_transport,
      `KS.Microscopic.Path.Within.component_jet,
      `KS.Microscopic.Path.Good.transport,
      `KS.Microscopic.Path.diagonal_component,
      `KS.Microscopic.Path.divergence_diag,
      `KS.Microscopic.Path.layers_good,
      `KS.Microscopic.Path.initial_ray,
      `KS.Microscopic.Path.higher_ray,
      `KS.Microscopic.Path.coeff_origin,
      `KS.Microscopic.Path.Safe.coeff_time,
      `KS.Microscopic.Path.Safe.transport,
      `KS.Microscopic.Path.free_action,
      `KS.Microscopic.Path.Within.integrated,
      `KS.Microscopic.Path.action_correction,
      `KS.Microscopic.Path.Within.faceTerm_jet,
      `KS.Microscopic.Path.Within.correction_sum,
      `KS.Microscopic.Path.TimeSmooth.restriction,
      `KS.Microscopic.Path.admissible,
      `KS.Microscopic.Path.Interior.transport,
      `KS.Microscopic.Path.Interior.action_bound,
      `KS.Microscopic.Path.column_jet,
      `KS.Microscopic.Path.physical_second,
      `KS.Microscopic.Path.Columns.change,
      `KS.Microscopic.Path.Estimates.test,
      `KS.Microscopic.Path.AllPeriods.uniform,
      `KS.Microscopic.Path.AllPeriods.start,
      `KS.Microscopic.Path.Fits.equal,
      `KS.Microscopic.Path.Match.iterates,
      `KS.Microscopic.Path.Match.velocity,
      `KS.Microscopic.Path.Match.location,
      `KS.Microscopic.Path.Match.pull_near,
      `KS.Microscopic.Path.Zone.shorter,
      `KS.Microscopic.Path.margin,
      `KS.Microscopic.Path.NearData.adjust,
      `KS.Microscopic.Path.Local.approximate,
      `KS.Microscopic.Path.Local.direction,
      `KS.Microscopic.Path.Local.left,
      `KS.Microscopic.Path.seed_local,
      `KS.Microscopic.Path.Local.first,
      `KS.Microscopic.Path.Local.next,
      `KS.Microscopic.Path.first_local,
      `KS.Microscopic.Path.Local.far_jet,
      `KS.Microscopic.Path.growth_sum,
      `KS.Microscopic.Path.Local.columns,
      `KS.Microscopic.Path.compare_sites,
      `KS.Microscopic.Path.Local.sum_left,
      `KS.Microscopic.Path.source_local,
      `KS.Microscopic.Path.siteTotal_local,
      `KS.Microscopic.Path.layer_local,
      `KS.Microscopic.Path.normalized_columns,
      `KS.Microscopic.Path.normalized_finite,
      `KS.Microscopic.Path.Match.correction_change,
      `KS.Microscopic.Path.face_local,
      `KS.Microscopic.Path.correction_columns,
      `KS.Microscopic.Path.estimates,
      `KS.Microscopic.Path.uniform_test,
      `KS.Microscopic.Path.uniform,
      `KS.Microscopic.Path.start_identified,
      `KS.PhysicalParameters.microscopic_schedule,
      `KS.PhysicalParameters.identified_power,
      `KS.PhysicalParameters.identified_trace,
      `KS.Microscopic.Path.kernel_profile,
      `KS.Microscopic.Path.short_kernel,
      `KS.Microscopic.Path.Within.spin_run,
      `KS.Microscopic.Path.layer_invariant,
      `KS.Microscopic.Path.density_local,
      `KS.Microscopic.Path.slab_balance,
      `KS.Microscopic.Path.slab_gauge,
      `KS.Microscopic.Path.slab_decay,
      `KS.Tile.ShellChart.direct_balance,
      `KS.Tile.ShellChart.stationary_balance,
      `KS.Microscopic.Path.slab_derivatives,
      `KS.Microscopic.Path.slab_control,
      `KS.Microscopic.Path.slab_identified,
      `KS.Microscopic.Path.microscopic_identification,
      `KS.Microscopic.Path.tangent_test,
      `KS.Microscopic.Path.Maxwell.rates,
      `KS.Microscopic.Path.wave_maxwell,
      `KS.Microscopic.Path.probe_limit_energy,
      `KS.Microscopic.Path.wave_value,
      `KS.Microscopic.Path.quadratic_test,
      `KS.Microscopic.Path.initial_data,
      `KS.Microscopic.Path.initial_orbit,
      `KS.PhysicalParameters.trajectory_exists,
      `KS.PhysicalParameters.Trajectory.rules,
      `KS.PhysicalParameters.Trajectory.failure,
      `KS.PhysicalParameters.Trajectory.refinement,
      `KS.PhysicalParameters.blocked_power,
      `KS.Gauge.sample_separated,
      `KS.Gauge.boundary_pole,
      `KS.Gauge.extend_rim,
      `KS.Gauge.extend_edges,
      `KS.Gauge.axial_cell,
      `KS.Gauge.fill_cell,
      `KS.Gauge.Row.on_side,
      `KS.Gauge.Tiling.contains_edge,
      `KS.Gauge.Tiling.advance_small,
      `KS.Gauge.skeleton_bound,
      `KS.Gauge.periodic_cells,
      `KS.Gauge.small_box,
      `KS.Gauge.small_gauge,
      `KS.Gauge.chord_angle,
      `KS.Gauge.global_small_gauge,
      `KS.Reconstruction.open_selection,
      `KS.Reconstruction.choose_frame,
      `KS.Reconstruction.initial_choice,
      `KS.Reconstruction.Selection.rescale,
      `KS.Reconstruction.initial_connection,
      `KS.Model.replay_kept,
      `KS.PhysicalParameters.Trajectory.replay_support,
      `KS.PhysicalParameters.Trajectory.replay_initial,
      `KS.Shell.common_tv,
      `KS.Shell.Overlap.clip_tv,
      `KS.Shell.LocalSlope.bound,
      `KS.Shell.clipped_coupling,
      `KS.Shell.Overlap.clipped_draw,
      `KS.Shell.Overlap.shrinking_draw,
      `KS.Shell.Perturbation.slope_change,
      `KS.Shell.uniform_draw,
      `KS.Smooth.interior_family,
      `KS.Tile.ShellChart.tilt_first_zero,
      `KS.Tile.ShellChart.potential_first_zero,
      `KS.Tile.ShellChart.axis_slope_locality,
      `KS.Tile.ShellChart.cube_slope_bounds,
      `KS.Tile.ShellChart.small_slope,
      `KS.Tile.ShellChart.potential_slope,
      `KS.Tile.ShellChart.chart_draw,
      `KS.Flat.TrimBounds.decode,
      `KS.Flat.TrimBounds.overlap,
      `KS.Tile.ShellChart.physical_overlap,
      `KS.Tile.ShellChart.physical_draw,
      `KS.Flat.BlockRadius.open_density,
      `KS.Cube.selected_event,
      `KS.Transport.EventDensity.conditional_map,
      `KS.Flat.BlockRadius.aligned_events,
      `KS.Trial.event_density,
      `KS.Trial.backward_law,
      `KS.Tile.Route.Steps.forward_ac,
      `KS.Tile.Route.Steps.reverse_law,
      `KS.Decay.Rotation.lintegral_op,
      `KS.Tile.ShellChart.FrameComparison.selected,
      `KS.Tile.ShellChart.GaugePair.links,
      `KS.Tile.ShellChart.GaugePair.density,
      `KS.Tile.ShellChart.GaugePair.free_map,
      `KS.Tile.ShellChart.GaugePair.normalized,
      `KS.Tile.ShellChart.GaugePair.transfer,
      `KS.Tile.ShellChart.gauge_pair_radius,
      `KS.Tile.ShellChart.step_bound,
      `KS.Tile.drawCost_le,
      `KS.Tile.common_recovery,
      `KS.Tile.recovery_bounds,
      `KS.Tile.Route.Steps.recovered,
      `KS.PhysicalParameters.Trajectory.replay_draws,
      `KS.Transport.Score.fiber_compare,
      `KS.Transport.replace_preserving,
      `KS.Transport.remaining_integral,
      `KS.Tile.Route.chance_integral,
      `KS.Tile.Route.Steps.exact_endpoint,
      `KS.Tile.Route.Tracking.step,
      `KS.Tile.Route.Tracking.transfer,
      `KS.Tile.Route.sum_envelope,
      `KS.Tile.Route.clipping_tail,
      `KS.Tile.Route.overflow_tail,
      `KS.Tile.Route.Tracking.tail,
      `KS.Model.unsuccessful_measurable,
      `KS.PhysicalParameters.Trajectory.tracking_bound,
      `KS.PhysicalParameters.Trajectory.histories_of_normals,
      `KS.PhysicalParameters.Trajectory.refinement_of_normals,
      `KS.Smooth.displaced_bound,
      `KS.Tile.ShellChart.displaced_average,
      `KS.Tile.ShellChart.displaced_forward,
      `KS.Tile.ShellChart.displaced_shift,
      `KS.Tile.ShellChart.displaced_free_graph,
      `KS.Tile.ShellChart.displaced_angles,
      `KS.Smooth.ball_cubic,
      `KS.Smooth.coefficient_tail,
      `KS.Tile.ShellChart.reconstruction_locality,
      `KS.Tile.ShellChart.angle_locality,
      `KS.Tile.ShellChart.angle_bounds,
      `KS.Tile.ShellChart.local_derivatives,
      `KS.Tile.ShellChart.local_approximation,
      `KS.Tile.ShellChart.taylor_control,
      `KS.Tile.ShellChart.truncation_bound,
      `KS.Tile.ShellChart.weighted_rows,
      `KS.Tile.ShellChart.first_sum,
      `KS.Tile.ShellChart.second_sum,
      `KS.Smooth.SeparateGerm.second,
      `KS.Reconstruction.bilinear_integrable,
      `KS.Tile.ShellChart.taylor_spin,
      `KS.Tile.ShellChart.second_centered,
      `KS.Tile.ShellChart.quadratic_centered,
      `KS.Tile.ShellChart.restoration_angles,
      `KS.Tile.ShellChart.restoration_inverse,
      `KS.Tile.ShellChart.TaylorControl.restored,
      `KS.Tile.ShellChart.TaylorControl.perturbed,
      `KS.Flat.liftPotential_grad,
      `KS.Flat.liftPotential_rows,
      `KS.Flat.liftPotential_period,
      `KS.Tile.ShellChart.first_background,
      `KS.Tile.ShellChart.first_commensurate,
      `KS.Tile.ShellChart.first_interpolation,
      `KS.Block.prolong_one,
      `KS.Block.prolong_comp,
      `KS.Block.prolong_constant,
      `KS.Flat.physical_rows,
      `KS.Tile.ShellChart.gauge_control,
      `KS.Cube.adjust_first,
      `KS.Cube.adjustSecond_spin,
      `KS.Smooth.substitute_cubic,
      `KS.Tile.ShellChart.adjustedFirst_split,
      `KS.Tile.ShellChart.adjusted_control,
      `KS.Tile.ShellChart.AdjustedControl.replay,
      `KS.Tile.ShellChart.AdjustedControl.perturbed,
      `KS.Tile.ShellChart.adjustedSecond_color,
      `KS.Tile.ShellChart.noise_half,
      `KS.Tile.ShellChart.adjusted_centered,
      `KS.Tile.ShellChart.adjusted_rows,
      `KS.Tile.ShellChart.AdjustedRows.noise,
      `KS.Tile.ShellChart.adjustedSecond_sum,
      `KS.Tile.grouped_adjustment,
      `KS.Reconstruction.interpolate_comp,
      `KS.Reconstruction.interpolate_le,
      `KS.Tile.Route.gaussian_update,
      `KS.Tile.Route.quadratic_step,
      `KS.Tile.Route.successor_represents,
      `KS.Tile.Route.step_expansion,
      `KS.Tile.Route.duhamel,
      `KS.Tile.Route.gaussian_size,
      `KS.Tile.Route.JointSize.residual_step,
      `KS.Tile.Route.budget_exists,
      `KS.Tile.Route.Segment.stable,
      `KS.Tile.Route.Segment.t3,
      `KS.Tile.Route.segment_tracking,
      `KS.Tile.Route.RepresentsSegment.discrepancy,
      `KS.PhysicalParameters.Trajectory.normals_of_fields,
      `KS.PhysicalParameters.Trajectory.refinement_of_fields,
      `KS.Tile.Route.flatten_preserves,
      `KS.Tile.Route.gaussian_rotate,
      `KS.Tile.Route.source_centered,
      `KS.Tile.Route.quadratic_centered,
      `KS.Tile.Route.ColorForm.same_color,
      `KS.Tile.Route.coeff_sum,
      `KS.Shell.Chaos.linear_even,
      `KS.Shell.Chaos.form_stein,
      `KS.Shell.Chaos.quadratic_even,
      `KS.Shell.Chaos.quadratic_tail,
      `KS.Tile.Route.linear_test,
      `KS.Tile.Route.ColorForm.test,
      `KS.Tile.Route.simultaneous,
      `KS.Reconstruction.Averaging.averaged_squares,
      `KS.Reconstruction.Averaging.averaged_product,
      `KS.Reconstruction.Spatial.Family.interpolate,
      `KS.Reconstruction.Spatial.Family.noise,
      `KS.Reconstruction.Spatial.Family.response,
      `KS.Reconstruction.Spatial.Family.matrix,
      `KS.Tile.Route.kernels_exist,
      `KS.Tile.Route.linear_part_family,
      `KS.Tile.Route.pair_part_family,
      `KS.Tile.Route.pair_color,
      `KS.Tile.Route.split_field,
      `KS.Tile.Route.Controlled.residual_le,
      `KS.Tile.Route.pair_series,
      `KS.Tile.Route.bracket_series,
      `KS.Reconstruction.Averaging.Profile.smooth,
      `KS.Tile.Route.linear_bound,
      `KS.Tile.Route.linear_cut_bound,
      `KS.Tile.Route.pair_band_bound,
      `KS.Tile.Route.product_bound,
      `KS.Tile.Route.gaussian_moment,
      `KS.Tile.Route.cut_moment,
      `KS.Tile.Route.pair_moment,
      `KS.Tile.Route.bracket_moment,
      `KS.Tile.Route.Moment.tail,
      `KS.Reconstruction.Walk.forward_contract,
      `KS.Reconstruction.Walk.forward_gradient,
      `KS.SpatialHeat.heat_add,
      `KS.SpatialHeat.heat_deriv,
      `KS.SpatialHeat.heat_contract,
      `KS.SpatialHeat.word_heat,
      `KS.SpatialHeat.torus_est,
      `KS.SpatialHeat.heat_kernel,
      `KS.Maximal.plane_bound,
      `KS.Maximal.MeanBound.integral,
      `KS.Maximal.weighted_path,
      `KS.Maximal.time_bound,
      `KS.SpatialHeat.rate_eq,
      `KS.SpatialHeat.evolve_deriv,
      `KS.Maximal.HeatBounds.moment,
      `KS.Tile.Route.Readout.Tests.uniform,
      `KS.Tile.Route.gaussian_uniform,
      `KS.Tile.Route.cut_uniform,
      `KS.Tile.Route.pair_uniform,
      `KS.Maximal.double_slack,
      `KS.Maximal.DoubleData.maximum,
      `KS.Tile.Route.gaussian_products,
      `KS.Maximal.DoubleData.bracket,
      `KS.Tile.Route.bracket_uniform,
      `KS.SpatialHeat.Control.word_product,
      `KS.SpatialHeat.Control.product_error,
      `KS.Tile.Route.correction_uniform,
      `KS.Tile.Route.physical_product_uniform,
      `KS.Tile.Route.physical_cut_uniform,
      `KS.SpatialHeat.compare_path,
      `KS.SpatialHeat.triangle_center,
      `KS.SpatialHeat.defect_high,
      `KS.SpatialHeat.restrict_laplace,
      `KS.SpatialHeat.Gradient.compare,
      `KS.SpatialHeat.Gradient.compare_near,
      `KS.Block.StepBound.average,
      `KS.Block.block_prolong,
      `KS.Reconstruction.interpolate_steps,
      `KS.Reconstruction.retained_average,
      `KS.Reconstruction.retained_compare,
      `KS.Tile.Route.pairBand_size,
      `KS.Tile.Route.Controlled.size,
      `KS.Tile.Route.Controlled.compare_retained,
      `KS.Tile.Route.cut_of_level,
      `KS.Tile.Route.match_all,
      `KS.Tile.Route.match_uniform_power,
      `KS.SpatialFlow.Prepared.value_mesh,
      `KS.SpatialFlow.Stencil.Bound.quadraticData,
      `KS.SpatialFlow.heatDerivative,
      `KS.Tile.Route.pair_data_uniform,
      `KS.Tile.Route.sample_links,
      `KS.PhysicalParameters.Trajectory.fields_of_spatial,
      `KS.PhysicalParameters.refinement_of_spatial,
      `KS.WilsonHeat.gradient_eq,
      `KS.WilsonHeat.force_X,
      `KS.WilsonHeat.force_Y,
      `KS.WilsonHeat.Motion.square,
      `KS.WilsonHeat.rate_at_peak,
      `KS.finite_maximum,
      `KS.WilsonHeat.Evolves.maximum,
      `KS.WilsonHeat.wilson_curvature,
      `KS.WilsonHeat.braid,
      `KS.WilsonHeat.plus_lap,
      `KS.WilsonHeat.equation,
      `KS.WilsonHeat.Motion.heat,
      `KS.WilsonHeat.HeatAt.plus_deriv,
      `KS.WilsonHeat.Second.source,
      `KS.WilsonHeat.bound_source,
      `KS.WilsonHeat.First.bound_source₁,
      `KS.WilsonHeat.Second.bound_source₂,
      `KS.affine_maximum,
      `KS.WilsonHeat.dissipation,
      `KS.WilsonHeat.profile_differential,
      `KS.WilsonHeat.smoothing,
      `KS.WilsonHeat.Evolves.preserve,
      `KS.WilsonHeat.Evolves.gradient,
      `KS.WilsonHeat.Evolves.smooth,
      `KS.WilsonHeat.link_distance,
      `KS.WilsonHeat.Evolves.window,
      `KS.WilsonHeat.physical_motion,
      `KS.WilsonHeat.physical_regularity,
      `KS.WilsonHeat.exact_block,
      `KS.WilsonHeat.LinkSlope.block,
      `KS.WilsonHeat.walk_taylor,
      `KS.WilsonHeat.Second.blockRate,
      `KS.WilsonHeat.Motion.block_deriv,
      `KS.WilsonHeat.rect_right,
      `KS.WilsonHeat.rect_up,
      `KS.WilsonHeat.rect_linear,
      `KS.WilsonHeat.block_normalized,
      `KS.WilsonHeat.expand_triple,
      `KS.WilsonHeat.average_move,
      `KS.WilsonHeat.block_minus,
      `KS.WilsonHeat.block_wind,
      `KS.WilsonHeat.Motion.consistency,
      `KS.WilsonHeat.Evolves.consistency,
      `KS.SpatialFlow.Local.law_smooth,
      `KS.SpatialFlow.Local.rate_apply,
      `KS.SpatialFlow.Local.laplace_apply,
      `KS.SpatialFlow.Local.coeff_zero,
      `KS.SpatialFlow.Local.flat_second,
      `KS.SpatialFlow.Local.stencil_bounded,
      `KS.SpatialFlow.Local.stencil_scaled,
      `KS.Smooth.ball_fourth,
      `KS.SpatialFlow.Local.rate_split,
      `KS.SpatialFlow.Local.tame_exists,
      `KS.SpatialFlow.Local.Tame.tail_third,
      `KS.SpatialFlow.Local.Tame.quadratic_compare,
      `KS.SpatialFlow.Local.Tame.nonlinear_diff,
      `KS.SpatialFlow.Local.Tame.nonlinear_gradient,
      `KS.WilsonHeat.driven_gauge,
      `KS.WilsonHeat.Motion.moving,
      `KS.SpatialFlow.Local.framed_exists,
      `KS.SpatialFlow.Local.Framed.inside,
      `KS.SpatialFlow.Local.Framed.derivative,
      `KS.SpatialFlow.Local.Framed.parabolic,
      `KS.SpatialFlow.Forced.duhamel,
      `KS.SpatialFlow.Prepared.second_later,
      `KS.SpatialFlow.Prepared.second_early,
      `KS.SpatialFlow.Local.scale_threshold,
      `KS.SpatialFlow.Local.Initial.forcing_bound,
      `KS.SpatialFlow.Local.Initial.bootstrap,
      `KS.SpatialFlow.Local.Initial.evolve,
      `KS.SpatialFlow.Local.Early.remainder_estimate,
      `KS.SpatialFlow.Local.Early.second,
      `KS.SpatialFlow.Local.Early.source_gradient,
      `KS.SpatialFlow.longD_error,
      `KS.SpatialFlow.Slope.commutator_para,
      `KS.SpatialFlow.convError_bound,
      `KS.SpatialFlow.Forced.sampled,
      `KS.SpatialFlow.Local.stencil_compare,
      `KS.SpatialFlow.Local.Tame.remainder_compare,
      `KS.SpatialFlow.Local.Early.defect,
      `KS.SpatialFlow.Local.Restart.initial_gap,
      `KS.SpatialFlow.Local.Restart.identity,
      `KS.SpatialFlow.Local.Restart.response_integral,
      `KS.SpatialFlow.Local.Restart.control,
      `KS.SpatialFlow.Local.Restart.H10,
      `KS.SpatialFlow.Local.compare_start,
      `KS.SpatialFlow.Local.geometry_threshold,
      `KS.SpatialFlow.Local.Geometry.coord_slope,
      `KS.SpatialFlow.Local.Geometry.gaugeRate_diff,
      `KS.SpatialFlow.Local.Geometry.relative_bound,
      `KS.SpatialFlow.Local.Geometry.reference_rate,
      `KS.SpatialFlow.Local.Framed.gap_deriv,
      `KS.SpatialFlow.duhamel_restart,
      `KS.SpatialFlow.Local.Window.source,
      `KS.SpatialFlow.Local.Window.segment,
      `KS.SpatialFlow.Local.Window.iterate,
      `KS.SpatialFlow.Local.Window.stability,
      `KS.SpatialFlow.Local.rotate_nsmul,
      `KS.SpatialFlow.Local.Geometry.sample_chord,
      `KS.SpatialFlow.Local.Geometry.start_gap,
      `KS.WilsonHeat.LinkSlope.curvature,
      `KS.SpatialFlow.Local.Scale.smoothing_short,
      `KS.SpatialFlow.Local.Scale.second_power,
      `KS.SpatialFlow.Local.Scale.rate_power,
      `KS.SpatialFlow.Local.Scale.cut_short,
      `KS.SpatialFlow.Local.Scale.waiting,
      `KS.SpatialFlow.Local.Early.cut_links,
      `KS.SpatialFlow.Local.Early.cut_curvature,
      `KS.SpatialFlow.Local.fine_enough,
      `KS.SpatialFlow.Local.controls_threshold,
      `KS.SpatialFlow.Local.Early.window,
      `KS.SpatialFlow.Local.Restart.cut_gap,
      `KS.SpatialFlow.Local.compare_physical,
      `KS.SpatialFlow.Local.AlignedPaths.insertion,
      `KS.SpatialFlow.Local.insertion_bound,
      `KS.SpatialFlow.Local.spatial_estimate,
      `KS.PhysicalParameters.spatial_refinement,
      `KS.Model.loop_multiplier,
      `KS.Model.insertionOperator_prod,
      `KS.Model.product_trace_ratio,
      `KS.PhysicalParameters.correlation_refinement,
      `KS.PhysicalParameters.tendsto_trace,
      `KS.PhysicalParameters.theorem_P,
      `KS.PhysicalParameters.trace_summable,
      `KS.PhysicalParameters.product_refinement,
      `KS.PhysicalParameters.covariance_refinement,
      `KS.PhysicalParameters.tendsto_covariance,
      `KS.PhysicalParameters.covariance_error,
      `KS.PhysicalParameters.connected_refinement,
      `KS.Model.canonical_correlation,
      `KS.Model.correlation_refinement,
      `KS.Model.physical_trace_refinement,
      `KS.Model.physical_connected_refinement,
      `KS.HasRefinementLimit.sum,
      `KS.HasRefinementLimit.prod,
      `KS.PhysicalParameters.cumulant_refinement,
      `KS.PhysicalParameters.tendsto_cumulant,
      `KS.jointCumulant_one,
      `KS.jointCumulant_two,
      `KS.PhysicalParameters.cumulant_two,
      `KS.Model.response_trace_refinement] do
    unless ns.contains target do
      throwError "Missing safe declaration {target} in project module data"
  let go : CollectAxioms.M Unit := ns.forM CollectAxioms.collect
  let (_, s) := (go.run env).run {}
  for a in s.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo m!"Checked {ns.size} safe declarations, including generated declarations and {theorems} theorem entries, across {modules} modules. Axioms used {s.axioms}"
