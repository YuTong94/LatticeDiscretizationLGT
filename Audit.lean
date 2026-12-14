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
  unless ns.contains `KS.theorem_P && ns.contains `KS.thermal_convergence &&
      ns.contains `KS.Decay.regular_refinements && ns.contains `KS.assembled_P &&
      ns.contains `KS.Model.spatial_refinement && ns.contains `KS.Model.subdivision &&
      ns.contains `KS.Model.response_refinement && ns.contains `KS.Model.trace_ratio &&
      ns.contains `KS.Model.trace_refinement && ns.contains `KS.Hamiltonian.Poly.selfadjoint &&
      ns.contains `KS.Hamiltonian.Poly.compact &&
      ns.contains `KS.Hamiltonian.Poly.physical_selfadjoint &&
      ns.contains `KS.Hamiltonian.Poly.family &&
      ns.contains `KS.Hamiltonian.Poly.spectrum &&
      ns.contains `KS.Hamiltonian.Poly.Family.generator &&
      ns.contains `KS.Hamiltonian.Poly.Family.strict &&
      ns.contains `KS.Hamiltonian.Poly.heat &&
      ns.contains `KS.PhysicalParameters.exact_trace &&
      ns.contains `KS.PhysicalParameters.subdivision &&
      ns.contains `KS.Hamiltonian.Poly.Graph.in_operator &&
      ns.contains `KS.Hamiltonian.Spectrum.physical_eigen &&
      ns.contains `KS.Hamiltonian.Heat.unique &&
      ns.contains `KS.Model.trace_independent &&
      ns.contains `KS.PhysicalParameters.trace_refinement &&
      ns.contains `KS.PhysicalParameters.response_trace_refinement &&
      ns.contains `KS.Cover.curvature &&
      ns.contains `KS.Cover.tree_compose &&
      ns.contains `KS.Cover.circulation_mass &&
      ns.contains `KS.Cover.box_bijective &&
      ns.contains `KS.Rooted.Hierarchy.exact_product &&
      ns.contains `KS.Rooted.Hierarchy.products &&
      ns.contains `KS.Rooted.Hierarchy.comparison &&
      ns.contains `KS.Cover.GaussianLifts.hierarchy &&
      ns.contains `KS.Cover.GaussianLifts.uniform &&
      ns.contains `KS.Envelope.assignment &&
      ns.contains `KS.Envelope.critical_displacement &&
      ns.contains `KS.Envelope.root_variation &&
      ns.contains `KS.Envelope.coefficients &&
      ns.contains `KS.Rooted.form_bound &&
      ns.contains `KS.Rooted.LiftBound.substitute &&
      ns.contains `KS.Rooted.Hierarchy.Assignment.step &&
      ns.contains `KS.Fiber.G1 &&
      ns.contains `KS.Fiber.G1_sum &&
      ns.contains `KS.Fiber.Quadratic.projected_zero &&
      ns.contains `KS.Fiber.Quadratic.G2 &&
      ns.contains `KS.Fiber.Quadratic.effective &&
      ns.contains `KS.Slab.hessian_action &&
      ns.contains `KS.Slab.G2 &&
      ns.contains `KS.Slab.constraints &&
      ns.contains `KS.Slab.lift_bound &&
      ns.contains `KS.Disk.persist &&
      ns.contains `KS.Strip.denominator &&
      ns.contains `KS.Strip.gram_lower &&
      ns.contains `KS.Strip.system_real &&
      ns.contains `KS.Strip.width_pos &&
      ns.contains `KS.Strip.inverse_holo &&
      ns.contains `KS.Strip.inverse_bound_H2 &&
      ns.contains `KS.Strip.lift_real &&
      ns.contains `KS.Strip.summation &&
      ns.contains `KS.Strip.reconstruct_periodic &&
      ns.contains `KS.Brillouin.decay &&
      ns.contains `KS.Slab.physical_eq &&
      ns.contains `KS.Slab.covariant &&
      ns.contains `KS.Slab.kernel_bound &&
      ns.contains `KS.Slab.gradient_bound &&
      ns.contains `KS.Slab.holder &&
      ns.contains `KS.Slab.differences &&
      ns.contains `KS.Slab.G3 &&
      ns.contains `KS.Brillouin.inversion &&
      ns.contains `KS.Slab.plane_action &&
      ns.contains `KS.Slab.gauge &&
      ns.contains `KS.Slab.reproduce &&
      ns.contains `KS.Grouping.nested &&
      ns.contains `KS.Block.block_reconstruct &&
      ns.contains `KS.Block.G4 &&
      ns.contains `KS.Block.differences &&
      ns.contains `KS.Block.holder &&
      ns.contains `KS.Block.gauge &&
      ns.contains `KS.Block.curvature &&
      ns.contains `KS.Block.lifts &&
      ns.contains `KS.Block.products &&
      ns.contains `KS.Slab.G5 &&
      ns.contains `KS.Dyadic.G6 &&
      ns.contains `KS.Dyadic.gauge_sum &&
      ns.contains `KS.Dyadic.residual_pair &&
      ns.contains `KS.Dyadic.physical_error &&
      ns.contains `KS.Dyadic.increment_error &&
      ns.contains `KS.Block.derivative_comparison &&
      ns.contains `KS.Block.close &&
      ns.contains `KS.Block.compared &&
      ns.contains `KS.Block.uniform &&
      ns.contains `KS.SlabTime.path_minimum &&
      ns.contains `KS.SlabTime.gap &&
      ns.contains `KS.SlabTime.rooted_comparison &&
      ns.contains `KS.SlabTime.coefficient_probe &&
      ns.contains `KS.SlabTime.coefficient_symmetric &&
      ns.contains `KS.SlabTime.coefficient_comparison &&
      ns.contains `KS.Block.Geometry.diagonal_products &&
      ns.contains `KS.Block.Geometry.gaussian_change &&
      ns.contains `KS.Block.Inputs.identifies &&
      ns.contains `KS.Block.Inputs.pair &&
      ns.contains `KS.Block.Inputs.uniform &&
      ns.contains `KS.Block.Inputs.difference &&
      ns.contains `KS.Block.Inputs.restart &&
      ns.contains `KS.Block.Schedule.decompose &&
      ns.contains `KS.Block.Interaction.unique_path &&
      ns.contains `KS.Block.Interaction.initial &&
      ns.contains `KS.Block.Interaction.comparison &&
      ns.contains `KS.PhysicalParameters.small_aspect &&
      ns.contains `KS.PhysicalParameters.slab_trace &&
      ns.contains `KS.Block.Schedule.quadratic_rule &&
      ns.contains `KS.Block.Schedule.transport_rule &&
      ns.contains `KS.Cluster.Network.estimate &&
      ns.contains `KS.Cluster.Network.local_rule &&
      ns.contains `KS.Cluster.Network.source &&
      ns.contains `KS.Cluster.output_norm &&
      ns.contains `KS.Axial.exp_logQ &&
      ns.contains `KS.Axial.logQ_equivariant &&
      ns.contains `KS.Axial.χ_gauge &&
      ns.contains `KS.Axial.tree_identity &&
      ns.contains `KS.Axial.monomial_uniform &&
      ns.contains `KS.Axial.derivative_cost &&
      ns.contains `KS.Axial.tensor_eq &&
      ns.contains `KS.Block.Diagram.local_rule &&
      ns.contains `KS.Block.System.bounded &&
      ns.contains `KS.Block.System.comparison &&
      ns.contains `KS.Axial.Regular.tree &&
      ns.contains `KS.Axial.Regular.color_le &&
      ns.contains `KS.Grid.sample_lift &&
      ns.contains `KS.Trial.sensitivity &&
      ns.contains `KS.Trial.ShellPair.evaluate &&
      ns.contains `KS.PhysicalParameters.trial_trace &&
      ns.contains `KS.PhysicalParameters.diagram_trace &&
      ns.contains `KS.Trial.prob &&
      ns.contains `KS.Trial.transfer &&
      ns.contains `KS.Trial.rounded &&
      ns.contains `KS.Binary.quotient &&
      ns.contains `KS.Binary.measurable_endpoint &&
      ns.contains `KS.Binary.endpoint_comp &&
      ns.contains `KS.Binary.endpoint_gauge &&
      ns.contains `KS.Binary.endpoint_quotient &&
      ns.contains `KS.Binary.observable_endpoint &&
      ns.contains `KS.Binary.Agree.iterate &&
      ns.contains `KS.Binary.raw_plane &&
      ns.contains `KS.Binary.raw_reflections &&
      ns.contains `KS.Binary.raw_face_gap &&
      ns.contains `KS.Grid.R1 &&
      ns.contains `KS.Grid.grouped_R1 &&
      ns.contains `KS.Tile.bad_local &&
      ns.contains `KS.Tile.cover_iff &&
      ns.contains `KS.Tile.disseminated &&
      ns.contains `KS.Tile.Layout.energy &&
      ns.contains `KS.Tile.Layout.R2 &&
      ns.contains `KS.Tile.Route.boards &&
      ns.contains `KS.Tile.Route.R4 &&
      ns.contains `KS.Tile.Route.common_failure &&
      ns.contains `KS.Plane.bad_iff &&
      ns.contains `KS.Plane.endpoint_reflection &&
      ns.contains `KS.Torus.board &&
      ns.contains `KS.Reflection.Faces.Cut.kernel &&
      ns.contains `KS.Tile.Layout.single_board &&
      ns.contains `KS.Tile.Layout.groups &&
      ns.contains `KS.Tile.Layout.R3 &&
      ns.contains `KS.Tile.Route.reflections &&
      ns.contains `KS.Tile.Route.unrestricted_R4 &&
      ns.contains `KS.Tile.Route.boardLaw &&
      ns.contains `KS.Hamiltonian.Poly.Family.local_error &&
      ns.contains `KS.Hamiltonian.Poly.Family.uniform_kernel &&
      ns.contains `KS.Hamiltonian.Poly.Family.trotter_le &&
      ns.contains `KS.Hamiltonian.Poly.Family.event_limit &&
      ns.contains `KS.Hamiltonian.Poly.Family.free_product &&
      ns.contains `KS.Hamiltonian.Poly.Family.single_inv &&
      ns.contains `KS.RP.Factors.compose &&
      ns.contains `KS.Torus.trotter_factor &&
      ns.contains `KS.Hamiltonian.Heat.reflection_positive &&
      ns.contains `KS.Model.reflection_positive &&
      ns.contains `KS.Model.R3 &&
      ns.contains `KS.Model.R4 &&
      ns.contains `KS.Model.common_failure &&
      ns.contains `KS.Micro.kernel_bound &&
      ns.contains `KS.Micro.partition_bound &&
      ns.contains `KS.Micro.W_eq &&
      ns.contains `KS.Micro.slab_moment &&
      ns.contains `KS.Model.microscopic &&
      ns.contains `KS.Model.Initial.history &&
      ns.contains `KS.Model.bounded_history &&
      ns.contains `KS.Block.block_extend &&
      ns.contains `KS.SlabTime.extraction &&
      ns.contains `KS.SlabTime.assigned_tree &&
      ns.contains `KS.SlabTime.gaussian_value &&
      ns.contains `KS.SlabTime.colorPower_gauge &&
      ns.contains `KS.Axial.mismatch_word &&
      ns.contains `KS.SlabTime.gaussian_coercivity &&
      ns.contains `KS.Trial.sector_bound &&
      ns.contains `KS.Trial.control &&
      ns.contains `KS.Trial.tiny_volume &&
      ns.contains `KS.Trial.Control.trial_moment &&
      ns.contains `KS.Transport.Endpoint.moment &&
      ns.contains `KS.Trial.Control.regular_moment &&
      ns.contains `KS.Model.retained_moments &&
      ns.contains `KS.Model.uniform_history &&
      ns.contains `KS.Transport.Ratio.density &&
      ns.contains `KS.Tile.Route.stopped_step &&
      ns.contains `KS.Tile.Route.Steps.stopped &&
      ns.contains `KS.Tile.Rules.steps &&
      ns.contains `KS.Tile.Rules.endpoint &&
      ns.contains `KS.Model.grid_tv &&
      ns.contains `KS.Model.grid_power &&
      ns.contains `KS.Transport.Ratio.reverse &&
      ns.contains `KS.Tile.Route.Steps.backward &&
      ns.contains `KS.Tile.Route.Steps.marginal &&
      ns.contains `KS.Model.replay_terminal &&
      ns.contains `KS.Model.replay_comparison &&
      ns.contains `KS.Model.Success.observation &&
      ns.contains `KS.ProductLaw.piDensity &&
      ns.contains `KS.Shell.law_density &&
      ns.contains `KS.Shell.weighted_stein &&
      ns.contains `KS.Shell.thermodynamic &&
      ns.contains `KS.Shell.ibp &&
      ns.contains `KS.Quantile.draw &&
      ns.contains `KS.Shell.coupled_family &&
      ns.contains `KS.Shell.coupling &&
      ns.contains `KS.Shell.clipping &&
      ns.contains `KS.Shell.mixed_moment &&
      ns.contains `KS.Shell.Wick.recursion &&
      ns.contains `KS.Shell.Wick.tilted_recursion &&
      ns.contains `KS.Shell.Approx.increase &&
      ns.contains `KS.Shell.entry_reduction &&
      ns.contains `KS.Shell.radial_step &&
      ns.contains `KS.Shell.Admissible.radial_error &&
      ns.contains `KS.Shell.Pure.insertion &&
      ns.contains `KS.Shell.Pure.test &&
      ns.contains `KS.Model.response_trace_refinement do
    throwError "Missing main theorem in project module data"
  let go : CollectAxioms.M Unit := ns.forM CollectAxioms.collect
  let (_, s) := (go.run env).run {}
  for a in s.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo m!"Checked {ns.size} safe declarations, including generated declarations and {theorems} theorem entries, across {modules} modules. Axioms used {s.axioms}"
