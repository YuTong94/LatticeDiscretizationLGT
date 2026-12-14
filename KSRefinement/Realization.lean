import KSRefinement.Resolvent
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# The self-adjoint operator determined by the shifted inverse

A bounded injective symmetric operator R gives an unbounded operator
R⁻¹ − I on its range. We characterize the graph by a bounded equation,
which also makes it possible to identify the closure of the polynomial
operator. The construction applies to the full space and its physical sector.
-/

noncomputable section
namespace KS
open Set Filter Topology
open scoped InnerProductSpace LinearPMap

namespace Realization
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T : E →L[ℂ] E} (hi : Function.Injective T)

def op (hi : Function.Injective T) : E →ₗ.[ℂ] E :=
  ⟨LinearMap.range T.toLinearMap,
    (LinearEquiv.ofInjective _ hi).symm.toLinearMap - (LinearMap.range T.toLinearMap).subtype⟩

theorem equation (x : (op hi).domain) : T ((op hi) x + x.val) = x.val := by
  let U := LinearEquiv.ofInjective T.toLinearMap hi
  change T (U.symm x - x.val + x.val) = x.val
  rw [sub_add_cancel]
  exact LinearEquiv.ofInjective_symm_apply T.toLinearMap x

theorem graph (z : E × E) : z ∈ (op hi).graph ↔ T (z.2 + z.1) = z.1 := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨x,hx,he⟩
    rw [← hx, ← he, equation]
  intro hz
  let x : (op hi).domain := ⟨z.1, z.2 + z.1, hz⟩
  refine ⟨x, rfl, ?_⟩
  apply add_right_cancel (b := x.val)
  apply hi
  exact (equation hi x).trans hz.symm

theorem closed : (op hi).IsClosed := by
  have h : ((op hi).graph : Set (E × E)) = {z | T (z.2 + z.1) = z.1} :=
    Set.ext (graph hi)
  rw [LinearPMap.IsClosed,h]
  exact isClosed_eq (T.continuous.comp (continuous_snd.add continuous_fst)) continuous_fst

theorem nonnegative (hp : ∀ x, ‖T x‖ ^ 2 ≤ (⟪T x,x⟫_ℂ).re)
    (x : (op hi).domain) : 0 ≤ (⟪x.val,(op hi) x⟫_ℂ).re := by
  have h := hp ((op hi) x + x.val)
  rw [equation, inner_add_right, Complex.add_re,
    show (⟪x.val,x.val⟫_ℂ).re = ‖x.val‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) x.val] at h
  linarith

variable (hs : T.toLinearMap.IsSymmetric)

include hs in
theorem symmetric : (op hi).IsFormalAdjoint (op hi) := by
  intro x y
  have h : ⟪T ((op hi) x + x.val),(op hi) y + y.val⟫_ℂ =
      ⟪(op hi) x + x.val,T ((op hi) y + y.val)⟫_ℂ := hs _ _
  rw [equation, equation, inner_add_left, inner_add_right] at h
  exact (add_right_cancel h).symm

variable [CompleteSpace E]

include hs in
theorem dense : Dense ((op hi).domain : Set E) := by
  have hb : (op hi).domainᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply hi
    rw [map_zero]
    apply ext_inner_left ℂ
    intro y
    rw [inner_zero_right, ← hs.apply_clm]
    exact hx _ ⟨y,rfl⟩
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
    hb]
  simp

include hs in
theorem selfadjoint : (op hi)† = op hi := by
  have hd := dense hi hs
  refine le_antisymm (LinearPMap.le_of_le_graph ?_) ((symmetric hi hs).le_adjoint hd)
  intro z hz
  obtain ⟨v,hv,he⟩ := ((op hi)†).mem_graph_iff.mp hz
  rw [graph, ← he, ← hv]
  apply ext_inner_right ℂ
  intro y
  rw [hs.apply_clm, inner_add_left]
  have hy : (T y, y - T y) ∈ (op hi).graph := (graph hi _).mpr (by simp)
  obtain ⟨u,hu,h⟩ := (op hi).mem_graph_iff.mp hy
  have had := LinearPMap.adjoint_isFormalAdjoint hd v u
  change u.val = T y at hu
  change (op hi) u = y - T y at h
  rw [hu,h,inner_sub_right] at had
  rw [had, sub_add_cancel]

end Realization

namespace Graded

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (H : Graded E)

def coreOp : E →ₗ.[ℂ] E := ⟨H.D,H.A + H.V.toLinearMap.comp H.D.subtype⟩

theorem coreOp_apply (p : H.D) : H.coreOp p = H.A p + H.V p.val := rfl

variable [CompleteSpace E]

def operator : E →ₗ.[ℂ] E := Realization.op H.R_injective

theorem selfadjoint : H.operator† = H.operator := Realization.selfadjoint _ H.R_symmetric

theorem core_closure : H.coreOp.graph.topologicalClosure = H.operator.graph := by
  have hs (p : H.D) : H.coreOp p + p.val = H.shift p := by
    rw [coreOp_apply, shift_eq, add_comm, ← add_assoc]
  apply le_antisymm
  · refine H.coreOp.graph.topologicalClosure_minimal ?_ (Realization.closed H.R_injective)
    intro z hz
    obtain ⟨p,rfl⟩ := H.coreOp.mem_graph_iff'.mp hz
    rw [operator, Realization.graph]
    exact (congrArg H.R (hs p)).trans (H.solve p)
  intro z hz
  have he : H.R (z.2 + z.1) = z.1 := (Realization.graph _ z).mp hz
  have hh (y : E) : (H.R y,y-H.R y) ∈ H.coreOp.graph.topologicalClosure := by
    refine H.dense_shift.induction_on y
      (H.coreOp.graph.isClosed_topologicalClosure.preimage
        (H.R.continuous.prodMk (continuous_id.sub H.R.continuous))) ?_
    intro p
    apply H.coreOp.graph.le_topologicalClosure
    rw [solve, LinearPMap.mem_graph_iff]
    exact ⟨p,rfl,eq_sub_iff_add_eq.mpr (hs p)⟩
  simpa only [he, add_sub_cancel_right, Prod.mk.eta] using hh (z.2 + z.1)

theorem closure : H.coreOp.closure = H.operator := by
  have hc : H.coreOp.IsClosable := ⟨_,H.core_closure⟩
  exact LinearPMap.eq_of_eq_graph
    (hc.graph_closure_eq_closure_graph.symm.trans H.core_closure)

end Graded
end KS
