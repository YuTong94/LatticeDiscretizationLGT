import KSRefinement.SpatialTransport
import KSRefinement.TimeReflection

/-!
# Lifting a spatial reflection factorization to the full slab product
-/

noncomputable section
namespace KS.Torus
open Wilson Grid RP Function

variable {N T : ℕ} [NeZero N] [NeZero T] (P : Plane) (hd : P.dir ≠ 0)
  (h : EvenSizes N T)

theorem spatial_local (j : ZMod T) (U V : SpaceTime N T) (hr : (gridMirror P h).rel U V) :
    ((spatialMirror P hd h).prod (spatialMirror P hd h)).rel (slabPair j U) (slabPair j V) := by
  have hh := (field_rel P h U V).mp hr
  have hv (k : ZMod T) (x : Vertex N) (hx : closedSide P (k,x)) : U.2 k x = V.2 k x := by
    rw [← oriented_time,← oriented_time V]
    apply hh
    simp only [inside,ite_eq_right hd.symm]
    exact hx
  have hu (k : ZMod T) (x : Vertex N) (i : Fin 2) (hi : spatialSide P T (x,i)) :
      U.1 k x i = V.1 k x i := by
    rw [← oriented_space,← oriented_space V]
    exact hh _ _ ((spatial_side P hd k x i).mp hi)
  refine ⟨(spatial_rel P hd h _ _).mpr (hu j),(spatial_rel P hd h _ _).mpr ?_⟩
  intro x i hi
  obtain ⟨hx,hy⟩ := both_endpoints P hd h hi j
  simp only [slabPair,Wilson.gauge,hv j x hx,hv j (x + axis i) hy,hu (j+1) x i hi]

theorem spatial_commute (j : ZMod T) (U : SpaceTime N T) :
    slabPair j ((gridMirror P h).θ U) =
      ((spatialMirror P hd h).prod (spatialMirror P hd h)).θ (slabPair j U) := by
  rw [grid_action]
  simp only [slabPair,Mirror.prod,(space_slices P hd h U _).1,(space_slices P hd h U _).2,
    space_gauge]

theorem spatial_factors {K : SlabKernel N}
    (hf : Factors ((spatialMirror P hd h).prod (spatialMirror P hd h)) (uncurry K)) :
    Factors (gridMirror P h) (slabWeight K) :=
  Factors.product (f := fun j X => uncurry K (slabPair j X)) Finset.univ fun j =>
    hf.comp (cont_slabPair j) (spatial_local P hd h j) (spatial_commute P hd h j)

end KS.Torus
