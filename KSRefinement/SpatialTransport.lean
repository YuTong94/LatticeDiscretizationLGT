import KSRefinement.SpatialAxes

/-!
# Compatibilities of the reflected spatial and temporal links
-/

noncomputable section
namespace KS.Torus
open Wilson Energy Grid RP Function

variable {N T : ℕ} (P : Plane)

theorem loc_parallel (x : Vertex N) (i : Fin 2) (hi : i.succ = P.dir) :
    loc P 0 (x + axis i) = loc P 1 x ∧ loc P 0 x = loc P 1 x + axis i := by
  fin_cases i
  · have h : P.dir = 1 := hi.symm
    simp [loc,move,h,axis,Prod.mk_add_mk]
    constructor <;> ring
  have h : P.dir = 2 := hi.symm
  simp [loc,move,h,axis,Prod.mk_add_mk]
  constructor <;> ring

theorem loc_transverse (b : ℤ) (x : Vertex N) (i : Fin 2) (hi : i.succ ≠ P.dir) :
    loc P b (x + axis i) = loc P b x + axis i := by
  fin_cases i
  · have h : (1:Fin 3) ≠ P.dir := hi
    simp [loc,move,h,axis,Prod.mk_add_mk]
  have h : (2:Fin 3) ≠ P.dir := hi
  simp [loc,move,h,axis,Prod.mk_add_mk]

variable [NeZero N] [NeZero T]

theorem space_slices (hd : P.dir ≠ 0) (h : EvenSizes N T) (U : SpaceTime N T) (j : ZMod T) :
    (P.onGrid U).1 j = (spatialMirror P hd h).θ (U.1 j) ∧
    (P.onGrid U).2 j = U.2 j ∘ loc P 0 := by
  constructor
  · funext x i
    rw [← oriented_space,onGrid_apply,space_send P hd,space_send P hd,oriented_space,
      oriented_space,spatial_apply]
  funext x
  rw [← oriented_time,onGrid_apply,ite_eq_right hd.symm,space_send P hd,oriented_time]
  rfl

theorem space_gauge (hd : P.dir ≠ 0) (h : EvenSizes N T) (g : Gauge N) (U : Config N) :
    Wilson.gauge (g ∘ loc P 0) ((spatialMirror P hd h).θ U) =
      (spatialMirror P hd h).θ (Wilson.gauge g U) := by
  funext x i
  rw [spatial_apply,Wilson.gauge,spatial_apply]
  by_cases hi : i.succ = P.dir
  · obtain ⟨hu,hv⟩ := loc_parallel P x i hi
    simp only [ite_eq_left hi,comp_apply,Wilson.gauge,hu,hv,mul_inv_rev,inv_inv,mul_assoc]
  simp only [ite_eq_right hi,comp_apply,Wilson.gauge,loc_transverse P _ _ _ hi]

theorem both_endpoints (hd : P.dir ≠ 0) (h : EvenSizes N T) {x : Vertex N} {i : Fin 2}
    (hi : spatialSide P T (x,i)) (j : ZMod T) :
    closedSide P (j,x) ∧ closedSide P (j,x + axis i) := by
  have hh := (spatial_side P hd j x i).mp hi
  by_cases he : i.succ = P.dir
  · simp only [inside,ite_eq_left he] at hh
    exact ⟨Or.inl hh,next_space j x i ▸ closed_next P h (j,x) hh i.succ⟩
  simp only [inside,ite_eq_right he] at hh
  refine ⟨hh,?_⟩
  rcases hh with hh|hh
  · exact next_space j x i ▸ closed_next P h (j,x) hh i.succ
  right
  rw [space_send P hd] at hh
  rw [space_send P hd,loc_transverse P _ _ _ he,show loc P 0 x = x from congrArg Prod.snd hh]

end KS.Torus
