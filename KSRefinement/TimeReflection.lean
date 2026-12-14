import KSRefinement.TorusSlices
import KSRefinement.ReflectionOrbit

/-!
# Reflection through time slices for the exact slab weight

A temporal transporter is inverted at the reflected bond. Gauge
invariance moves it back to the second argument and symmetry
restores the forward order.
-/

noncomputable section
namespace KS.Torus
open Wilson Grid RP MeasureTheory Function

variable {N T : ℕ} (P : Plane)

def slabPair (j : ZMod T) (X : SpaceTime N T) :=
  (X.1 j,Wilson.gauge (X.2 j) (X.1 (j+1)))

theorem cont_slabPair (j : ZMod T) :
    Continuous (slabPair (N := N) j) := by
  have h₁ (i : ZMod T) : Continuous (fun X : SpaceTime N T => X.1 i) :=
    (continuous_apply i).comp continuous_fst
  have h₂ : Continuous (fun X : SpaceTime N T => X.2 j) :=
    (continuous_apply j).comp continuous_snd
  unfold slabPair
  refine (h₁ j).prodMk (continuous_pi fun x => continuous_pi fun i => ?_)
  exact (((continuous_apply x).comp h₂).mul
    ((continuous_apply i).comp ((continuous_apply x).comp (h₁ (j+1))))).mul
    ((continuous_apply (x + axis i)).comp h₂).inv

theorem time_loc (hd : P.dir = 0) (b : ℤ) (x : Vertex N) : loc P b x = x := by
  simp [loc,move,hd]

theorem time_color (hd : P.dir = 0) (t : ZMod T) (x y : Vertex N) :
    side P (t,x) = side P (t,y) := by simp only [side,hd]; rfl

theorem time_endpoint (hd : P.dir = 0) (t : ZMod T) :
    move P 0 0 t = move P 0 1 t + 1 ∧ move P 0 0 (t+1) = move P 0 1 t := by
  simp only [move,hd,if_true]
  push_cast
  constructor <;> ring

theorem cancel_gauge (g : Gauge N) (U : Config N) : gauge g (gauge g⁻¹ U) = U := by
  funext x i
  simp [Wilson.gauge,mul_assoc]

variable [NeZero N] [NeZero T]

theorem time_slices (hd : P.dir = 0) (U : SpaceTime N T) (t : ZMod T) :
    (P.onGrid U).1 t = U.1 (move P 0 0 t) ∧
    (P.onGrid U).2 t = (U.2 (move P 0 1 t))⁻¹ := by
  constructor
  · funext x i
    rw [← oriented_space,onGrid_apply,if_neg (by rw [hd]; exact Fin.succ_ne_zero _),
      send_pair,time_loc P hd,oriented_space]
  funext x
  rw [← oriented_time,onGrid_apply,if_pos hd.symm,send_pair,time_loc P hd,oriented_time]
  rfl

theorem time_local (hd : P.dir = 0) (h : EvenSizes N T) {j : ZMod T}
    (hj : side P (j,(0:Vertex N)) = true) (U V : SpaceTime N T)
    (hr : (gridMirror P h).rel U V) : slabPair j U = slabPair j V := by
  have hs (x : Vertex N) := (time_color P hd j x 0).trans hj
  have ht (x : Vertex N) : closedSide P (j+1,x) :=
    next_time j x ▸ closed_next P h _ (hs x) 0
  have hr' := (field_rel P h U V).mp hr
  have h₁ : U.1 j = V.1 j := by
    funext x i
    rw [← oriented_space,← oriented_space V]
    apply hr'
    simp only [inside,if_neg (show i.succ ≠ P.dir by rw [hd]; exact Fin.succ_ne_zero _)]
    exact Or.inl (hs x)
  have h₂ : U.1 (j+1) = V.1 (j+1) := by
    funext x i
    rw [← oriented_space,← oriented_space V]
    apply hr'
    simp only [inside,if_neg (show i.succ ≠ P.dir by rw [hd]; exact Fin.succ_ne_zero _)]
    exact ht x
  have h₃ : U.2 j = V.2 j := by
    funext x
    rw [← oriented_time,← oriented_time V]
    apply hr'
    simp only [inside,if_pos hd.symm]
    exact hs x
  rw [slabPair,slabPair,h₁,h₂,h₃]

theorem time_factors (hd : P.dir = 0) (h : EvenSizes N T) {K : SlabKernel N}
    (hc : Continuous (uncurry K)) (hp : ∀ U V, 0 < K U V)
    (hs : ∀ U V, K U V = K V U) (hg : ∀ g U V, K (gauge g U) (gauge g V) = K U V) :
    Factors (gridMirror P h) (slabWeight K) := by
  refine Factors.orbit (C := gridMirror P h) (fun j X => uncurry K (slabPair j X))
    (move P 0 1) (fun j => side P (j,(0:Vertex N)) = true) (move_twice P 0 1)
    ?_ (fun _ => hc.comp (cont_slabPair _)) (fun _ _ => (hp _ _).le) ?_ ?_
  · intro j
    have hf := side_flip P h (j,(0:Vertex N))
    rw [send_pair,time_loc P hd] at hf
    dsimp only
    rw [hf]
    cases side P (j,(0:Vertex N)) <;> simp
  · intro j hj U V hr
    dsimp only
    rw [time_local P hd h hj U V hr]
  intro j U
  rw [grid_action]
  simp only [uncurry,slabPair,(time_slices P hd U _).1,(time_slices P hd U _).2,
    (time_endpoint P hd j).1,(time_endpoint P hd j).2]
  rw [← hg (U.2 (move P 0 1 j)) (U.1 (move P 0 1 j + 1)),
    cancel_gauge,hs]

end KS.Torus
