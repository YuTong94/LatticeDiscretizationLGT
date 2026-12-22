import KSRefinement.SpatialSquare
import KSRefinement.SpatialSlab
import KSRefinement.ElectricProduct
import KSRefinement.ReflectionComposition

/-!
# Electric and magnetic weights on a spatial cut

The electric product reindexes by reflected bonds. Inversion
invariance covers reversal of the normal bonds. The magnetic product
reindexes by the lower corners of reflected plaquettes.
-/

noncomputable section
namespace KS.Torus
open Wilson Energy Grid RP Hamiltonian.Poly Function Real

variable {N T : ℕ} [NeZero N] [NeZero T] (P : Plane) (hd : P.dir ≠ 0)
  (h : EvenSizes N T) {G a t : ℝ} {hG : 0 < G}

theorem magnetic_factor (r : ℝ) :
    Factors (spatialMirror P hd h) (fun U => exp (r * energy U)) := by
  let f (x : Vertex N) (U : Config N) := exp (r * Axial.cost (square x U))
  have he : (fun U : Config N => exp (r * energy U)) = fun U => ∏ x, f x U := by
    funext U
    simp only [energy,Finset.mul_sum,Real.exp_sum,f,Axial.cost,square]
  rw [he]
  refine Factors.orbit f (loc P 1) (fun x => side P ((0:ZMod T),x) = true) (loc_twice P 1)
    ?_ ?_ (fun _ _ => (exp_pos _).le) ?_ ?_
  · intro x
    have hf := side_flip P h ((0:ZMod T),x)
    rw [space_send P hd] at hf
    rw [hf]
    cases side P ((0:ZMod T),x) <;> simp
  · intro x
    have hc : Continuous (square x) := (continuous_holonomy (rectangle x 1 1)).subtype_mk
      (fun U => (holonomy U (rectangle x 1 1)).property)
    exact (continuous_const.mul (Tile.cost_continuous.comp hc)).rexp
  · intro x hx U V hr
    simp only [f,square_local P hd h hx U V hr]
  intro x U
  simp only [f,square_mirror]

theorem damp_factor (G a t : ℝ) : Factors (spatialMirror P hd h)
    (Hamiltonian.Poly.Family.damp G a t) := by
  have he : (Hamiltonian.Poly.Family.damp G a t : Config N → ℝ) =
      (fun U => exp ((-t * (4/(G*a^2))) * energy U)) := by
    funext U
    rw [Hamiltonian.Poly.Family.damp,potential,mul_assoc]
  rw [he]
  exact magnetic_factor P hd h _

def pairMirror := (spatialMirror P hd h).prod (spatialMirror P hd h)

attribute [local irreducible] Hamiltonian.Poly.Family.single

theorem electric_factor (Q : Hamiltonian.Poly.Family N hG 0) (ht : 0 < t) :
    Factors (pairMirror P hd h) (uncurry (Q.k t)) := by
  obtain ⟨B⟩ := family 1 hG 0
  let f := fun (e : Link N) (p : Config N × Config N) =>
    B.single t (p.1 e.1 e.2) (p.2 e.1 e.2)
  have he : uncurry (Q.k t) = fun p => ∏ e, f e p := funext fun _ => B.free_product Q ht _ _
  rw [he]
  refine Factors.orbit f (reflected P) (spatialSide P T) (spatialCut P hd h).twice
    (spatial_cover P hd h) ?_ (fun _ _ => (B.single_pos ht _ _).le) ?_ ?_
  · intro e
    have hc : Continuous (fun U : Config N => U e.1 e.2) :=
      (continuous_apply _).comp (continuous_apply _)
    exact (B.continuous_single t).comp ((hc.comp continuous_fst).prodMk
      (hc.comp continuous_snd))
  · intro e hi p q hr
    exact congrArg₂ (B.single t) ((spatial_rel P hd h _ _).mp hr.1 _ _ hi)
      ((spatial_rel P hd h _ _).mp hr.2 _ _ hi)
  intro e p
  by_cases hi : e.2.succ = P.dir <;>
    simp only [f,pairMirror,Mirror.prod,spatial_apply,reflected,depth,hi,ite_false,ite_true,
      B.single_inv ht]

theorem step_factor (Q : Hamiltonian.Poly.Family N hG 0) (a : ℝ) (ht : 0 < t) :
    Factors (pairMirror P hd h) (uncurry (Q.electricStep a t)) := by
  have h₁ : Factors (pairMirror P hd h) (fun p => Hamiltonian.Poly.Family.damp G a t p.1) :=
    (damp_factor P hd h G a t).comp continuous_fst (fun _ _ h => h.1) (fun _ => rfl)
  exact h₁.mul (electric_factor P hd h Q ht)

theorem trotter_factor (Q : Hamiltonian.Poly.Family N hG 0) (a : ℝ) (ht : 0 < t) (j : ℕ) :
    Factors (pairMirror P hd h) (uncurry (Q.trotter a t j)) := by
  have : MeasureTheory.IsProbabilityMeasure (spatialHaar N) := Projection.config_probability N
  have he := step_factor P hd h Q a (Hamiltonian.Poly.Family.stepTime_pos (half_pos ht) j)
  have hp := Factors.powers (spatialGlue P hd h) he (Nat.succ_pos j)
  exact Factors.compose (spatialGlue P hd h) hp hp.transpose

end KS.Torus
