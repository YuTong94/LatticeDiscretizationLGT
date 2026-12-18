import KSRefinement.StencilPair

/-!
# The single-slice tests at an arbitrary microscopic time

Only the readout changes. In particular the product estimate still uses
the color separation of the two factors on the same spatial plane.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k s : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory Spatial Finset
variable {x : R.Inputs} {w : R.Fields} {C D B F : ℝ}
  {h : Kernels hA k ρ} {I : Type} [Fintype I]
open Averaging SpatialHeat KS.Maximal SpatialFlow

def timeComponent (R : Route N T n k) (j s : ℕ) (i : Fin 2) (d : Fin 3) : R.Readout j :=
  ⟨fun y => ((((s:ZMod (T*2^(R.L j).i)),y),i.succ),d),fun _ _ h => h⟩

def timeData (R : Route N T n k) (j s : ℕ) (w : R.Fields) : SpatialFlow.Data (R.width j) :=
  fun a => (R.timeComponent j s a.1 a.2).pick (w j)

def timeOffset (R : Route N T n k) (j s : ℕ) (a : SpatialFlow.Component) (z : R.Plane j) :=
  (R.timeComponent j s a.1 a.2).shift z

omit [NeZero T] in
theorem timeOffset_heat (a : SpatialFlow.Component) (z : R.Plane j) (w : R.Fields) (u : ℝ) :
    heat (R.width j) u ((R.timeOffset j s a z).pick (w j)) =
      move z (P (R.width j) u (R.timeData j s w) a) :=
  DFunLike.congr_fun (move_heat z u).eq.symm (R.timeData j s w a)

theorem time_term (h : Kernels hA k ρ) (s : ℕ)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m)) (hj : j ≤ R.J)
    (hF : R.StencilCost h D C F) (hC : 0 ≤ C) (g : SpatialFlow.Term (R.width j)) :
    WithFailure R.joint (31*exp (-(R.order:ℝ))) (fun x => ∀ w : R.Fields,
      R.Controlled hA ρ D C w x → g.Bound (R.timeData j s w) (3*F)) := by
  have he : Separated (R.timeOffset j s g.left g.first) (R.timeOffset j s g.right g.last) :=
    fun _ _ => g.separate
  have h₁ : SpatialHeat.Steps ([] : List (R.Plane j)) := by simp [SpatialHeat.Steps]
  have h₂ : SpatialHeat.Steps [g.dir] := by simpa [SpatialHeat.Steps] using g.valid
  refine (physical_product_uniform h hc hj he R.order_min D hC h₁ h₂ rfl).imp ?_
  intro x hx w hw u hu v hv
  have hp := (hx _ hw).2.2 u hu v hv
  rw [evolve_cons,evolve_nil,mul_apply_eq_comp,timeOffset_heat,timeOffset_heat] at hp
  exact hp.trans (combine_gain _ hu.1 hu.2 hv.1 hF.bracket hF.mixed.1 hF.mixed.2)

theorem time_prepared (h : Kernels hA k ρ) (s : ℕ)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m)) (hj : j ≤ R.J)
    (hF : R.StencilCost h D C F) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {Q : Stencil (R.width j) I} (hQ : Q.Bounded B) :
    WithFailure R.joint (stencilFailure I * rare 1 R.final) (fun x => ∀ w : R.Fields,
      R.Controlled hA ρ D C w x → Prepared Q (R.timeData j s w) ((1+B)*(3*F))) := by
  have hs := WithFailure.all fun a : SpatialFlow.Component =>
    controlled_uniform h hc (R.timeComponent j s a.1 a.2) hj R.order_min D hC
  have ht := WithFailure.all fun i => time_term h s hc hj hF hC (Q.term i)
  obtain ⟨h₁,h₂,h₃⟩ := hF.enlarge hB
  refine ((hs.and ht).weaken ?_).imp ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left R.order_tail
      (show 0 ≤ stencilFailure I by unfold stencilFailure; positivity))
    norm_num [SpatialFlow.Component,stencilFailure,Fintype.card_prod]
    exact le_of_eq (by ring)
  rintro x ⟨hx,hy⟩ w hw
  exact ⟨h₁,fun a => ((hx a).full hw).mono (hF.full.trans h₂),
    Stencil.collect hQ (fun i => hy i w hw) h₃⟩

end KS.Tile.Route
