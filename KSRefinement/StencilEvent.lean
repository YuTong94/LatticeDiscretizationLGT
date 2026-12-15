import KSRefinement.SpatialPrepared
import KSRefinement.StencilCost

/-!
# Transfer of the physical product estimate to a spatial stencil

Terms may depend on the lattice size through their offsets. The probability
estimate depends only on the size of the indexing set.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
open Spatial Finset Averaging SpatialHeat Maximal
variable {h : Kernels hA k ρ} {m : ℕ} {η α u b : ℝ} {e : R.Readout j}
variable {f : R.Readout j} {a₁ a₂ : List (R.Plane j)}
variable {w : R.Fields} {C D : ℝ}
variable {B F H : ℝ} {I : Type} [Fintype I]
open SpatialFlow

def planeData (R : Route N T n k) (j : ℕ) (w : R.Fields) : SpatialFlow.Data (R.width j) :=
  fun a => (R.component j a.1 a.2).pick (w j)

def offset (R : Route N T n k) (j : ℕ) (a : SpatialFlow.Component) (z : R.Plane j) :=
  (R.component j a.1 a.2).shift z

omit [NeZero T] in
theorem offset_heat (a : SpatialFlow.Component) (z : R.Plane j) (w : R.Fields) (u : ℝ) :
    heat (R.width j) u ((R.offset j a z).pick (w j)) =
      move z (P (R.width j) u (R.planeData j w) a) := by
  exact DFunLike.congr_fun (move_heat z u).eq.symm (R.planeData j w a)

omit [NeZero T] in
theorem product_term (g : SpatialFlow.Term (R.width j)) (hF : R.StencilCost h D C F)
    (hp : (R.offset j g.left g.first).Product (R.offset j g.right g.last)
      [] [g.dir] (w j) (h.bracketBudget R.order) (R.mixedSize h R.order D C)) :
    g.Bound (R.planeData j w) (3*F) := by
  intro u hu v hv
  have he := hp u hu v hv
  rw [evolve_cons,evolve_nil,ContinuousLinearMap.mul_apply,offset_heat,offset_heat] at he
  exact he.trans (combine_gain _ hu.1 hu.2 hv.1 hF.bracket hF.mixed.1 hF.mixed.2)

theorem term_uniform (h : Kernels hA k ρ)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m)) (hj : j ≤ R.J)
    (hF : R.StencilCost h D C F) (hC : 0 ≤ C) (g : SpatialFlow.Term (R.width j)) :
    WithFailure R.joint (31*exp (-(R.order:ℝ))) (fun x => ∀ w : R.Fields,
      R.Controlled hA ρ D C w x → g.Bound (R.planeData j w) (3*F)) := by
  have he : Separated (R.offset j g.left g.first) (R.offset j g.right g.last) :=
    fun _ _ => g.separate
  have h₁ : SpatialHeat.Steps ([] : List (R.Plane j)) := by simp [SpatialHeat.Steps]
  have h₂ : SpatialHeat.Steps [g.dir] := by simpa [SpatialHeat.Steps] using g.valid
  exact (physical_product_uniform h hc hj he R.order_min D hC h₁ h₂ rfl).imp
    fun _ hx _ hw => product_term g hF (hx _ hw).2.2


omit [NeZero N] [NeZero T] in
theorem StencilCost.enlarge (he : R.StencilCost h D C F) (hb : 0 ≤ B) :
    1 ≤ (1+B)*(3*F) ∧ 3*F ≤ (1+B)*(3*F) ∧ B*(3*F)^2 ≤ ((1+B)*(3*F))^2 := by
  have h₁ : 1 ≤ 3*F := by linarith only [he.one]
  have h₂ : 1 ≤ 1+B := le_add_of_nonneg_right hb
  rw [mul_pow (1+B)]
  exact ⟨one_le_mul_of_one_le_of_one_le h₂ h₁,
    le_mul_of_one_le_left (zero_le_one.trans h₁) h₂,
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg B] : B ≤ (1+B)^2) (sq_nonneg (3*F))⟩

def stencilFailure (I : Type) [Fintype I] := 60+31*(Fintype.card I:ℝ)

theorem prepared_uniform (h : Kernels hA k ρ)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m)) (hj : j ≤ R.J)
    (hF : R.StencilCost h D C F) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {Q : Stencil (R.width j) I} (hQ : Q.Bounded B) :
    WithFailure R.joint (stencilFailure I * rare 1 R.final) (fun x => ∀ w : R.Fields,
      R.Controlled hA ρ D C w x → Prepared Q (R.planeData j w) ((1+B)*(3*F))) := by
  have hs := WithFailure.all fun a : SpatialFlow.Component =>
    controlled_uniform h hc (R.component j a.1 a.2) hj R.order_min D hC
  have ht := WithFailure.all fun i => term_uniform h hc hj hF hC (Q.term i)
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
