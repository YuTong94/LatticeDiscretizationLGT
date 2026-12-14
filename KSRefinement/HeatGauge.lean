import KSRefinement.HeatCoordinates

/-!
# Simultaneous gauge invariance

Pullback preserves each energy eigenspace since it commutes with the
shifted inverse. Thus it commutes with the heat operators, and invariance
of Haar measure gives simultaneous gauge invariance of their kernels.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy MeasureTheory

variable {N : ℕ} [NeZero N]

private def precompose {X : Type} [TopologicalSpace X] (r : C(X,X)) :
    C(X,ℂ) →L[ℂ] C(X,ℂ) where
  toFun f := f.comp r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (r.compRightContinuousMap ℂ).continuous

omit [NeZero N] in
theorem gauge_continuous (g : Gauge N) : Continuous (gauge g) := by
  change Continuous (fun U : Config N => left g * U * right g)
  exact (continuous_const.mul continuous_id).mul continuous_const

def transform (g : Gauge N) : CF N →L[ℂ] CF N :=
  precompose ⟨gauge g,gauge_continuous g⟩

omit [NeZero N] in
theorem transform_apply (g : Gauge N) (f : CF N) (U : Config N) :
    transform g f U = f (gauge g U) := rfl

omit [NeZero N] in
theorem transform_surj (g : Gauge N) : Function.Surjective (transform g) := by
  intro f
  refine ⟨transform g⁻¹ f,?_⟩
  ext U : 1
  rw [transform_apply,transform_apply]
  congr 1
  funext x i
  simp [Wilson.gauge,mul_assoc]

theorem transform_lift (g : Gauge N) (f : CF N) :
    liftC N (transform g f) = Poly.action g (liftC N f) := by
  apply Lp.ext
  filter_upwards [lift_ae (transform g f),action_ae g (liftC N f),
    (gauge_preserve g).quasiMeasurePreserving.ae (lift_ae f)] with U ht ha hf
  exact ht.trans (ha.trans hf).symm

theorem transform_pair (g : Gauge N) (f h : CF N) :
    avg N (transform g f * transform g h) = avg N (f*h) := by
  rw [avg_eq,avg_eq]
  have he := integral_map (μ := spatialHaar N) (gauge_preserve g).measurable.aemeasurable
    ((f*h).continuous.aestronglyMeasurable)
  rw [(gauge_preserve g).map_eq] at he
  exact he.symm

namespace Family
variable {G a t : ℝ} {hG : 0 < G} (B : Family N hG a)

theorem commute (ht : 0 ≤ t) (g : Gauge N) :
    (B.S t).comp (transform g) = (transform g).comp (B.S t) := by
  apply B.op_ext
  intro i
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    B.diagonal_action ht,map_smul]
  apply B.eigenspace ht
  rw [transform_lift,B.lift,← map_smul,commute_action,(B.state i).solve]

theorem invariant (ht : 0 < t) (g : Gauge N) (U V : Config N) :
    B.k t (gauge g U) (gauge g V) = B.k t U V := by
  have he : transform g ((B.K t).curry (gauge g U)) = (B.K t).curry U := by
    apply row_ext
    intro f
    obtain ⟨p,rfl⟩ := transform_surj g f
    rw [transform_pair,← Kernel.apply,← Kernel.apply,← B.at_pos ht]
    have h := DFunLike.congr_fun (B.commute ht.le g) p
    exact (DFunLike.congr_fun h U).symm
  exact congrArg Complex.re (DFunLike.congr_fun he V)

end Family
end KS.Hamiltonian.Poly
