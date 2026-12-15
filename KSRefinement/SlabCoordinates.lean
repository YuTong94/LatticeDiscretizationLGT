import KSRefinement.AnalyticStart
import KSRefinement.PatchCoordinates

/-!
# Normal link coordinates for a whole spatial slab

We use the normalized Haar Jacobian already constructed for the hard
constraint. The reference link is at the initial endpoint.
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}


abbrev Angular (N : ℕ) := Link N × Fin 3 → ℝ

def terminal (U : Config N) (x : Angular N) : Config N :=
  Function.curry (linksAt (uncurry U) x)

def velocity (U V : Config N) : Angular N := linkLog (uncurry U) (uncurry V)

def domain (U : Config N) (d : ℝ) : Set (Config N) :=
  {V | uncurry V ∈ arrayPatch d (uncurry U)}

omit [NeZero N] in
theorem curry_cont : Continuous (Function.curry : (Link N → SU2) → Config N) :=
  continuous_pi fun x => continuous_pi fun i => continuous_apply (x,i)

omit [NeZero N] in
theorem terminal_cont (U : Config N) : Continuous (terminal U) :=
  curry_cont.comp (linksAt_continuous (uncurry U))

omit [NeZero N] in
@[simp] theorem terminal_zero (U : Config N) : terminal U 0 = U := by
  funext x i
  change Cube.rotate 0 * U x i = U x i
  simp

omit [NeZero N] in
theorem velocity_cont (U : Config N) : Continuous (velocity U) :=
  (linkLog_continuous (uncurry U)).comp
    (continuous_pi fun b => (continuous_apply b.2).comp (continuous_apply b.1))

omit [NeZero N] in
theorem terminal_velocity (U V : Config N) (hv : V ∈ domain U d) :
    terminal U (velocity U V) = V := by
  unfold terminal velocity
  rw [linksAt_log hv]
  rfl

theorem velocity_terminal (h : LinkBox d) (U : Config N) {x : Angular N} (hx : ‖x‖ < d) :
    velocity U (terminal U x) = x := h.log_linksAt (uncurry U) hx

theorem curry_law (N : ℕ) [NeZero N] :
    MeasurePreserving Function.curry (RP.Cut.law (Link N)) (spatialHaar N) := by
  exact haar_preserving _ _ curry_cont (fun U => ⟨uncurry U,rfl⟩) (fun _ _ => rfl)

theorem domain_measurable (U : Config N) (d : ℝ) : MeasurableSet (domain U d) := by
  have hu : Continuous (uncurry : Config N → Link N → SU2) :=
    continuous_pi fun b => (continuous_apply b.2).comp (continuous_apply b.1)
  exact (arrayPatch_open d _).measurableSet.preimage hu.measurable

theorem terminal_law (h : LinkBox d) (U : Config N) :
    MeasurePreserving (terminal U)
      ((volume.restrict (ball (0 : Angular N) d)).withDensity
        (fun x => ENNReal.ofReal (arrayJac d x))) ((spatialHaar N).restrict (domain U d)) := by
  have hc := (terminal_cont U).measurable
  refine ⟨hc,Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have hj := (arrayJac_smooth (I := Link N) d 0).continuous.measurable.ennreal_ofReal
  have he := domain_measurable U d
  rw [lintegral_map hf hc,lintegral_withDensity_eq_lintegral_mul _ hj (show Measurable (fun x => f (terminal U x)) from hf.comp hc),
    ← ((curry_law N).restrict_preimage he).lintegral_comp hf]
  exact (h.array_integral (uncurry U) (hf.comp (curry_law N).measurable)).symm

theorem terminal_integral (h : LinkBox d) (U : Config N) {f : Config N → ℝ}
    (hf : Continuous f) (hz : ∀ V ∉ domain U d, f V = 0) :
    (∫ V, f V ∂spatialHaar N) =
      ∫ x in ball (0 : Angular N) d, arrayJac d x * f (terminal U x) := by
  have he : (domain U d).indicator f = f := indicator_eq_self.mpr
    (fun x hx => by_contra fun hn => hx (hz x hn))
  have hp := terminal_law h U
  have hm := integral_map (μ := (volume.restrict (ball (0 : Angular N) d)).withDensity
    (fun x => ENNReal.ofReal (arrayJac d x))) hp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hp.map_eq,integral_withDensity_eq_integral_toReal_smul
    (arrayJac_smooth d 0).continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => by simp)] at hm
  have hs := domain_measurable U d
  conv_lhs => rw [← he,integral_indicator hs]
  rw [hm]
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  rw [ENNReal.toReal_ofReal (h.array_pos (mem_ball_zero_iff.mp hx)).le,smul_eq_mul]

end KS.Microscopic
