import KSRefinement.SpatialTime

/-!
# Time derivatives of a product of two heat evolutions
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson NormedSpace Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
variable {N : ℕ} [NeZero N] {u v t : ℝ}

variable {Ω : Type} {F G : Ω → SpatialHeat.Field N} {l d : List (Vertex N)}

def mixed (l d : List (Vertex N)) (F G : Ω → SpatialHeat.Field N) (u : ℝ) (x : Ω) :=
  evolve l u (F x) * evolve d u (G x)

def mixedJet (l d : List (Vertex N)) (F G : Ω → SpatialHeat.Field N)
    (i : Bool) (u : ℝ) (x : Ω) :=
  if i then rate l u (F x) * evolve d u (G x) + evolve l u (F x) * rate d u (G x)
  else mixed l d F G u x

theorem mixedJet_cont [TopologicalSpace Ω] (l d : List (Vertex N))
    (hF : Continuous F) (hG : Continuous G) (i : Bool) :
    Continuous (fun z : ℝ × Ω => mixedJet l d F G i z.1 z.2) := by
  have he (l) {X : Ω → SpatialHeat.Field N} (hX : Continuous X) :=
    ((evolve_cont l).comp (show Continuous (fun z : ℝ × Ω => z.1) from continuous_fst)).clm_apply (hX.comp continuous_snd)
  have hr (l) {X : Ω → SpatialHeat.Field N} (hX : Continuous X) :=
    ((rate_cont l).comp (show Continuous (fun z : ℝ × Ω => z.1) from continuous_fst)).clm_apply (hX.comp continuous_snd)
  cases i
  · exact (he l hF).mul (he d hG)
  exact ((hr l hF).mul (he d hG)).add ((he l hF).mul (hr d hG))

theorem mixedJet_deriv (l d : List (Vertex N)) (F G : Ω → SpatialHeat.Field N) (u : ℝ)
    (x : Ω) : HasDerivAt (fun t => mixedJet l d F G false t x)
      (mixedJet l d F G true u x) u :=
  (evolve_apply_deriv l u (F x)).mul (evolve_apply_deriv d u (G x))

theorem mixedJet_true (l d : List (Vertex N)) (F G : Ω → SpatialHeat.Field N) (u : ℝ)
    (x : Ω) : mixedJet l d F G true u x =
    -((mixed (second 0 l) d F G u x + mixed (second 1 l) d F G u x) +
      (mixed l (second 0 d) F G u x + mixed l (second 1 d) F G u x)) := by
  ext z
  simp only [mixedJet,if_true,rate_eq,ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,
    Pi.neg_apply,Pi.add_apply,Pi.mul_apply,mixed]
  ring

end KS.SpatialHeat
