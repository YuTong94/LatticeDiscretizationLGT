import KSRefinement.MagneticWeight
import KSRefinement.PlaneCharacter
import KSRefinement.SlabHessian

/-!
# The actual aliased waves in the magnetic identity

A coarse momentum that descends to the torus gives a periodic test
at every microscopic alias. Its real part with an arbitrary complex
amplitude is a simultaneous eigenfunction of the spatial Laplacian
and the symmetric time translation.
-/
noncomputable section
namespace KS.SlabTime
open Cover (Site Field step)
open Fiber (Momentum Alias Dir)
open Strip (center character plane)
open Slab (phaseAt temporal)
open scoped ComplexConjugate

variable {N T M : ℕ} {θ : Momentum} {c : ℝ}

theorem plane_recurrent (hM : 0 < M) (hq : Recurrent N T (character (center θ)))
    (m : Alias M) : Recurrent (N*M) (T*M) (plane (center θ) m) := by
  apply Recurrent.of_cells hM
  intro z hz x
  have h : character (center θ) z = 1 := by
    rw [hq (show Grid.project N T z = Grid.project N T 0 from hz.trans
      (by simp [Grid.project,Cover.point])),Strip.character_zero]
  rw [Strip.plane_add,Strip.plane_coarse hM,h,one_mul]

def realWave (θ : Momentum) (m : Alias M) (a : ℂ) (x : Site) :=
  (a * plane (center θ) m x).re

theorem phase_step (θ : Momentum) (m : Alias M) (x : Site) (i : Dir) :
    plane (center θ) m (step x i) = plane (center θ) m x * phaseAt θ m i := by
  rw [Strip.plane_step,Strip.wave_real,phaseAt]

theorem phase_back (θ : Momentum) (m : Alias M) (x : Site) (i : Dir) :
    plane (center θ) m (back x i) = plane (center θ) m x * conj (phaseAt θ m i) := by
  have he : phaseAt θ m i * conj (phaseAt θ m i) = 1 := by
    rw [Complex.mul_conj,← Complex.sq_norm,Slab.phaseAt_norm]
    norm_num
  have hh := phase_step θ m (back x i) i
  rw [step_back] at hh
  rw [hh,mul_assoc,he,mul_one]

theorem realWave_pair (θ : Momentum) (m : Alias M) (a : ℂ) (x : Site) (i : Dir) :
    realWave θ m a (step x i) + realWave θ m a (back x i) =
      2*(1-Slab.timeFactor (phaseAt θ m i))*realWave θ m a x := by
  simp only [realWave,phase_step,phase_back,Slab.timeFactor,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem realWave_axis (θ : Momentum) (m : Alias M) (a : ℂ) (x : Site) (i : Dir) :
    axisLap i (realWave θ m a) x = ‖phaseAt θ m i - 1‖^2 * realWave θ m a x := by
  rw [Slab.time_norm (Slab.phaseAt_norm θ m i),axisLap]
  linear_combination -realWave_pair θ m a x i

theorem realWave_lap (θ : Momentum) (m : Alias M) (a : ℂ) (x : Site) :
    lap (realWave θ m a) x = Slab.spatial θ m * realWave θ m a x := by
  rw [lap,realWave_axis,realWave_axis,Slab.spatial,add_mul]

theorem plane_magnetic [NeZero N] [NeZero T] [NeZero M] (hc : Short c) {A : Field}
    (ha : Flat.Periodic N T A) (hq : Recurrent N T (character (center θ)))
    (m : Alias M) (a : ℂ) :
    c * testSum (N*M) (T*M) (realWave θ m a) (moment (asFlux (signal M c A))) =
      Slab.magnetic c (Slab.spatial θ m) (temporal θ m) *
        testSum (N*M) (T*M) (realWave θ m a) (Block.scaledCurl M (Slab.extend M c A) 1 2) := by
  have hr : Recurrent (N*M) (T*M) (realWave θ m a) :=
    fun _ _ he => congrArg (fun z => (a*z).re) (plane_recurrent (NeZero.pos M) hq m he)
  exact signal_magnetic hc ha hr (Slab.spatial_bounds θ m).1 (Slab.spatial_bounds θ m).2
    (realWave_lap θ m a) (fun x => realWave_pair θ m a x 0)

end KS.SlabTime
