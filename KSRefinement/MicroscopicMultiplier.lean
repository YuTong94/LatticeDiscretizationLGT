import KSRefinement.SlabNormalization
import KSRefinement.MagneticSynthesis
import KSRefinement.FiniteSynthesis

/-!
# The microscopic energy on a torus in any periodic wave family

We test the magnetic equation of the unit-mesh solution. The period
of the field can be much larger than the period used to index a
character, and an integral number of blocks is sufficient.
-/
noncomputable section
namespace KS.SlabTime
open Cover (Site Field)
open Block (scaledCurl)
open Fiber (Momentum Alias)
open Strip (center character)
open Finset

variable {N T M : ℕ} [NeZero N] [NeZero T] [NeZero M] {c : ℝ} {A : Field}
  {ι : Type} [Fintype ι]

theorem micro_wave (hc : Short c) (ha : Flat.Periodic (N*M) (T*M) A)
    {θ : Momentum} (hq : Recurrent N T (character (center θ)))
    (m : Alias M) (a : ℂ) :
    c * testSum (N*M) (T*M) (realWave θ m a) (moment (asFlux (signal 1 c A))) =
      Slab.magnetic c (Slab.spatial θ m) (Slab.temporal θ m) *
        testSum (N*M) (T*M) (realWave θ m a) (scaledCurl 1 A 1 2) := by
  have hr : Recurrent (N*M) (T*M) (realWave θ m a) :=
    fun _ _ he => congrArg (fun z => (a*z).re) (plane_recurrent (NeZero.pos M) hq m he)
  exact (unit_law hc ha.bounded).flux_equation.magnetic hc
    (fun _ _ he => congrFun (one_periodic hc ha he) 0) (recurrent_curl 1 ha 1 2) hr
    (Slab.spatial_bounds θ m).1 (Slab.spatial_bounds θ m).2
    (realWave_lap θ m a) (fun x => realWave_pair θ m a x 0)

theorem micro_spectral (hc : Short c) (ha : Flat.Periodic (N*M) (T*M) A)
    (θ : ι → Momentum) (m : ι → Alias M) (a : ι → ℂ)
    (hq : ∀ j, Recurrent N T (character (center (θ j))))
    (hs : scaledCurl 1 A 1 2 = fun x => ∑ j, realWave (θ j) (m j) (a j) x) :
    2*c * micro (N*M) (T*M) c A = total (N*M) (T*M)
      (spectralEnergy c 1 A (fun x => ∑ j, weightedWave c (θ j) (m j) (a j) x)) := by
  have h : c * testSum (N*M) (T*M) (scaledCurl 1 A 1 2) (moment (asFlux (signal 1 c A))) =
      testSum (N*M) (T*M) (fun x => ∑ j, weightedWave c (θ j) (m j) (a j) x)
        (scaledCurl 1 A 1 2) := by
    conv_lhs => rw [hs]
    simp only [testSum,weightedWave,smul_eq_mul,sum_mul]
    rw [sum_comm,mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simpa only [testSum,smul_eq_mul,mul_sum,mul_assoc] using
      micro_wave hc ha (hq j) (m j) (a j)
  rw [micro,(unit_law hc ha.bounded).total_energy hc.1 ha (one_periodic hc ha)]
  simp only [total,endpointEnergy,spectralEnergy,sum_add_distrib,← mul_sum]
  simp only [testSum,smul_eq_mul] at h
  rw [sq c,mul_assoc c c,h]

end KS.SlabTime
