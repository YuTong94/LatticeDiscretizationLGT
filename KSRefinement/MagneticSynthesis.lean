import KSRefinement.MagneticPlane

/-!
# The magnetic term of a finite Fourier synthesis

The frequencies can have repetitions. In particular, no orthogonality
or normalization of the discrete Fourier transform is required here.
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

def weightedWave (c : ℝ) (θ : Momentum) (m : Alias M) (a : ℂ) (x : Site) :=
  Slab.magnetic c (Slab.spatial θ m) (Slab.temporal θ m) * realWave θ m a x

theorem magnetic_synthesis (hc : Short c) (ha : Flat.Periodic N T A)
    (θ : ι → Momentum) (m : ι → Alias M) (a : ι → ℂ)
    (hq : ∀ j, Recurrent N T (character (center (θ j)))) :
    c * testSum (N*M) (T*M) (fun x => ∑ j, realWave (θ j) (m j) (a j) x)
        (moment (asFlux (signal M c A))) =
      testSum (N*M) (T*M) (fun x => ∑ j, weightedWave c (θ j) (m j) (a j) x)
        (scaledCurl M (Slab.extend M c A) 1 2) := by
  simp only [testSum,weightedWave,smul_eq_mul,sum_mul]
  rw [sum_comm,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simpa only [testSum,smul_eq_mul,mul_sum,mul_assoc] using
    plane_magnetic hc ha (hq j) (m j) (a j)

def spectralEnergy (c : ℝ) (M : ℕ) (B : Field) (p : Site → ℝ) (x : Site) :=
  scaledCurl M B 0 1 x ^ 2 + scaledCurl M B 0 2 x ^ 2 +
    c * (p x * scaledCurl M B 1 2 x)

theorem assigned_spectral (hc : Short c) (ha : Flat.Periodic N T A)
    (θ : ι → Momentum) (m : ι → Alias M) (a : ι → ℂ)
    (hq : ∀ j, Recurrent N T (character (center (θ j))))
    (hs : scaledCurl M (Slab.extend M c A) 1 2 =
      fun x => ∑ j, realWave (θ j) (m j) (a j) x) :
    2*c * Flat.power N T M c A = total (N*M) (T*M)
      (spectralEnergy c M (Slab.extend M c A)
        (fun x => ∑ j, weightedWave c (θ j) (m j) (a j) x)) / (M:ℝ)^3 := by
  have h := magnetic_synthesis hc ha θ m a hq
  rw [← hs] at h
  rw [assigned_endpoint hc ha]
  simp only [total,endpointEnergy,spectralEnergy,sum_add_distrib,← mul_sum]
  simp only [testSum,smul_eq_mul] at h
  rw [sq c,mul_assoc c c,h]

end KS.SlabTime
