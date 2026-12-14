import KSRefinement.LocalAction

/-!
# The short-time kernel through the fourth transport correction

The energy is positive in the exponent of the reciprocal weight.
This convention reverses the sign of every transport coefficient.
-/
noncomputable section
namespace KS
open Finset Real Trial Wilson

theorem Trial.seriesValue_split {t : ℝ} (ht : 0 < t) (E : ℕ → ℝ) :
    seriesValue t E = E 0 / t + ∑ j ∈ range 5, t^j * E (j+1) := by
  unfold seriesValue
  rw [show 6 = 5+1 from rfl,sum_range_succ',add_comm]
  congr 1
  · simp [loopFactor,div_eq_mul_inv,mul_comm]
  apply sum_congr rfl
  intro j _
  rw [loopFactor,pow_succ,mul_div_cancel_right₀ _ ht.ne']

namespace Microscopic

structure Coefficients (N : ℕ) where
  E : SlabKernel N
  u : ℕ → SlabKernel N

def prefactor (N : ℕ) (t s : ℝ) :=
  (16*π^2)^(2*N^2) * (2*π*t*s)^(-(3:ℝ)*↑(2*N^2:ℕ)/2)

theorem prefactor_pos (N : ℕ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    0 < prefactor N t s := by unfold prefactor; positivity

namespace Coefficients
variable {N T : ℕ} (P : Coefficients N) {t s : ℝ}

def kernel (t s : ℝ) : SlabKernel N := fun U V =>
  prefactor N t s * exp (-(P.E U V)/t + ∑ j ∈ range 5, t^j * P.u j U V)

def energy (U V : Config N) : ℕ → ℝ
  | 0 => P.E U V
  | j+1 => -P.u j U V

theorem kernel_pos (ht : 0 < t) (hs : 0 < s) (U V : Config N) :
    0 < P.kernel t s U V :=
  mul_pos (prefactor_pos N ht hs) (exp_pos _)

theorem log_kernel (ht : 0 < t) (hs : 0 < s) (U V : Config N) :
    log (P.kernel t s U V) = log (prefactor N t s) - seriesValue t (P.energy U V) := by
  rw [kernel,log_mul (prefactor_pos N ht hs).ne' (exp_pos _).ne',log_exp,seriesValue_split ht]
  simp only [energy,mul_neg,sum_neg_distrib]
  ring

variable [NeZero T]

def total (x : SpaceTime N T) (ℓ : ℕ) :=
  ∑ j : ZMod T, P.energy (x.1 j) (gauge (x.2 j) (x.1 (j+1))) ℓ

theorem log_total (ht : 0 < t) (hs : 0 < s) (x : SpaceTime N T) :
    log (slabWeight (P.kernel t s) x) = T * log (prefactor N t s) - seriesValue t (P.total x) := by
  rw [slabWeight,Real.log_prod _ _ (fun j _ => (P.kernel_pos ht hs _ _).ne')]
  simp_rw [P.log_kernel ht hs,seriesValue,total,mul_sum]
  rw [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_comm]

end Coefficients
end Microscopic
end KS
