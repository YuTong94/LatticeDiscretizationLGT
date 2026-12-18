import KSRefinement.GaussianCubic
import KSRefinement.TrialCoercivity

/-!
# Scaled trial action through zero coupling

The polynomial at zero keeps precisely the classical terms. The
remainder estimate separates the Gaussian sector uniformly at zero
and at strictly positive coupling.
-/
noncomputable section
namespace KS.Trial
open Iteration Finset Block
open scoped Classical
local instance : Fintype (Degree 5) := Fintype.ofFinite _

variable {N T : ℕ} [NeZero N] [NeZero T] {μ t δ B : ℝ} {U : SpaceTime N T} {v : Jets}

def polynomial (μ t : ℝ) (U : SpaceTime N T) (v : Jets) :=
  ∑ d : Degree 5, piece μ t U v d

theorem polynomial_pos (ht : 0 < t) (μ : ℝ) (U : SpaceTime N T) (v : Jets) :
    polynomial μ t U v = t * action μ t U v := (scaled ht μ U v).symm

theorem extra_closed (ht : 0 ≤ t) (hd : t ≤ δ) (hd' : δ ≤ 1)
    {d : Degree 5} (he : d ≠ principal) : t^d.ell * δ^(d.k-2) ≤ δ := by
  rcases ht.eq_or_lt with h|h
  · subst t
    by_cases h : d.ell = 0
    · have hm : d.k - 2 ≠ 0 := by
        have := d.minDeg
        exact fun hz => he (principal_of_gaussian d ⟨h,by omega⟩)
      rw [h,pow_zero,one_mul]
      exact pow_le_of_le_one hd hd' hm
    rwa [zero_pow h,zero_mul]
  exact extra h hd hd' he

theorem remainder_closed (hm : 0 < μ) (ht : 0 ≤ t) (hd : t ≤ δ) (hd' : δ ≤ 1)
    (h : Axial.Regular δ (Grid.lift U)) (hv : ∀ d, ‖v d‖ ≤ B) :
    |polynomial μ t U v - sector μ (v principal) U| ≤ totalPrice hm B * δ * Grid.W U := by
  have hn := ht.trans hd
  have hb := (norm_nonneg _).trans (hv principal)
  have hw := Grid.W_nonneg U
  have hp : piece μ t U v principal = sector μ (v principal) U :=
    by rw [piece,principal_gaussian.1,pow_zero,one_mul]
  rw [polynomial,← add_sum_erase _ _ (mem_univ principal),hp,add_sub_cancel_left,
    totalPrice,sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d he => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun d _ _ =>
      mul_nonneg (mul_nonneg (price_nonneg _ hb d) hn) hw))
  have hx := extra_closed ht hd hd' (mem_erase.mp he).1
  rcases ht.eq_or_lt with ht|ht
  · subst t
    by_cases hh : d.ell = 0
    · have hh' : (1:ℝ)^d.ell * δ^(d.k-2) ≤ δ := by simpa only [hh,pow_zero] using hx
      simpa only [piece,hh,pow_zero] using piece_bound hm zero_lt_one hn h hv d hh'
    rw [piece,zero_pow hh,zero_mul,abs_zero]
    exact mul_nonneg (mul_nonneg (price_nonneg _ hb d) hn) hw
  exact piece_bound hm ht hn h hv d hx

variable {S : Schedule}

theorem principal_power (A : Interaction S) (r : ℕ) (U : SpaceTime N T) :
    sector S.μ (A.atRatio r principal) U = SlabTime.totalPower (2^r) S.c U := by
  rw [principal_value]
  simp only [sector,SlabTime.totalPower]
  exact Finset.sum_congr rfl fun _ _ => SlabTime.gaussian_value _ _ _ _ _ _

end KS.Trial
