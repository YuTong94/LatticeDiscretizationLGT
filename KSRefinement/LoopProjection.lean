import KSRefinement.TrialRepresentation

/-!
# Extracting the five inherited coefficients of a trial action

Each projection is another rooted interaction, with exactly the same
uniform bound on the coefficient norms. This permits the estimates on
the scaled polynomial to be used coefficient by coefficient.
-/
noncomputable section
namespace KS
open Axial Cover Block Trial Iteration Finset
open scoped Classical
local instance : Fintype (Degree 5) := Fintype.ofFinite _

namespace Trial

def loopJet (v : Jets) (j : ℕ) : Jets := fun d => if d.ell = j then v d else 0

theorem loopJet_bound (v : Jets) (j : ℕ) (d : Degree 5) :
    ‖loopJet v j d‖ ≤ ‖v d‖ := by
  rw [loopJet]
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

theorem loopJet_density (v : Jets) (j : ℕ) (d : Degree 5) (μ : ℝ) (z : Site) (U : Links) :
    density μ (loopJet v j d) z U = if d.ell = j then density μ (v d) z U else 0 := by
  by_cases h : d.ell = j
  · rw [loopJet,ite_eq_left h,ite_eq_left h]
  rw [loopJet,ite_eq_right h,ite_eq_right h,density,series]
  have h0 : summand μ (0 : Rooted.Coeff Component d.k) z [] U = fun _ => 0 := by
    funext x
    change (0:ℝ) * _ * _ = 0
    rw [zero_mul,zero_mul]
  rw [h0,tsum_zero]

theorem scaledRoot_by_power (μ t : ℝ) (v : Jets) (z : Site) (U : Links) :
    scaledRoot μ t v z U =
      ∑ j ∈ range 6, t^j * scaledRoot μ 1 (loopJet v j) z U := by
  simp only [scaledRoot,loopJet_density,one_pow,one_mul,mul_sum]
  rw [sum_comm (s := range 6)]
  apply sum_congr rfl
  intro d _
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_range,ite_eq_left (Nat.lt_succ_of_le d.loop_le)]

end Trial

namespace Flat
variable {N T k : ℕ} [NeZero N] [NeZero T]

theorem rooted_by_power (N T k : ℕ) [NeZero N] [NeZero T] (μ t : ℝ) (v : Jets) (U : Links) :
    rootedTotal N T k μ t v U =
      ∑ j ∈ range 6, t^j * rootedTotal N T k μ 1 (loopJet v j) U := by
  simp only [rootedTotal,mul_sum]
  rw [sum_comm (s := range 6)]
  exact sum_congr rfl fun z _ => scaledRoot_by_power _ _ _ _ _

theorem rooted_at_zero (N T k : ℕ) [NeZero N] [NeZero T] (μ : ℝ) (v : Jets) (U : Links) :
    rootedTotal N T k μ 0 v U = rootedTotal N T k μ 1 (loopJet v 0) U := by
  rw [rooted_by_power,show (6:ℕ) = 5+1 by rfl,sum_range_succ']
  simp

theorem rooted_remainder (N T k : ℕ) [NeZero N] [NeZero T] (μ : ℝ) {t : ℝ} (ht : 0 < t)
    (v : Jets) (U : Links) :
    (rootedTotal N T k μ t v U - rootedTotal N T k μ 0 v U)/t =
      ∑ j ∈ range 5, t^j * rootedTotal N T k μ 1 (loopJet v (j+1)) U := by
  rw [rooted_at_zero,rooted_by_power N T k μ t,show (6:ℕ) = 5+1 by rfl,sum_range_succ',
    pow_zero,one_mul,add_sub_cancel_right,Finset.sum_div]
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  field_simp

end Flat
end KS
