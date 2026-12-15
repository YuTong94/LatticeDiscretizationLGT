import KSRefinement.RouteInputProfile
import KSRefinement.RouteGeometric

/-!
# One decay center for both orders in a shell pair

For distinct scales, projection onto the shells kills at least one
order. For equal scales, the same coordinate can be used in either
position of the bilinear response.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory Spatial Finset
variable {p q : Fin R.J} {C D : ℝ}



namespace Kernels
variable (h : Kernels hA k ρ) {r : Fin R.J}

def pairSize (h : Kernels hA k ρ) (r p q : Fin R.J) :=
  h.inputCost * R.spacing r * R.strength p * (h.joint * R.spacing r * R.strength q)

theorem pairSize_nonneg (r p q : Fin R.J) : 0 ≤ h.pairSize r p q :=
  mul_nonneg (h.oneInput_cost r p) (joint_family h r q).nonneg

theorem pair_inputs (r p q : Fin R.J) (a b : R.Index) :
    ∃ z, PairProfile (R.oneInput hA ρ r p a) (R.oneInput hA ρ r q b) z
          h.shellRate (R.spacing p) (h.pairSize r p q) ∧
      PairProfile (R.oneInput hA ρ r p b) (R.oneInput hA ρ r q a) z
          h.shellRate (R.spacing p) (h.pairSize r p q) := by
  have hc := h.pairSize_nonneg r p q
  by_cases ha : p = a.1
  · obtain ⟨z,hz⟩ := h.input_profile r p a
    have he := hz.pair ((joint_family h r q).joint_bound b)
    refine ⟨z,he,?_⟩
    by_cases hp : p = q
    · subst q
      exact he.flip
    rw [oneInput_other hA ρ r (show q ≠ a.1 by rw [← ha]; exact Ne.symm hp)]
    exact (PairProfile.zero _ _ hc).flip
  obtain ⟨z,hz⟩ := h.input_profile r p b
  rw [oneInput_other hA ρ r ha]
  exact ⟨z,PairProfile.zero _ _ hc,hz.pair ((joint_family h r q).joint_bound a)⟩

omit [NeZero T] in
theorem spacing_rate (hr : r ≤ p) :
    h.shellRate * R.spacing (r.val+1) ≤ h.d.rate * R.spacing p := by
  refine (mul_le_mul_of_nonneg_left (parent_spacing r) h.shellRate_pos.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (h.shellRate_grid le_rfl) (spacing_mono hr p.isLt.le)
    (R.spacing_pos _).le h.d.pos.le

def pairPointCost := liftCost S h.shellRate * (h.inputCost * h.joint *
  exp (2*h.d.rate) * h.d.size)

theorem pairPointCost_nonneg : 0 ≤ h.pairPointCost :=
  mul_nonneg (liftCost_nonneg ..) (mul_nonneg (mul_nonneg
    (mul_nonneg h.inputCost_nonneg h.joint_nonneg) (exp_pos _).le) h.d.nonneg)

omit [NeZero T] in
theorem pair_scale (r p q : Fin R.J) :
    liftCost S h.shellRate * (R.side r * (2:ℝ)⁻¹ *
      (2*(h.pairSize r p q * exp (2*h.d.rate) * h.d.size))) =
      h.pairPointCost * R.spacing r * R.strength p * R.strength q := by
  calc
    _ = (R.side r * R.spacing r) *
        (h.pairPointCost * R.spacing r * R.strength p * R.strength q) := by
      unfold pairPointCost pairSize
      ring
    _ = _ := by rw [side_spacing,one_mul]

end Kernels
end KS.Tile.Route
