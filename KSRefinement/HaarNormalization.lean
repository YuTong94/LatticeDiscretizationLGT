import KSRefinement.TangentBlock

/-!
# Haar normalization is independent of the link box

On the smaller patch both parameterizations integrate the same link
Jacobian over the very same ball. Its finite positive mass determines
the normalization uniquely.
-/
noncomputable section
namespace KS.Cube.LinkBox
open Wilson MeasureTheory Set Metric
open scoped ENNReal
variable {d e : ℝ} (h : LinkBox d) (g : LinkBox e)
include h g

theorem scale_of_le (he : d ≤ e) : linkScale d = linkScale e := by
  have hi : patch d ⊆ patch e := fun _ ha => ⟨ha.1,ha.2.trans_le he⟩
  have hp : pullSet e (patch d) = ball 0 d := by
    ext x
    constructor
    · intro hx
      have hh : ‖angle (rotate x)‖ < d := hx.2.2
      rw [g.inverse x (mem_ball_zero_iff.mp hx.1)] at hh
      exact mem_ball_zero_iff.mpr hh
    exact fun hx => ⟨ball_subset_ball he hx,h.mem_patch (mem_ball_zero_iff.mp hx)⟩
  have hm : linkMass e (patch d) = linkMass d (patch d) := by
    rw [linkMass,linkMass,hp,h.pull_patch]
  have ha := (open_patch d).measurableSet
  apply (ENNReal.ofReal_eq_ofReal_iff h.scale_pos.le g.scale_pos.le).mp
  apply (ENNReal.mul_left_inj h.mass_positive.ne' h.mass_finite.ne).mp
  rw [h.mass_eq ha (Subset.refl _),← hm,g.mass_eq ha hi]

theorem scale_eq : linkScale d = linkScale e := by
  rcases le_total d e with he|he
  · exact h.scale_of_le g he
  exact (g.scale_of_le h he).symm

theorem jac_eq : haarJac d = haarJac e := by
  funext x
  rw [haarJac,haarJac,h.scale_eq g]

end KS.Cube.LinkBox
