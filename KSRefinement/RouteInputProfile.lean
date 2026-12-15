import KSRefinement.RouteLocalization
import KSRefinement.SpatialPairResponse

/-!
# One noise coordinate in the joint input of a later reconstruction

The coordinate is either fresh or enters through the Gaussian background.
These alternatives keep one spatial center for the entire column.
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


variable {r : Fin R.J}

theorem oneInput_other (hA : A.Regular) (ρ : ℝ) (r : Fin R.J)
    {a : R.Index} (h : p ≠ a.1) : R.oneInput hA ρ r p a = 0 := by
  have he : R.projectShell p (R.impulse a) = 0 := by
    funext i
    by_cases hi : i = p
    · subst i
      rw [projectShell_self]
      obtain ⟨q,b⟩ := a
      exact impulse_other h b
    exact projectShell_other hi _
  rw [oneInput,he,map_zero]

namespace Kernels
variable (h : Kernels hA k ρ)

def inputCost := (2:ℝ)^k * h.pointCost + √ρ

theorem inputCost_nonneg : 0 ≤ h.inputCost :=
  add_nonneg (mul_nonneg (by positivity) h.pointCost_nonneg) (sqrt_nonneg _)

omit [NeZero T] in
theorem oneInput_cost (r p : Fin R.J) :
    0 ≤ h.inputCost * R.spacing r * R.strength p :=
  mul_nonneg (mul_nonneg h.inputCost_nonneg (R.spacing_pos _).le) (R.strength_pos _).le

theorem fresh_profile (r : Fin R.J) (e : R.Axes r) :
    InputProfile (R.oneInput hA ρ r r ⟨r,e⟩) (foot (R.shellPos r e)) h.shellRate (R.spacing r)
      (h.inputCost * R.spacing r * R.strength r) := by
  have he : R.gaussianField hA ρ (r.val+1) (R.projectShell r (R.impulse ⟨r,e⟩)) = 0 := by
    rw [gaussian_single,if_neg (Nat.not_succ_le_self _)]
  have hi : R.oneInput hA ρ r r ⟨r,e⟩ =
      (0,√(R.variance ρ r) • Flat.unit e) := by
    simp only [oneInput,gaussianInput,ContinuousLinearMap.prod_apply,ContinuousLinearMap.smul_apply,
      he,smul_zero,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
      projectShell_self,impulse_self,normalScale,ContinuousLinearMap.id_apply]
  rw [hi]
  rintro (i|i)
  · change |(0:ℝ)| * _ ≤ _
    simpa only [abs_zero,zero_mul] using h.oneInput_cost r r
  change |√(R.variance ρ r) * Flat.unit e i| *
    exp (h.shellRate * SpatialHeat.separation (foot (R.shellPos r i)) (foot (R.shellPos r e)) /
      R.spacing r) ≤ _
  by_cases ht : i = e
  · subst i
    rw [Flat.unit,Pi.single_eq_same,mul_one,abs_of_nonneg (sqrt_nonneg _),
      SpatialHeat.separation,SpatialHeat.cells_self,mul_zero,mul_zero,zero_div,exp_zero,mul_one,
      normal_size R _ h.positive]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg (by positivity) h.pointCost_nonneg))
      (R.spacing_pos _).le) (R.strength_pos _).le
  rw [Flat.unit,Pi.single_eq_of_ne ht,mul_zero,abs_zero,zero_mul]
  exact h.oneInput_cost r r

theorem input_profile (r p : Fin R.J) (a : R.Index) :
    ∃ z, InputProfile (R.oneInput hA ρ r p a) z h.shellRate (R.spacing p)
      (h.inputCost * R.spacing r * R.strength p) := by
  obtain ⟨q,e⟩ := a
  by_cases hv : p = q
  · subst q
    by_cases hp : r = p
    · subst p
      exact ⟨_,h.fresh_profile r e⟩
    have hz := (h.gaussian_localized (r.val+1) p ⟨p,e⟩).scale (R.spacing_pos (r.val+1)).le
    have hC : R.spacing (r.val+1) * (h.pointCost * R.strength p) ≤
        h.inputCost * R.spacing r * R.strength p := by
      apply (mul_le_mul_of_nonneg_right (parent_spacing r)
        (mul_nonneg h.pointCost_nonneg (R.strength_pos p).le)).trans
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (sqrt_nonneg ρ)) (R.spacing_pos r).le) (R.strength_pos p).le)
      exact le_of_eq (by ring)
    obtain ⟨z,hz⟩ := hz.mono hC
    have hi : R.oneInput hA ρ r p ⟨p,e⟩ =
        (R.spacing (r.val+1) • R.linearPart hA ρ (r.val+1) p (R.impulse ⟨p,e⟩),0) := by
      simp only [oneInput,gaussianInput,ContinuousLinearMap.prod_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
        projectShell_other hp,map_zero,linearPart]
    rw [hi]
    refine ⟨z,?_⟩
    rintro (i|i)
    · exact hz i
    change |(0:ℝ)| * _ ≤ _
    simpa only [abs_zero,zero_mul] using h.oneInput_cost r p
  rw [oneInput_other hA ρ r (a := ⟨q,e⟩) hv]
  refine ⟨0,?_⟩
  rintro (i|i) <;> change |(0:ℝ)| * _ ≤ _ <;>
    simpa only [abs_zero,zero_mul] using h.oneInput_cost r p

end Kernels
end KS.Tile.Route
