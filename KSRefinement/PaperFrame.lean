import KSRefinement.PaperHamiltonian
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Pauli coordinates on the link tangent spaces

The coefficient of each unit tangent is four times its round inner
product with the vector. The factor is fixed by the Casimir metric.
-/
noncomputable section
namespace KS.Paper
open Wilson Hamiltonian
open scoped RealInnerProductSpace
abbrev Q := Quaternion ℝ

def generator (j : Fin 3) : Q := (-(1/2):ℝ) • axisQ j.rev

theorem generator_re (j : Fin 3) : (generator j).re = 0 := by
  fin_cases j <;> norm_num [generator,axisQ,Fin.rev]

theorem rotation_deriv (j : Fin 3) :
    HasDerivAt (fun t => (rotation j t : Q)) (generator j) 0 := by
  have h₀ : HasDerivAt (circle j.rev) ((1/2:ℝ) • axisQ j.rev) (-(0:ℝ)) := by
    rw [neg_zero]
    exact circle_deriv _
  have h := h₀.scomp (𝕜 := ℝ) (0 : ℝ) (hasDerivAt_neg' (0:ℝ))
  simpa only [neg_zero,Function.comp_def,smul_smul,neg_mul,one_mul] using h

theorem tangent_frame {x : Q} (hx : x.re = 0) :
    x = ∑ j, (4 * ⟪x,generator j⟫) • generator j := by
  ext <;> norm_num [Fin.sum_univ_succ,generator,Fin.rev,axisQ,Quaternion.inner_def,
    Quaternion.mul_re,hx] <;> ring

theorem frame (q : SU2) (x : Q) (hx : ⟪(q:Q),x⟫ = 0) :
    x = ∑ j, (4 * ⟪x,generator j * (q:Q)⟫) • (generator j * (q:Q)) := by
  have ha : (x * star (q:Q)).re = 0 := (real_inner_comm _ _).trans hx
  have he := congrArg (· * (q:Q)) (tangent_frame ha)
  dsimp only at he
  rw [mul_assoc,unitary.star_mul_self_of_mem q.property,mul_one,Finset.sum_mul] at he
  refine he.trans (Finset.sum_congr rfl ?_)
  intro j _
  rw [smul_mul_assoc,Quaternion.inner_def,Quaternion.inner_def,star_mul,mul_assoc]

variable {n : ℕ}

def direction (e : Energy.Link n) (j : Fin 3) (U : Config n) : Energy.Ambient n :=
  (WithLp.equiv 2 _).symm fun d => if d = e then generator j * Energy.embed U d else 0

theorem direction_tangent (e : Energy.Link n) (j : Fin 3) (U : Config n) :
    Energy.Tangent U (direction e j U) := by
  intro d
  change ⟪Energy.embed U d, if d = e then generator j * Energy.embed U d else (0:Q)⟫ = 0
  split
  · rw [real_inner_comm,Quaternion.inner_def,mul_assoc]
    change (generator j * ((U d.1 d.2:Q) * star (U d.1 d.2:Q))).re = 0
    rw [unitary.mul_star_self_of_mem (U d.1 d.2).property,mul_one,generator_re]
  · rw [inner_zero_right]

variable [NeZero n]

theorem rotate_deriv (e : Energy.Link n) (j : Fin 3) (U : Config n) :
    HasDerivAt (fun t => Energy.embed (rotate e j t U)) (direction e j U) 0 := by
  let F (t : ℝ) (d : Energy.Link n) := (rotate e j t U d.1 d.2 : Q)
  let V (d : Energy.Link n) := if d = e then generator j * Energy.embed U d else 0
  have h : HasDerivAt F V 0 := by
    refine hasDerivAt_pi.mpr fun d => ?_
    by_cases he : d = e
    · simp only [F,V,rotate,he,ite_true,Prod.mk.eta]
      exact (rotation_deriv j).mul_const _
    · simp only [F,V,rotate,he,ite_false,Prod.mk.eta]
      exact hasDerivAt_const _ _
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Energy.Link n => Q)).symm
    |>.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ) h

end KS.Paper
