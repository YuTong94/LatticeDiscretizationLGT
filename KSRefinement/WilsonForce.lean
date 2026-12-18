import KSRefinement.WilsonCell

/-!
# Exact linkwise gradient of the ambient Wilson action
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]

theorem half_sum (A W : Ambient N) (i j : Fin 2) :
    ∑ x, ⟪partialHalf A W x i j,half A x j i⟫ =
      ∑ x, ⟪W (x,i),near A x i j⟫ + ∑ x, ⟪W (x,j),far A (x-axis i) j i⟫ := by
  simp only [partialHalf, inner_add_left, sum_add_distrib, inner_right (W _), near]
  apply congrArg (_ + ·)
  rw [← Equiv.sum_comp (Equiv.addRight (axis i))
    (fun x => ⟪W (x,j), far A (x-axis i) j i⟫)]
  apply sum_congr rfl
  intro x _
  simp only [Equiv.coe_addRight, far]
  rw [show x + axis i - axis i = x by abel]
  exact inner_left ..

def staples (A : Ambient N) : Ambient N :=
  (WithLp.equiv 2 _).symm fun e : Link N =>
    if e.2 = 0 then staple A e.1 0 1 else staple A e.1 1 0

theorem staples_pair (A W : Ambient N) : ⟪staples A,W⟫ =
    ∑ x, (⟪partialHalf A W x 1 0,half A x 0 1⟫ + ⟪partialHalf A W x 0 1,half A x 1 0⟫) := by
  rw [real_inner_comm,PiLp.inner_apply,Fintype.sum_prod_type,sum_add_distrib,half_sum,half_sum]
  have ht (x : Vertex N) : ∑ i : Fin 2, ⟪W (x,i),staples A (x,i)⟫ =
      ⟪W (x,0),near A x 0 1⟫ + ⟪W (x,0),far A (x-axis 1) 0 1⟫ +
      (⟪W (x,1),near A x 1 0⟫ + ⟪W (x,1),far A (x-axis 0) 1 0⟫) := by
    rw [Fin.sum_univ_two,← inner_add_right,← inner_add_right]
    rfl
  simp only [ht,sum_add_distrib]
  abel

theorem staples_deriv (A W : Ambient N) :
    HasDerivAt (fun t : ℝ => ambientEnergy (A + t • W)) (-⟪staples A,W⟫) 0 := by
  simp only [density,staples_pair,← sum_neg_distrib]
  exact HasDerivAt.fun_sum fun x _ => vary_cell A W x

theorem ambient_eq (U : Config N) : ambientGradient U = -staples (embed U) := by
  apply ext_inner_right ℝ
  intro W
  rw [ambientGradient,InnerProductSpace.toDual_symm_apply,inner_neg_left]
  have h : HasDerivAt (fun t : ℝ => embed U + t • W) W 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const W).const_add (embed U)
  have hd := (differentiable_ambientEnergy _).hasFDerivAt.comp_hasDerivAt _ h
  simpa only [zero_smul,add_zero] using hd.unique (staples_deriv (embed U) W)

def force (U : Config N) := project U (staples (embed U))

theorem gradient_eq (U : Config N) : gradient U = (-1/4 : ℝ) • force U := by
  rw [gradient,ambient_eq,neg_div,neg_smul]
  apply PiLp.ext
  intro e
  change (1/4:ℝ) • (-staples (embed U) e -
    ⟪embed U e,-staples (embed U) e⟫ • embed U e) = -((1/4:ℝ) •
      (staples (embed U) e - ⟪embed U e,staples (embed U) e⟫ • embed U e))
  rw [inner_neg_right,neg_smul,smul_sub,smul_neg,smul_neg,smul_sub]
  abel

end KS.WilsonHeat
