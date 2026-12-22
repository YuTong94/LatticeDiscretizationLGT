import KSRefinement.TrackMotion
import KSRefinement.TrackForce

/-!
# The flat gradient of the magnetic polynomial

Pair two sides of the square with the two sides of the opposite
route. The four terms in the product rule can then be grouped by
link without any distinctness assumption on the four entries.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

def face {A : Type} [Mul A] (X : Link N → A) (x : Vertex N) : A × A :=
  (X (x,0)*X (x+axis 0,1), X (x,1)*X (x+axis 1,0))

def magnetic (X : Frame N) : ℝ := ∑ x : Vertex N, (1 - ⟪(face X x).1,(face X x).2⟫)

def innerSum (X Y : Frame N) : ℝ := ∑ e : Link N, ⟪X e,Y e⟫

theorem magnetic_base (U : Config N) : magnetic (base U) = energy U := by
  unfold magnetic Energy.energy
  refine sum_congr rfl fun x _ => ?_
  rw [← Torus.square,Torus.square_eq]
  simp only [face,base,Quaternion.inner_def,star_mul,normalizedTrace,Submonoid.coe_mul,
    mul_assoc]
  rfl

theorem quat_cyclic (a b : Quat) : (a*b).re = (b*a).re := by
  rw [Quaternion.re_mul,Quaternion.re_mul]
  ring

theorem right_pair (a b c : Quat) : ⟪a*b,c⟫ = ⟪c*star b,a⟫ := by
  rw [real_inner_comm a (c*star b),Quaternion.inner_def,Quaternion.inner_def,
    star_mul,star_star,mul_assoc]

theorem left_pair (a b c : Quat) : ⟪a*b,c⟫ = ⟪star a*c,b⟫ := by
  rw [real_inner_comm b (star a*c),Quaternion.inner_def,Quaternion.inner_def,
    star_mul,star_star,← mul_assoc b,quat_cyclic _ a,mul_assoc]

def variation (A B C D a b c d : Quat) :=
  ⟪D*C*star B,a⟫ + ⟪star A*(D*C),b⟫ + (⟪star D*(A*B),c⟫ + ⟪A*B*star C,d⟫)

theorem pair_deriv {A B C D : ℝ → Quat} {a b c d : Quat} {t : ℝ}
    (ha : HasDerivAt A a t) (hb : HasDerivAt B b t)
    (hc : HasDerivAt C c t) (hd : HasDerivAt D d t) :
    HasDerivAt (fun u => ⟪A u * B u,D u * C u⟫)
      (variation (A t) (B t) (C t) (D t) a b c d) t := by
  have he := (ha.fun_mul hb).inner ℝ (hd.fun_mul hc)
  rw [inner_add_right,inner_add_left,real_inner_comm (d*C t),
    real_inner_comm (D t*c),right_pair a,left_pair (A t) b,
    right_pair d,left_pair (D t) c,add_comm (⟪A t * B t * star (C t),d⟫),add_comm] at he
  exact he

def faceVariation (X Y : Frame N) (x : Vertex N) :=
  variation (X (x,0)) (X (x+axis 0,1)) (X (x+axis 1,0)) (X (x,1))
    (Y (x,0)) (Y (x+axis 0,1)) (Y (x+axis 1,0)) (Y (x,1))

theorem sum_translate (F : Vertex N → ℝ) (a : Vertex N) :
    (∑ x, F x) = ∑ x, F (x-a) := by
  simpa only [Equiv.subRight_apply] using ((Equiv.subRight a).sum_comp F).symm

theorem regroup (X Y : Frame N) :
    ∑ x, faceVariation X Y x = innerSum (staple X) Y := by
  let a := fun x : Vertex N => ⟪X (x,1)*X (x+axis 1,0)*star (X (x+axis 0,1)),Y (x,0)⟫
  let b := fun x : Vertex N => ⟪star (X (x,0))*(X (x,1)*X (x+axis 1,0)),Y (x+axis 0,1)⟫
  let c := fun x : Vertex N => ⟪star (X (x,1))*(X (x,0)*X (x+axis 0,1)),Y (x+axis 1,0)⟫
  let d := fun x : Vertex N => ⟪X (x,0)*X (x+axis 0,1)*star (X (x+axis 1,0)),Y (x,1)⟫
  change (∑ x, (a x+b x+(c x+d x))) = _
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_translate b (axis 0),
    sum_translate c (axis 1),← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,
    innerSum,Fintype.sum_prod_type (fun e : Link N => ⟪staple X e,Y e⟫)]
  refine sum_congr rfl fun x _ => ?_
  simp only [Fin.sum_univ_two,a,b,c,d,staple,Pi.add_apply,Pi.mul_apply,Pi.star_apply,
    comp_apply,up₁,up₂,up₃,low₁,low₂,low₃,across,show (0:Fin 2).rev = 1 by rfl,
    show (1:Fin 2).rev = 0 by rfl,sub_add_cancel,inner_add_left,mul_assoc]
  ring

theorem magnetic_deriv {F : ℝ → Frame N} {t : ℝ}
    (hf : ∀ e, HasDerivAt (fun u => F u e) (Y e) t) :
    HasDerivAt (fun u => magnetic (F u)) (-innerSum (staple (F t)) Y) t := by
  rw [← regroup,← sum_neg_distrib]
  exact HasDerivAt.fun_sum fun x _ => (pair_deriv (hf (x,0)) (hf (x+axis 0,1))
    (hf (x+axis 1,0)) (hf (x,1))).const_sub 1

end KS.Microscopic.Path
