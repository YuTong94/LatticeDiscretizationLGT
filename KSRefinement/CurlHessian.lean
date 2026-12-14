import KSRefinement.AliasBlock

/-!
# Fourier Hessians given by a face weight

The reverse gradient is a separate argument, so that all formulas
also make sense in a complex continuation. At real frequencies it is
the conjugate of the forward gradient.
-/

noncomputable section
namespace KS.Fiber
open Finset Real
open scoped InnerProductSpace ComplexConjugate

abbrev Derivatives (N : ℕ) := Alias N → Dir → ℂ
abbrev FaceIndex (N : ℕ) := Alias N × Dir × Dir

variable {N : ℕ}

def rotate (d : Derivatives N) : Links N →L[ℂ] Faces N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => eu fun e =>
      (d e.1 e.2.1 * x (e.1,e.2.2) - d e.1 e.2.2 * x (e.1,e.2.1)) / (√2:ℝ)
    map_add' := by
      intros; apply PiLp.ext; intro
      simp only [eu_apply,PiLp.add_apply]; ring
    map_smul' := by
      intros; apply PiLp.ext; intro
      simp only [eu_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }

def reverse (d : Derivatives N) : Faces N →L[ℂ] Links N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => eu fun e =>
      ∑ j, d e.1 j * (y (e.1,j,e.2)-y (e.1,e.2,j)) / (√2:ℝ)
    map_add' := by
      intros; apply PiLp.ext; intro
      simp only [eu_apply,PiLp.add_apply,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    map_smul' := by
      intros; apply PiLp.ext; intro
      simp only [eu_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
      exact sum_congr rfl fun _ _ => by ring }

def faceMap (w : FaceIndex N → ℂ) : Faces N →L[ℂ] Faces N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => eu fun e => w e * v e
    map_add' := by intros; apply PiLp.ext; intro; simp [mul_add]
    map_smul' := by intros; apply PiLp.ext; exact fun _ => mul_left_comm _ _ _ }

def fromFaces (d dr : Derivatives N) (w : FaceIndex N → ℂ) :=
  (reverse dr).comp ((faceMap w).comp (rotate d))

theorem rotate_apply (d : Derivatives N) (x : Links N) (m : Alias N) (i j : Dir) :
    rotate d x (m,i,j) = (d m i * x (m,j) - d m j * x (m,i)) / (√2:ℝ) := rfl

theorem reverse_apply (d : Derivatives N) (y : Faces N) (m : Alias N) (i : Dir) :
    reverse d y (m,i) = ∑ j, d m j * (y (m,j,i)-y (m,i,j)) / (√2:ℝ) := rfl

theorem faceMap_apply (w : FaceIndex N → ℂ) (y : Faces N) (e : FaceIndex N) :
    faceMap w y e = w e * y e := rfl

theorem fromFaces_diagonal (d dr : Derivatives N) (w : FaceIndex N → ℂ) :
    Diagonal (fromFaces d dr w) := by
  intro m x
  apply PiLp.ext
  intro i
  simp [fromFaces,reverse_apply,faceMap_apply,rotate_apply]

theorem rotation_adjoint (θ : Momentum) (x : Links N) (y : Faces N) :
    ⟪curl N θ x,y⟫_ℂ = ⟪x,reverse (fun m i => conj (q θ m i)) y⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro m _
  rw [Fintype.sum_prod_type]
  let f (i j : Dir) := conj (q θ m i) * conj (x (m,j)) * y (m,i,j) / (√2:ℝ)
  have hh (i j : Dir) :
      ⟪curl N θ x (m,i,j),y (m,i,j)⟫_ℂ = f i j -
        conj (q θ m j) * conj (x (m,i)) * y (m,i,j) / (√2:ℝ) := by
    rw [curl_apply,RCLike.inner_apply',map_div₀,map_sub,map_mul,map_mul,Complex.conj_ofReal]
    unfold f
    ring
  simp only [hh,sum_add_distrib,sum_sub_distrib]
  rw [sum_comm (f := f),← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [RCLike.inner_apply',reverse_apply,mul_sum]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold f
  ring

def weighted (θ : Momentum) (w : FaceIndex N → ℝ) :=
  fromFaces (q θ) (fun m i => conj (q θ m i)) (fun e => w e)

theorem weighted_pair (θ : Momentum) (w : FaceIndex N → ℝ) (x y : Links N) :
    ⟪x,weighted θ w y⟫_ℂ =
      ∑ e, conj (curl N θ x e) * ((w e:ℂ) * curl N θ y e) := by
  refine (rotation_adjoint θ x (faceMap (fun e => (w e:ℂ)) (curl N θ y))).symm.trans ?_
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun e _ => by rw [RCLike.inner_apply',faceMap_apply]

theorem weighted_value (θ : Momentum) (w : FaceIndex N → ℝ) (x : Links N) :
    (⟪x,weighted θ w x⟫_ℂ).re = ∑ e, w e * ‖curl N θ x e‖^2 := by
  rw [weighted_pair,Complex.re_sum]
  exact sum_congr rfl fun e _ => by
    rw [mul_left_comm,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

theorem weighted_symm (θ : Momentum) (w : FaceIndex N → ℝ) (x y : Links N) :
    ⟪weighted θ w x,y⟫_ℂ = ⟪x,weighted θ w y⟫_ℂ := by
  rw [← inner_conj_symm,weighted_pair,weighted_pair,map_sum]
  apply sum_congr rfl
  intro i _
  simp only [map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
  ring

theorem weighted_quadratic (θ : Momentum) {a b : ℝ} (w : FaceIndex N → ℝ)
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 1 ≤ b)
    (hw : ∀ e, a ≤ w e ∧ w e ≤ b) : Quadratic θ a b (weighted θ w) where
  positive := ha
  small := ha'
  large := hb
  symm := weighted_symm θ w
  lower x := by
    rw [weighted_value,norm_sq,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i).1 (sq_nonneg _)
  upper x := by
    rw [weighted_value,norm_sq,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i).2 (sq_nonneg _)

end KS.Fiber
