import KSRefinement.ComplexFace
import KSRefinement.HolomorphicMatrix

/-!
# Complex momentum version of the gauge-fixed slab system

Keep the elliptic operator and the rank-one correction separate. The
latter is the composition of a row with a column, divided by the
continued vertex Gram scalar.
-/

noncomputable section
namespace KS.Strip
open Fiber Finset Real Metric
open scoped ComplexConjugate

variable {N : ℕ} {θ : Momentum} {z : Point} {c : ℝ}

def average (N : ℕ) (z : Point) : Links N →L[ℂ] Vector :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => eu fun i => ∑ m, link false z m i * x (m,i)
    map_add' := by intros; apply PiLp.ext; intro; simp [mul_add,sum_add_distrib]
    map_smul' := by
      intros
      apply PiLp.ext
      intro i
      simp only [eu_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }

def inject (N : ℕ) (z : Point) : Vector →L[ℂ] Links N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => eu fun e => link true z e.1 e.2 * v e.2
    map_add' := by intros; apply PiLp.ext; intro; simp [mul_add]
    map_smul' := by intros; apply PiLp.ext; exact fun _ => mul_left_comm _ _ _ }

def flux (N : ℕ) (z : Point) : Links N →L[ℂ] Scalar N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => eu fun m => ∑ i, diff true z m i * x (m,i)
    map_add' := by intros; apply PiLp.ext; intro; simp [mul_add,sum_add_distrib]
    map_smul' := by
      intros
      apply PiLp.ext
      intro i
      simp only [eu_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }

def gradient (N : ℕ) (z : Point) : Scalar N →L[ℂ] Links N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => eu fun e => diff false z e.1 e.2 * v e.1
    map_add' := by intros; apply PiLp.ext; intro; simp [mul_add]
    map_smul' := by intros; apply PiLp.ext; exact fun _ => mul_left_comm _ _ _ }

def row (N : ℕ) (z : Point) : Links N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (gram N z)⁻¹ * ∑ m, vertex z m * flux N z x m
    map_add' := by intros; simp [mul_add,sum_add_distrib]
    map_smul' := by
      intro a x
      simp only [map_smul,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
      rw [mul_left_comm a (gram N z)⁻¹,mul_sum _ _ a]
      congr 1
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }

def column (N : ℕ) (z : Point) : ℂ →L[ℂ] Links N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun t => eu fun e => diff false z e.1 e.2 * (vertex z e.1 * t)
    map_add' := by intros; apply PiLp.ext; intro; simp [mul_add]
    map_smul' := by
      intros; apply PiLp.ext; intro
      simp only [eu_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }

def elastic (N : ℕ) (c : ℝ) (z : Point) : Links N →L[ℂ] Links N :=
  fromFaces (diff false z) (diff true z) (weight c z)

def elliptic (N : ℕ) (c : ℝ) (z : Point) :=
  elastic N c z + (gradient N z).comp (flux N z)

def restricted (N : ℕ) (c : ℝ) (z : Point) :=
  elliptic N c z - (column N z).comp (row N z)

def system (N : ℕ) (c : ℝ) (z : Point) : Pair N →L[ℂ] Pair N :=
  ((restricted N c z).coprod (inject N z)).prod
    ((average N z).comp (ContinuousLinearMap.fst ℂ _ _))

theorem average_apply (z : Point) (x : Links N) (i : Dir) :
    average N z x i = ∑ m, link false z m i * x (m,i) := rfl

theorem inject_apply (z : Point) (v : Vector) (m : Alias N) (i : Dir) :
    inject N z v (m,i) = link true z m i * v i := rfl

theorem flux_apply (z : Point) (x : Links N) (m : Alias N) :
    flux N z x m = ∑ i, diff true z m i * x (m,i) := rfl

theorem gradient_apply (z : Point) (x : Scalar N) (m : Alias N) (i : Dir) :
    gradient N z x (m,i) = diff false z m i * x m := rfl

theorem row_apply (z : Point) (x : Links N) :
    row N z x = (gram N z)⁻¹ * ∑ m, vertex z m * flux N z x m := rfl

theorem column_apply (z : Point) (t : ℂ) (m : Alias N) (i : Dir) :
    column N z t (m,i) = diff false z m i * (vertex z m * t) := rfl

theorem elliptic_apply (c : ℝ) (z : Point) (x : Links N) :
    elliptic N c z x = elastic N c z x + gradient N z (flux N z x) := rfl

theorem system_apply (c : ℝ) (z : Point) (p : Pair N) :
    system N c z p =
      (elliptic N c z p.1 - column N z (row N z p.1) + inject N z p.2,average N z p.1) := rfl

theorem average_real (N : ℕ) (θ : Momentum) : average N (center θ) = L N θ := by
  ext x i
  simp [average_apply]

theorem inject_real (N : ℕ) (θ : Momentum) : inject N (center θ) = Lstar N θ := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  rintro ⟨m,i⟩
  simp [inject_apply]

theorem gradient_real (N : ℕ) (θ : Momentum) : gradient N (center θ) = grad N θ := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  rintro ⟨m,i⟩
  simp [gradient_apply]

theorem flux_real (N : ℕ) (θ : Momentum) : flux N (center θ) = divergence N θ := by
  ext x i
  simp [flux_apply]

theorem row_real (θ : Momentum) (x : Links N) :
    row N (center θ) x = coefficient N θ (divergence N θ x) := by
  simp [row_apply,flux_real,coefficient_apply]

theorem column_real (N : ℕ) (θ : Momentum) (t : ℂ) :
    column N (center θ) t = grad N θ (Mstar N θ t) := by
  apply PiLp.ext
  rintro ⟨m,i⟩
  simp [column_apply]

theorem elastic_real (N : ℕ) (c : ℝ) (θ : Momentum) :
    elastic N c (center θ) = Slab.hessian N c θ := by
  unfold elastic Slab.hessian weighted
  rw [show diff false (center θ) = (q θ : Derivatives N) from funext fun m => funext (diff_real θ m),
    show (diff true (center θ) : Derivatives N) = _ from funext fun m => funext (diff_reverse θ m),
    show (weight c (center θ) : FaceIndex N → ℂ) = _ from funext (weight_real c θ)]

theorem elliptic_real (N : ℕ) (c : ℝ) (θ : Momentum) :
    elliptic N c (center θ) = full θ (Slab.hessian N c θ) := by
  rw [elliptic,elastic_real,gradient_real,flux_real]; rfl

theorem system_real (N : ℕ) (c : ℝ) (θ : Momentum) :
    system N c (center θ) = saddle θ (Slab.hessian N c θ) := by
  apply ContinuousLinearMap.ext
  intro p
  rw [system_apply,elliptic_real,full_apply,row_real,column_real,average_real,
    inject_real,saddle_apply,fixed_apply,P_apply,map_sub,add_sub_assoc]

end KS.Strip
