import KSRefinement.Tent
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Actual Fourier spaces and operators for the centered block

The unscaled Hilbert norm on an alias array is the Euclidean norm.
Each fiber retains all three link components including the zero mode.
The antisymmetric tensor for the curl is divided by √2.
-/

noncomputable section
namespace KS.Fiber
open Finset Real Tent
open scoped ComplexConjugate

abbrev Dir := Fin 3
abbrev Momentum := Dir → ℝ
abbrev Alias (N : ℕ) := Dir → Fin N
abbrev Scalar (N : ℕ) := EuclideanSpace ℂ (Alias N)
abbrev Vector := EuclideanSpace ℂ Dir
abbrev Links (N : ℕ) := EuclideanSpace ℂ (Alias N × Dir)
abbrev Faces (N : ℕ) := EuclideanSpace ℂ (Alias N × Dir × Dir)

variable {N : ℕ}

def eu {I : Type} [Fintype I] (f : I → ℂ) : EuclideanSpace ℂ I :=
  (WithLp.equiv 2 (I → ℂ)).symm f

@[simp] theorem eu_apply {I : Type} [Fintype I] (f : I → ℂ) (i : I) : eu f i = f i := rfl

theorem norm_sq {I : Type} [Fintype I] (x : EuclideanSpace ℂ I) :
    ‖x‖^2 = ∑ i, ‖x i‖^2 := PiLp.norm_sq_eq_of_L2 _ x

theorem links_sq (x : Links N) : ‖x‖^2 = ∑ m, ∑ i, ‖x (m,i)‖^2 := by
  rw [norm_sq,Fintype.sum_prod_type]

def q (θ : Momentum) (m : Alias N) (i : Dir) :=
  (N:ℂ) * (phase (shifted θ m i / N) - 1)

def Q (θ : Momentum) (i : Dir) := phase (θ i) - 1

def lambda (θ : Momentum) (m : Alias N) := lap N (shifted θ m)

def frequency (θ : Momentum) := √(freqSq θ)

def M (N : ℕ) (θ : Momentum) : Scalar N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => ∑ m, (vertex N (shifted θ m):ℂ) * v m
    map_add' := by intros; simp [mul_add,sum_add_distrib]
    map_smul' := by
      intro a v
      simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }

def Mstar (N : ℕ) (θ : Momentum) : ℂ →L[ℂ] Scalar N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => eu fun m => (vertex N (shifted θ m):ℂ) * z
    map_add' := by intros; ext; simp [mul_add]
    map_smul' := by
      intro c z
      apply PiLp.ext
      exact fun _ => mul_left_comm _ _ _ }

def L (N : ℕ) (θ : Momentum) : Links N →L[ℂ] Vector :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => eu fun i => ∑ m, link N (shifted θ m) i * x (m,i)
    map_add' := by intros; apply PiLp.ext; intro; simp [mul_add,sum_add_distrib]
    map_smul' := by
      intro a v
      apply PiLp.ext
      intro i
      simp only [eu_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }

def grad (N : ℕ) (θ : Momentum) : Scalar N →L[ℂ] Links N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => eu fun e => q θ e.1 e.2 * v e.1
    map_add' := by intros; apply PiLp.ext; intro; simp [mul_add]
    map_smul' := by intros; apply PiLp.ext; exact fun _ => mul_left_comm _ _ _ }

def coarse (θ : Momentum) : ℂ →L[ℂ] Vector :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => eu fun i => Q θ i * z
    map_add' := by intros; apply PiLp.ext; intro; simp [mul_add]
    map_smul' := by intros; apply PiLp.ext; exact fun _ => mul_left_comm _ _ _ }

def divergence (N : ℕ) (θ : Momentum) : Links N →L[ℂ] Scalar N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => eu fun m => ∑ i, conj (q θ m i) * x (m,i)
    map_add' := by intros; apply PiLp.ext; intro; simp [mul_add,sum_add_distrib]
    map_smul' := by
      intros
      apply PiLp.ext
      intro m
      simp only [eu_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }

def curl (N : ℕ) (θ : Momentum) : Links N →L[ℂ] Faces N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => eu fun e =>
      (q θ e.1 e.2.1 * x (e.1,e.2.2) - q θ e.1 e.2.2 * x (e.1,e.2.1)) / (√2:ℝ)
    map_add' := by
      intros
      apply PiLp.ext
      intro
      simp only [eu_apply,PiLp.add_apply]
      ring
    map_smul' := by
      intros
      apply PiLp.ext
      intro
      simp only [eu_apply,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
      ring }

def low (hN : 0 < N) : Links N →L[ℂ] Links N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => eu fun e => if e.1 = origin hN then x e else 0
    map_add' := by
      intros
      apply PiLp.ext
      intro i
      by_cases h : i.1 = origin hN <;> simp [h]
    map_smul' := by
      intros
      apply PiLp.ext
      intro i
      by_cases h : i.1 = origin hN <;> simp [h] }

def eval (hN : 0 < N) : Scalar N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => v (origin hN)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def ratio (θ : Momentum) (m : Alias N) := freqSq θ / lambda θ m

def J (N : ℕ) (θ : Momentum) : Scalar N →L[ℂ] Scalar N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => eu fun m => (ratio θ m : ℂ) * v m
    map_add' := by intros; apply PiLp.ext; intro; simp [mul_add]
    map_smul' := by intros; apply PiLp.ext; exact fun _ => mul_left_comm _ _ _ }

def energy (θ : Momentum) (x : Links N) :=
  ∑ m, lambda θ m * ∑ i, ‖x (m,i)‖^2

def gradNorm (θ : Momentum) (x : Links N) := √(energy θ x)

end KS.Fiber
