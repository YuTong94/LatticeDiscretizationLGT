import KSRefinement.SaddleTest

/-!
# Translation invariance and the elliptic estimate on each fine mode

A translation-invariant Hessian preserves each fine frequency.
Testing the full elliptic operator on just that frequency gives the
two-derivative bound without inverting its symbol at the origin.
-/

noncomputable section
namespace KS.Fiber
open Finset Real
open scoped InnerProductSpace

variable {N : ℕ} {θ : Momentum} {a b : ℝ} {K : Links N →L[ℂ] Links N}

def mode (m : Alias N) : Links N →L[ℂ] Vector :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => eu fun i => x (m,i)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def place (m : Alias N) : Vector →L[ℂ] Links N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => eu fun e => if e.1 = m then v e.2 else 0
    map_add' := by
      intros
      apply PiLp.ext
      rintro ⟨l,i⟩
      by_cases h : l = m <;> simp [h]
    map_smul' := by
      intros
      apply PiLp.ext
      rintro ⟨l,i⟩
      by_cases h : l = m <;> simp [h] }

@[simp] theorem mode_apply (m : Alias N) (x : Links N) (i : Dir) :
    mode m x i = x (m,i) := rfl

@[simp] theorem place_apply (m : Alias N) (v : Vector) (l : Alias N) (i : Dir) :
    place m v (l,i) = if l = m then v i else 0 := rfl

@[simp] theorem mode_place (m : Alias N) (v : Vector) : mode m (place m v) = v := by
  apply PiLp.ext
  simp

theorem sq_mode_sum (x : Links N) : ‖x‖^2 = ∑ m, ‖mode m x‖^2 := by
  rw [links_sq]
  exact sum_congr rfl fun m _ => (norm_sq (mode m x)).symm

theorem mode_le (m : Alias N) (x : Links N) : ‖mode m x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq_mode_sum]
  exact single_le_sum (f := fun l => ‖mode l x‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)

theorem energy_mode (θ : Momentum) (x : Links N) :
    energy θ x = ∑ m, lambda θ m * ‖mode m x‖^2 := by
  apply sum_congr rfl
  intro m _
  rw [norm_sq]
  rfl

theorem energy_place (θ : Momentum) (m : Alias N) (v : Vector) :
    energy θ (place m v) = lambda θ m * ‖v‖^2 := by
  rw [energy,sum_eq_single m]
  · rw [norm_sq]; simp
  · intro l _ hl
    simp [hl]
  simp

theorem place_inner (m : Alias N) (v : Vector) (x : Links N) :
    ⟪place m v,x⟫_ℂ = ⟪v,mode m x⟫_ℂ := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,sum_eq_single m,PiLp.inner_apply]
  · simp
  · intro l _ hl
    simp [hl]
  simp

/-- Invariance of each three-component Fourier block. -/
def Diagonal (K : Links N →L[ℂ] Links N) : Prop :=
  ∀ (m : Alias N) x, mode m (K (place m (mode m x))) = mode m (K x)

theorem Diagonal.full (h : Diagonal K) (θ : Momentum) : Diagonal (Fiber.full θ K) := by
  intro m x
  rw [full_apply,full_apply,map_add,map_add,h]
  congr 1
  apply PiLp.ext
  simp

namespace Quadratic

theorem mode_bound (q : Quadratic θ a b K) (hd : Diagonal K) (m : Alias N) (x : Links N) :
    a * lambda θ m * ‖mode m x‖ ≤ ‖mode m (full θ K x)‖ := by
  by_cases h : mode m x = 0
  · simp [h]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  have hh := q.full_lower (place m (mode m x))
  rw [energy_place,place_inner,hd.full] at hh
  rw [mul_assoc,← sq,mul_comm (‖mode m (full θ K x)‖),mul_assoc]
  exact hh.trans (re_le _ _)

end Quadratic
end KS.Fiber
