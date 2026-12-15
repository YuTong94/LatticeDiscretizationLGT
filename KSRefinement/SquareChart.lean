import KSRefinement.LevelDeterminant

/-!
# Square maps with a uniformly invertible frozen derivative

We solve the translated equation by the contraction already used for the
hard constraint. For square maps the kernel projection vanishes and
rectification is just left multiplication by the frozen inverse.
-/
noncomputable section
namespace KS.Decay
open Filter Metric Topology
open scoped Matrix

variable {X Z : Type} [Fintype X] [DecidableEq X] [PseudoMetricSpace Z]
  {p : X → Z} {L R : Matrix X X ℝ} {f : (X → ℝ) → X → ℝ} {r η : ℝ}
  {x y z : X → ℝ}

def squareInverse (L R : Matrix X X ℝ) (f : (X → ℝ) → X → ℝ) (r : ℝ) (y : X → ℝ) :=
  unrectify L R f r (R *ᵥ y)

def frozenIteration (R : Matrix X X ℝ) (f : (X → ℝ) → X → ℝ) (y z : X → ℝ) :=
  z + R *ᵥ (y - f z)

namespace LevelChart
variable (h : LevelChart p L R f r η)
include h

theorem left : R*L = 1 := Matrix.mul_eq_one_comm.mp h.right

theorem square_rectify (x : X → ℝ) : rectify L R f x = R *ᵥ f x := by
  rw [rectify_eq,h.left,sub_self,Matrix.zero_mulVec,zero_add]

theorem square_lower (hx : ‖x‖ ≤ r) (hz : ‖z‖ ≤ r) :
    ‖x-z‖ ≤ 2*‖R *ᵥ (f x - f z)‖ := by
  rw [Matrix.mulVec_sub,← h.square_rectify,← h.square_rectify]
  exact h.lower hx hz

theorem square_undo (hz : ‖z‖ ≤ r) : squareInverse L R f r (f z) = z := by
  rw [squareInverse,← h.square_rectify,h.undo hz]

theorem square_solve (hs : ‖R *ᵥ (y - f 0)‖ < r/2) :
    let z := squareInverse L R f r y
    ‖z‖ < r ∧ f z = y ∧
      (∀ w, ‖w‖ ≤ r → f w = y → w = z) ∧
      Tendsto (fun n : ℕ => (frozenIteration R f y)^[n] 0) atTop (𝓝 z) := by
  have ha (u : X → ℝ) :
      R *ᵥ ((f u - y) - L *ᵥ u) = liftError L R f u - R *ᵥ y := by
    rw [sub_right_comm,Matrix.mulVec_sub,liftError]
  have hb : ‖(1-R*L) *ᵥ (0:X → ℝ)‖ + ‖R *ᵥ (f 0 - y)‖ < (1-1/2)*r := by
    rw [Matrix.mulVec_zero,norm_zero,zero_add,← neg_sub y,Matrix.mulVec_neg,norm_neg]
    linarith
  have hc (u : X → ℝ) (hu : u ∈ closedBall 0 r) (w : X → ℝ) (hw : w ∈ closedBall 0 r) :
      ‖R *ᵥ (f u - y - L *ᵥ u) - R *ᵥ (f w - y - L *ᵥ w)‖ ≤ 1/2 * ‖u-w‖ := by
    rw [ha,ha,sub_sub_sub_cancel_right]
    exact h.contraction (mem_closedBall_zero_iff.mp hu) (mem_closedBall_zero_iff.mp hw)
  obtain ⟨z,hz,hf,_,_,ht⟩ := solve_constraint (C := fun u => f u-y) (y := 0)
    h.right h.radius (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hb hc
  have he := sub_eq_zero.mp hf
  have hg : squareInverse L R f r y = z := he ▸ h.square_undo hz.le
  dsimp only
  rw [hg]
  refine ⟨hz,he,fun w hw he' => ?_,?_⟩
  · exact (h.square_undo hw).symm.trans ((congrArg (squareInverse L R f r) he').trans hg)
  have heq : frozenIteration R f y = fun u =>
      (1-R*L) *ᵥ (0:X → ℝ) - R *ᵥ (f u - y - L *ᵥ u) := by
    ext1 u
    rw [frozenIteration,Matrix.mulVec_zero,Matrix.mulVec_sub,Matrix.mulVec_sub,
      Matrix.mulVec_sub,Matrix.mulVec_mulVec,h.left,Matrix.one_mulVec]
    abel
  rw [heq]
  exact ht

theorem square_matrix (z : X → ℝ) :
    Flat.jacobian f z = L * (1 + liftMatrix L R f z) := by
  rw [liftMatrix,Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,h.right,Matrix.one_mul]
  abel

theorem square_det (hl : 0 < L.det) (hz : ‖z‖ ≤ r) : 0 < (Flat.jacobian f z).det := by
  rw [h.square_matrix z,Matrix.det_mul]
  exact mul_pos hl (h.rect_pos hz)

theorem square_inverse (hz : ‖z‖ ≤ r) :
    let J := Flat.jacobian f z
    J*J⁻¹ = 1 ∧ J⁻¹*J = 1 ∧ J⁻¹ = (1+liftMatrix L R f z)⁻¹ * R := by
  let M := 1 + liftMatrix L R f z
  obtain ⟨ha,hb,_⟩ := h.inverse hz
  have hl : (M⁻¹ * R) * Flat.jacobian f z = 1 := by
    rw [h.square_matrix z,Matrix.mul_assoc,← Matrix.mul_assoc R,h.left,Matrix.one_mul]
    exact hb
  have hr : Flat.jacobian f z * (M⁻¹ * R) = 1 := by
    rw [h.square_matrix z,Matrix.mul_assoc,← Matrix.mul_assoc M,ha,Matrix.one_mul,h.right]
  dsimp only
  rw [Matrix.inv_eq_left_inv hl]
  exact ⟨hr,hl,rfl⟩

theorem square_smooth_inverse (hz : ‖z‖ < r) :
    HasFDerivAt (squareInverse L R f r)
      (Matrix.toLin' (Flat.jacobian f z)⁻¹).toContinuousLinearMap (f z) ∧
    ∀ n : ℕ, ContDiffAt ℝ n (squareInverse L R f r) (f z) := by
  obtain ⟨ha,hb,_⟩ := h.square_inverse hz.le
  have he : (Matrix.toLin' (Flat.jacobian f z)).toContinuousLinearMap = fderiv ℝ f z :=
    ContinuousLinearMap.ext fun u => Flat.jacobian_apply f z u
  refine smooth_selected_inverse ha hb (h.smooth z hz.le)
    (by rw [he]; exact (h.diff hz.le).hasFDerivAt) ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
  exact h.square_undo (le_of_lt hw)

end LevelChart
end KS.Decay
