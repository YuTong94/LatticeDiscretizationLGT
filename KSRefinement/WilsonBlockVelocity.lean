import KSRefinement.WilsonSideVelocity

/-!
# The blocked velocity and the first-order covariant expansion along a side
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable {U : Config N} {X Y : Section N} {A B C K L J D E F Z : ℝ}
variable (i j : Fin 2) (x : Vertex N)
open Set
variable {V : ℝ → Config N} {t a b r : ℝ} {s : Set ℝ} {P : ℝ → Section N}
variable {R : Fin 2 → Section N} {S : ℝ}
variable {u : ℝ}
open SpatialHeat
variable {D₀ D₁ : ℝ}
open FlowTransfer
variable {M m n l : ℕ} [NeZero M] {z : Vertex M}

theorem sweep_eq (U : Config N) (X : Section N) (m : ℕ) :
    walk U x i m X - X x = mesh N • sweep U x i m (plus U i X) := by
  induction m with
  | zero => simp only [walk_zero,sub_self,sweep,range_zero,sum_empty,smul_zero]
  | succ m ih =>
    rw [sweep_succ,smul_add,← ih,← walk_step]
    abel

theorem walk_taylor (U : Config N) (X : Section N) (m : ℕ) (h : ‖plus U i (plus U i X)‖ ≤ J) :
    ‖walk U x i m X - X x - (m*mesh N) • plus U i X x‖ ≤ (m*mesh N)^2*J := by
  rw [sweep_eq,mul_comm (m:ℝ),mul_smul,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (mesh_pos N)]
  exact (mul_le_mul_of_nonneg_left (sweep_bound i x U (plus U i X) m h)
    (mesh_pos N).le).trans_eq (by ring)

def blockRate (U : Config N) (m : ℕ) (x : Vertex N) (i : Fin 2) :=
  mesh N • sweep U x i m (WilsonHeat.wind U i)

omit [NeZero M] in
theorem Second.blockRate (h : Second U (curv U) K L J) (hn : N = M*m)
    (x : Vertex N) (i : Fin 2) :
    ‖blockRate U m x i - mesh M • WilsonHeat.wind U i x‖ ≤ mesh M^2*(J+2*K*L) := by
  rw [WilsonHeat.blockRate,← mesh_factor hn,mul_comm (m:ℝ),mul_smul,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (mesh_pos N)]
  exact (mul_le_mul_of_nonneg_left
    (sweep_bound i x U (WilsonHeat.wind U i) m ((h.wind i).slope i)) (mesh_pos N).le).trans_eq (by ring)

theorem Motion.block_deriv (h : Motion V ((N:ℝ)^2) s t)
    (z : Vertex M) (i : Fin 2) (m : ℕ) :
    HasDerivWithinAt (fun u => (block M m (V u) z i : Quat))
      (blockRate (V t) m (aligned N m z) i * (block M m (V t) z i : Quat)) s t := by
  rw [blockRate,smul_mul_assoc]
  exact h.side_moves _ _ _

end KS.WilsonHeat
