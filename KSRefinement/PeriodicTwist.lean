import KSRefinement.CoverJacobian
import KSRefinement.ClassicalHessian

/-!
# Periodic lift of the transported section

Only the sample on free bonds is stored. The full cover formula is
recovered by zero extension across each tree, including on short tori.
-/
noncomputable section
namespace KS.Flat
open Axial Cover Cube Grid
open scoped Classical Matrix

variable {N T k : ℕ} [NeZero N] [NeZero T]

def feed (y : Target N T → ℝ) : Coordinates := fun e i => y ((project N T e.1,e.2),i)

def push (k : ℕ) (B : Links) (y : Target N T → ℝ) (j : Source N T k) :=
  squeeze (N*2^k) (T*2^k) (2^k) (twisted k B (feed y)) j.1 j.2

def pushL (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) :
    (Target N T → ℝ) →ₗ[ℝ] (Source N T k → ℝ) where
  toFun := push k B
  map_add' x y := by
    have he : feed (x+y) = feed x + feed y := rfl
    funext j
    rw [push,he,(twisted_linear k B).map_add]
    rfl
  map_smul' t x := by
    have he : feed (t • x) = t • feed x := rfl
    funext j
    rw [push,he,(twisted_linear k B).map_smul]
    rfl

def pushMatrix (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) :
    Matrix (Source N T k) (Target N T) ℝ := fun i j => push k B (unit j) i

theorem push_apply (k : ℕ) (B : Links) (y : Target N T → ℝ) :
    pushMatrix N T k B *ᵥ y = push k B y := by
  have he : ∑ i, y i • unit i = y := by
    ext j
    simp [unit,Pi.single_apply]
  have hm := congrArg (pushL N T k B) he
  rw [map_sum] at hm
  change _ = pushL N T k B y
  rw [← hm]
  ext j
  simp only [pushMatrix,Matrix.mulVec,dotProduct,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem feed_bound (y : Target N T → ℝ) : InBox ‖y‖ (feed y) := by
  intro e
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i => norm_le_pi_norm y _

omit [NeZero N] [NeZero T] in
theorem feed_period (y : Target N T → ℝ) {v : Site} (hv : project N T v = 0) :
    moveBy v (feed y) = feed y := by
  funext ⟨x,i⟩ j
  simp only [moveBy,shift_apply,feed,project_add,hv,zero_add]

omit [NeZero N] [NeZero T] in
theorem background_period {B : Links} (hb : Repeats N T B) {v : Site} (hv : project N T v = 0) :
    Binary.translate v B = B := by
  funext ⟨x,i⟩
  exact hb (v+x) x (by rw [project_add,hv,zero_add]) i

omit [NeZero N] [NeZero T] in
theorem twisted_period {B : Links} (hb : Repeats N T B) (k : ℕ) (y : Target N T → ℝ) :
    PeriodicCoords (N*2^k) (T*2^k) (twisted k B (feed y)) := by
  intro x w hw i
  funext j
  have he : Periodic (N*2^k) (T*2^k) (fun e => twisted k B (feed y) e j) := by
    refine of_anchor_move (by positivity) fun v hv => ?_
    have ha := twisted_move k v B (feed y)
    rw [background_period hb hv,feed_period y hv] at ha
    exact funext fun e => congrFun (congrFun ha.symm e) j
  exact he x w hw i

theorem array_push {B : Links} (hb : Repeats N T B) (k : ℕ) (y : Target N T → ℝ) :
    array (push k B y) = twisted k B (feed y) :=
  inflate_squeeze (twisted_period hb k y) (twisted_tree k B (feed y))

end KS.Flat
