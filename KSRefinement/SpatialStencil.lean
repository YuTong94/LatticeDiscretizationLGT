import KSRefinement.SpatialFlowWeights

/-!
# Translation-invariant quadratic stencils on spatial fields

A term has two independently shifted components of distinct
colors. Commutativity of scalar multiplication lets us place
the signed first difference on the second factor.
-/
noncomputable section
namespace KS.SpatialFlow
open SpatialHeat
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N M m : ℕ} [NeZero N] [NeZero M] {u v t A B E : ℝ}
open Finset KS.Maximal
variable {I : Type} [Fintype I] {f : Data N}

structure Term (N : ℕ) where
  left : Component
  right : Component
  separate : left.2 ≠ right.2
  first : Wilson.Vertex N
  last : Wilson.Vertex N
  dir : Wilson.Vertex N
  valid : step dir

def Term.eval (e : Term N) (f : Data N) : SpatialHeat.Field N :=
  move e.first (f e.left) * diff e.dir (move e.last (f e.right))

theorem Term.continuous (e : Term N) : Continuous e.eval :=
  ((move e.first).continuous.comp (continuous_apply e.left)).mul
    ((diff e.dir).continuous.comp ((move e.last).continuous.comp (continuous_apply e.right)))

structure Stencil (N : ℕ) (I : Type) where
  term : I → Term N
  weight : Component → I → ℝ

def Stencil.eval (Q : Stencil N I) (f : Data N) : Data N :=
  fun a => ∑ i, Q.weight a i • (Q.term i).eval f

def Stencil.Bounded (Q : Stencil N I) (B : ℝ) :=
  ∀ a, ∑ i, |Q.weight a i| ≤ B

theorem Stencil.continuous (Q : Stencil N I) : Continuous Q.eval :=
  continuous_pi fun a => continuous_finsetSum _
    (fun i _ => (continuous_const (y := Q.weight a i)).smul (Q.term i).continuous)

theorem Stencil.spatial_bound (Q : Stencil N I) (hQ : Q.Bounded B)
    (he : ∀ i, ‖heat N v ((Q.term i).eval f)‖ ≤ E) (hE : 0 ≤ E) :
    ‖P N v (Q.eval f)‖ ≤ B * E := by
  have hp : 0 ≤ B := le_trans (sum_nonneg fun _ _ => abs_nonneg _) (hQ (0,0))
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hp hE)).mpr
  intro a
  rw [P_apply,Stencil.eval,map_sum]
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hQ a) hE)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)

def weightedGain (N : ℕ) (u v : ℝ) := Flow.gain (length N u ^ 2) (length N v ^ 2)

omit [NeZero N] in
theorem weightedGain_nn (N : ℕ) [NeZero N] (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ weightedGain N u v :=
  gain_nn (pow_pos (length_pos N hu) _) (pow_pos (length_pos N hv) _)

def Term.Bound (e : Term N) (f : Data N) (A : ℝ) :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
    ‖heat N v (e.eval (P N u f))‖ ≤ A^2 * weightedGain N u v

def Stencil.Bound (Q : Stencil N I) (f : Data N) (A : ℝ) :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
    ‖P N v (Q.eval (P N u f))‖ ≤ A^2 * weightedGain N u v

theorem Stencil.collect {Q : Stencil N I} (hQ : Q.Bounded B)
    (he : ∀ i, (Q.term i).Bound f A) (hc : B * A^2 ≤ E^2) : Q.Bound f E := by
  intro u hu v hv
  have hn := weightedGain_nn N hu.1 hv.1
  have hh := Q.spatial_bound hQ (fun i => he i u hu v hv) (mul_nonneg (sq_nonneg _) hn)
  rw [← mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hc hn)

end KS.SpatialFlow
