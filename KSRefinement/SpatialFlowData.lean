import KSRefinement.HeatComparison
import KSRefinement.HeatMixedControl
import KSRefinement.Flow

/-!
# Heat evolution of physical spatial components

The norm is the maximum over orientations, colors and sites.
The spatial heat semigroup and restriction operate componentwise.
-/
noncomputable section
namespace KS.SpatialFlow
open SpatialHeat
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N M m : ℕ} [NeZero N] [NeZero M] {u v t A B E : ℝ}

abbrev Component := Fin 2 × Fin 3

abbrev Data (N : ℕ) := Component → SpatialHeat.Field N

def each (L : SpatialHeat.Field N →L[ℝ] SpatialHeat.Field M) :
    Data N →L[ℝ] Data M :=
  ContinuousLinearMap.pi fun i => L.comp (ContinuousLinearMap.proj i)

omit [NeZero N] [NeZero M] in
theorem each_apply (L : SpatialHeat.Field N →L[ℝ] SpatialHeat.Field M)
    (f : Data N) (i : Component) : each L f i = L (f i) := rfl

theorem each_norm (L : SpatialHeat.Field N →L[ℝ] SpatialHeat.Field M) : ‖each L‖ ≤ ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm f i) (norm_nonneg _))

def P (N : ℕ) [NeZero N] (t : ℝ) := each (heat N t)

def D (a : Wilson.Vertex N) := each (diff a)

def Δ (N : ℕ) [NeZero N] := each (laplace N)

def sample (M N m : ℕ) [NeZero M] [NeZero N] := each (restrict M N m)

theorem P_apply (f : Data N) (t : ℝ) (i : Component) : P N t f i = heat N t (f i) := rfl

theorem P_zero (f : Data N) : P N 0 f = f := by
  ext i x
  rw [P_apply,heat_zero]
  rfl

theorem P_add (f : Data N) (u v : ℝ) : P N u (P N v f) = P N (u+v) f := by
  ext i x
  rw [P_apply,P_apply,P_apply,heat_add]
  rfl

theorem P_bound (N : ℕ) [NeZero N] (ht : 0 ≤ t) : ‖P N t‖ ≤ 1 :=
  (each_norm _).trans (heat_contract N ht)

theorem P_contract (ht : 0 ≤ t) (f : Data N) : ‖P N t f‖ ≤ ‖f‖ :=
  ((P N t).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (P_bound N ht))

theorem P_deriv (f : Data N) (u : ℝ) :
    HasDerivAt (fun t => P N t f) (Δ N (P N u f)) u :=
  hasDerivAt_pi.mpr fun _ => heat_apply_deriv _ _

theorem P_cont (f : Data N) : Continuous (fun t => P N t f) :=
  continuous_iff_continuousAt.mpr fun _ => (P_deriv f _).continuousAt

theorem gradient_bound {a : Wilson.Vertex N} (ha : step a) (ht : 0 ≤ t) (f : Data N) :
    length N t * ‖D a (P N t f)‖ ≤ 3*‖f‖ := by
  have hp := length_pos N ht
  rw [mul_comm,← le_div_iff₀ hp]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  refine ((diff a * heat N t : Op N).le_opNorm (f i)).trans ?_
  rw [le_div_iff₀ hp,mul_right_comm,mul_comm _ (length N t)]
  exact mul_le_mul (ha.gradient_est ht) (norm_le_pi_norm f i) (norm_nonneg _) (by norm_num)

theorem sample_bound (M m : ℕ) [NeZero M] (f : Data N) : ‖sample M N m f‖ ≤ ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (restrict_le M m (f i)).trans (norm_le_pi_norm f i)

end KS.SpatialFlow
