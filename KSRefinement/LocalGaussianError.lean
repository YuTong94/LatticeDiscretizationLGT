import KSRefinement.AssignedDifference
import KSRefinement.ChartSmoothBox
import KSRefinement.GaussianMatrix

/-!
# Quadratic approximation of all ordered path coordinates at identity

All radii are measured on the infinite cover. Tree coordinates grow
linearly in distance and the approximation error grows quadratically.
-/
noncomputable section
namespace KS.Flat
open Cover Axial
open SlabTime (coordinates)
open scoped Classical

variable {N T k : ℕ} [NeZero N] [NeZero T]

def linearInput (x : Source N T k → ℝ) (i : Fin 3) := extend (channel x i)
def nonlinear (x : Source N T k → ℝ) := background N T k 1 x

theorem linearInput_bound (x : Source N T k → ℝ) (i : Fin 3) (e : Edge) :
    |linearInput x i e| ≤ ‖x‖ := by
  rw [linearInput,← array_eq,← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans (array_bound x e)

theorem linearInput_bounded (x : Source N T k → ℝ) (i : Fin 3) :
    Slab.boundedField (linearInput x i) :=
  ⟨_,norm_nonneg x,linearInput_bound x i⟩

omit [NeZero N] [NeZero T] in
theorem nonlinear_eq (x : Source N T k → ℝ) (e : Edge) :
    nonlinear x e = Cube.rotate (array x e) := by
  rw [nonlinear,background,Cube.realize,reference_one,Pi.one_apply,mul_one]

theorem nonlinear_near (x : Source N T k → ℝ) (z : Site) (r : ℕ) :
    NearLinks (nonlinear x) z r (3*‖x‖) := by
  intro y _ i
  rw [nonlinear_eq]
  exact (Cube.rotate_gap _).trans (mul_le_mul_of_nonneg_left (array_bound _ _) (by norm_num))

theorem nonlinear_regular (x : Source N T k → ℝ) :
    Axial.Regular (12*‖x‖) (nonlinear x) := by
  have h : Axial.Regular 0 (1:Links) := by intro v i j; simp [face]
  simpa only [add_zero] using! background_regular h le_rfl (le_refl ‖x‖)

def logRadius := Cube.angle_rotate.choose
theorem logRadius_pos : 0 < logRadius := Cube.angle_rotate.choose_spec.1

theorem log_input {x : Source N T k → ℝ} (hx : ‖x‖ < logRadius) (i : Fin 3) :
    logs (nonlinear x) i = linearInput x i := by
  funext e
  rw [logs,nonlinear_eq,linearInput,← array_eq]
  exact congrFun (Cube.angle_rotate.choose_spec.2 _ ((array_bound x e).trans_lt hx)) i

theorem linear_tree_bound (x : Source N T k → ℝ) (z : Site) (i : Fin 3) (e : Edge) :
    |tree (move z (linearInput x i)) e| ≤ 8*‖x‖ * (1+(edgeRadius e:ℝ))^1 := by
  refine (tree_curl_bound (by positivity : 0 ≤ 4 * ‖x‖)
    (curl_of_bound (A := move z (linearInput x i)) (fun _ => linearInput_bound _ _ _)) e).trans ?_
  rw [pow_one]
  nlinarith only [norm_nonneg x]

theorem nonlinear_tree_bound (x : Source N T k → ℝ) (z : Site) (i : Fin 3) (e : Edge) :
    |coordinates z (nonlinear x) i e| ≤ 24*coordCost*‖x‖ * (1+(edgeRadius e:ℝ))^1 := by
  refine ((nonlinear_regular x).color_le (by positivity) z (e,i)).trans ?_
  rw [Cover.radius,pow_one]
  nlinarith only [mul_nonneg coordCost_nonneg (norm_nonneg x)]

theorem tree_error {x : Source N T k → ℝ} (hx : ‖x‖ < logRadius)
    (z : Site) (i : Fin 3) (e : Edge) :
    |(coordinates z (nonlinear x) i - tree (move z (linearInput x i))) e| ≤
      1764 * Axial.logCost * ‖x‖^2 * (1+(edgeRadius e:ℝ))^2 := by
  have he := (nonlinear_near x z (edgeRadius e + 1)).error (by positivity) i (e := e) le_rfl
  rw [log_input hx] at he
  rw [Pi.sub_apply,abs_sub_comm]
  refine he.trans ?_
  push_cast
  have h : (6*((edgeRadius e:ℝ)+1)+1)*(3*‖x‖) ≤ 7*(1+(edgeRadius e:ℝ))*(3*‖x‖) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) (edgeRadius e)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (mul_nonneg (by norm_num) logCost_pos.le)).trans_eq (by ring)

end KS.Flat
