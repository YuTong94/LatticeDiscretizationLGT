import KSRefinement.SpatialInputProfile

/-!
# Exponential columns of the quadratic chart response
-/
noncomputable section
namespace KS.Reconstruction.Spatial
open SpatialHeat Flat KS.Grid Cover Wilson Decay Finset Real Tile Tile.Box Tile.ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T M P s n i j l k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {r p C D : ℝ} {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular}
  {Q : Tile.ShellChart A k} {d : Decay.KernelCost} {v : Target N T → ℝ}


variable {X Y X' Y' : ChartData N T k} {z : Vertex N} {w : Vertex (N*2^k)}

omit [NeZero T] in
theorem weight_pair {w : Vertex (N*2^k)} (hw : parent N (2^k) w = z)
    (hr : 0 < r) (hp : 0 < p) (hd : r * mesh N ≤ d.rate * p)
    (e : Output N T k) (i j : InputAxis N T k) :
    exp (r * separation e.1.1.2 w / p) ≤ min (inputWeight z r p i) (inputWeight z r p j) *
      (exp (2*d.rate) * pairWeight d.rate (outPos N T k e.1) i j) := by
  have hK : 0 ≤ exp (2*d.rate) * pairWeight d.rate (outPos N T k e.1) i j :=
    mul_nonneg (exp_pos _).le (exp_pos _).le
  rw [min_mul_of_nonneg _ _ hK]
  apply le_min
  · refine (weight_prolong hw hr hp hd e i).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) (exp_pos _).le)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left ..) d.pos.le)
  refine (weight_prolong hw hr hp hd e j).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) (exp_pos _).le)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right ..) d.pos.le)

theorem PairProfile.response (h : PairProfile X Y z r p C)
    (hw : parent N (2^k) w = z) (hr : 0 < r) (hp : 0 < p)
    (hd : r * mesh N ≤ d.rate * p) (hC : 0 ≤ C)
    (hQ : Q.AdjustedRows d) (m : ℕ) (e : Output N T k) :
    |Q.adjustedSecond N T m X Y e| * exp (r * separation e.1.1.2 w / p) ≤
      C * exp (2*d.rate) * d.size := by
  rw [Q.adjustedSecond_sum]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (exp_pos _).le).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (hQ N T m e).2 (by positivity))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (exp_pos _).le).trans
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left (weight_pair hw hr hp hd e i j) (by positivity)).trans ?_
  let a := |Q.adjustedSecond N T m (inputUnit i) (inputUnit j) e|
  have ha : 0 ≤ a := abs_nonneg _
  have hb := mul_le_mul_of_nonneg_right (h i j)
    (show 0 ≤ exp (2*d.rate) * pairWeight d.rate (outPos N T k e.1) i j * a from
      mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) ha)
  unfold a at hb
  convert hb using 1 <;> ring

theorem response_both (h : PairProfile X Y z r p C) (h' : PairProfile X' Y' z r p C)
    (hr : 0 < r) (hp : 0 < p) (hd : r * mesh N ≤ d.rate * p) (hC : 0 ≤ C)
    (hQ : Q.AdjustedRows d) (m : ℕ) :
    Localized (Q.adjustedSecond N T m X Y + Q.adjustedSecond N T m X' Y') r p
      (2 * (C * exp (2*d.rate) * d.size)) := by
  obtain ⟨a,ha⟩ := parent_onto (M := N*2^k) rfl (by positivity) z
  refine ⟨a,fun e => ?_⟩
  rw [Pi.add_apply,two_mul (C*_ * _)]
  refine (mul_le_mul_of_nonneg_right (abs_add_le ..) (exp_pos _).le).trans ?_
  rw [add_mul]
  exact add_le_add (h.response ha hr hp hd hC hQ m e) (h'.response ha hr hp hd hC hQ m e)

end KS.Reconstruction.Spatial
