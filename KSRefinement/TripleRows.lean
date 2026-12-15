import KSRefinement.InsertedRows

/-!
# Weighted linear inputs to the link map

Moving the endpoint from the tail to the head of a single link
increases the distance in the exponent by at most one parent cell.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)

open Smooth Box Real Cover
variable {i : ℕ} {p q : ChartData N T k}
open Torus
variable {a : KernelCost} {s C R G μ : ℝ}
open Finset
variable {b : KernelCost} {z : Center N T}

theorem color_mass {I : Type} [Fintype I] {w : I → ℝ} {f : I → Color}
    (hw : ∀ i, 0 ≤ w i) (h : ∀ d, ∑ i, w i * |f i d| ≤ C) :
    ∑ i, w i * ‖f i‖ ≤ 3*C := by
  calc
    _ ≤ ∑ i, ∑ d, w i * |f i d| := by
      apply sum_le_sum
      intro i _
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun d _ => abs_nonneg _)).mpr fun d => ?_
      rw [Real.norm_eq_abs]
      exact single_le_sum (fun l _ => abs_nonneg (f i l)) (mem_univ d)
    _ ≤ ∑ _ : Fin 3, C := by rw [sum_comm]; exact sum_le_sum fun d _ => h d
    _ = _ := by simp

theorem GaugeControl.endpoint (hg : GaugeControl k S.c μ G) (hμ : 0 ≤ μ)
    (m : ℕ) {x : Site} (hx : dist (anchorPos N T k x) z ≤ 1) :
    ∑ j, axisWeight μ z j * ‖gaugeInput S N T k m x (inputUnit j)‖ ≤
      3 * (exp μ * G) := by
  refine color_mass (axisWeight_nonneg μ z) fun d => ?_
  rw [Fintype.sum_sum_type]
  have hv (l : Source N T k) :
      gaugeInput S N T k m x (inputUnit (Sum.inr l)) = 0 := by
    have he : gaugeInput S N T k m x (inputUnit (Sum.inr l)) = gaugeInput S N T k m x 0 := rfl
    rw [he,map_zero]
  simp only [hv,Pi.zero_apply,abs_zero,mul_zero,sum_const_zero,add_zero]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hg.rows N T (2^m) (by positivity) x d) (exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [gaugeInput_apply,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [← exp_add,axisWeight]
  apply exp_le_exp.mpr
  have hd := (dist_triangle z (anchorPos N T k x) (coarsePos N T i)).trans
    (add_le_add ((dist_comm ..).trans_le hx) le_rfl)
  exact (mul_le_mul_of_nonneg_left hd hμ).trans_eq (by ring)

def tripleCost (μ G C : ℝ) := 3 * (exp μ * G) + (3*C + 3 * (exp μ * G))

theorem WeightedRows.triple {Q : ShellChart A k} (hw : Q.WeightedRows a)
    (hg : GaugeControl k S.c μ G) (hμ : 0 ≤ μ) (hle : μ ≤ a.rate)
    (m : ℕ) (e : OutputBond N T k) :
    ∑ j, axisWeight μ (outPos N T k e) j * ‖Q.firstTriple N T m e (inputUnit j)‖ ≤
      tripleCost μ G a.size := by
  let z := outPos N T k e
  let w := fun j : InputAxis N T k => axisWeight μ z j
  let f := fun j => colorAt e (Q.fullFirst N T m (inputUnit j))
  have hf : ∑ j, w j * ‖f j‖ ≤ 3*a.size :=
    color_mass (axisWeight_nonneg μ z) (fun d => (hw.inserted hle m (e,d)).1)
  have h₁ := hg.endpoint hμ m (z := z) (x := site e.1)
    (by change dist z z ≤ 1; simp)
  have h₂ := hg.endpoint hμ m (z := z) (anchor_step N T k (site e.1) e.2)
  apply le_trans _ (add_le_add h₁ (add_le_add hf h₂))
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  dsimp only [w,f,z]
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (axisWeight_nonneg ..)
  simp only [firstTriple,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (by positivity))
    ((max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans (le_add_of_nonneg_left (norm_nonneg _)))

end KS.Tile.ShellChart
