import KSRefinement.TripleRows
import KSRefinement.ReconstructionKernel

/-!
# Weighted rows after the nonlinear gauge transformation

The cross term uses the product of the two linear row sums. No
sum over lattice sites is estimated by the volume.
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

def AdjustedRows (a : KernelCost) :=
  ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ e : Output N T k,
    (∑ j, axisWeight a.rate (outPos N T k e.1) j *
      |Q.adjustedFirst N T m (inputUnit j) e|) ≤ a.size ∧
    (∑ j, ∑ l, pairWeight a.rate (outPos N T k e.1) j l *
      |Q.adjustedSecond N T m (inputUnit j) (inputUnit l) e|) ≤ a.size

theorem adjusted_rows (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ a : KernelCost, Q.AdjustedRows a := by
  obtain ⟨a,hw⟩ := Q.weighted_rows hA ha
  let μ := min a.rate (Slab.decayRate S.c/2)
  have hd := Slab.decayRate_pos S.short.1
  have hm : 0 < μ := lt_min a.pos (half_pos hd)
  obtain ⟨G,hg⟩ := gauge_control S.short.1 k hm.le ((min_le_right ..).trans_lt (half_lt_self hd))
  let D := tripleCost μ G a.size
  have hD : 0 ≤ D := by have := hg.nonneg; have := a.nonneg; unfold D tripleCost; positivity
  let L := ‖fderiv ℝ adjust 0‖ * D
  let H := a.size + ‖adjustSecond‖ * D^2
  refine ⟨⟨μ,max L H,hm,(mul_nonneg (norm_nonneg _) hD).trans (le_max_left ..)⟩,?_⟩
  intro N T _ _ m e
  let z := outPos N T k e.1
  let f := fun j => Q.firstTriple N T m e.1 (inputUnit j)
  let w := fun j => axisWeight μ z j * ‖f j‖
  have hw₀ (j) : 0 ≤ w j := mul_nonneg (axisWeight_nonneg ..) (norm_nonneg _)
  have hb : ∑ j, w j ≤ D := hw.triple hg hm.le (min_le_left ..) m e.1
  constructor
  · apply le_trans _ (le_max_left L H)
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (norm_nonneg (fderiv ℝ adjust 0)))
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [Q.adjustedFirst_apply]
    change axisWeight μ z j * |fderiv ℝ adjust 0 (f j) e.2| ≤
      ‖fderiv ℝ adjust 0‖ * (axisWeight μ z j * ‖f j‖)
    rw [mul_left_comm,← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm _ _).trans ((fderiv ℝ adjust 0).le_opNorm _)) (axisWeight_nonneg ..)
  apply le_trans _ (le_max_right L H)
  have hh := (hw.inserted (μ := μ) (min_le_left ..) m e).2
  have hs := pow_le_pow_left₀ (sum_nonneg fun i _ => hw₀ i) hb 2
  apply le_trans _ (add_le_add hh (mul_le_mul_of_nonneg_left hs (norm_nonneg adjustSecond)))
  rw [sq,sum_mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  rw [Q.adjustedSecond_apply]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (exp_pos _).le).trans
  rw [mul_add]
  apply add_le_add le_rfl
  have h₀ : |adjustSecond (f j) (f l) e.2| ≤ ‖adjustSecond‖ * ‖f j‖ * ‖f l‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (adjustSecond.le_opNorm₂ _ _)
  apply (mul_le_mul (pairWeight_le hm.le z j l) h₀ (abs_nonneg _)
    (mul_nonneg (axisWeight_nonneg ..) (axisWeight_nonneg ..))).trans_eq
  unfold w
  ring

theorem AdjustedRows.noise {Q : ShellChart A k} (h : Q.AdjustedRows a)
    (m : ℕ) (e : Output N T k) :
    ∑ j, exp (a.rate * dist (outPos N T k e.1) (finePos N T k j)) *
      |Q.noiseFirst N T m (Flat.unit j) e| ≤ a.size := by
  have he := (h N T m e).1
  rw [Fintype.sum_sum_type] at he
  have hh (j : Source N T k) :
      Q.adjustedFirst N T m (inputUnit (Sum.inr j)) = Q.noiseFirst N T m (Flat.unit j) := by
    let r := inputUnit (Sum.inr j)
    have hz : linearGauge (2^m) k S.c r.1 = 0 := by
      funext x
      have ht := gaugeInput_apply (S := S) m x (0:ChartData N T k)
      rw [map_zero] at ht
      exact ht.symm
    change Q.adjustedFirst N T m r = _
    rw [Q.adjustedFirst_eq,hz]
    have h₀ : angleGradient (N*2^k) (T*2^k) 0 = 0 := by funext e; simp [angleGradient]
    rw [h₀,sub_zero]
    rfl
  simp only [hh] at he
  exact (le_add_of_nonneg_left (sum_nonneg (fun j _ =>
    mul_nonneg (axisWeight_nonneg ..) (abs_nonneg _)))).trans he

theorem adjustedSecond_sum (m : ℕ) (p q : ChartData N T k) (e : Output N T k) :
    Q.adjustedSecond N T m p q e =
      ∑ j, ∑ l, readInput p j * (readInput q l *
        Q.adjustedSecond N T m (inputUnit j) (inputUnit l) e) := by
  conv_lhs => rw [← input_expansion p,← input_expansion q]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => mul_left_comm _ _ _

theorem noiseFirst_sum (m : ℕ) (v : Source N T k → ℝ) (e : Output N T k) :
    Q.noiseFirst N T m v e = ∑ i, v i * Q.noiseFirst N T m (Flat.unit i) e := by
  have h : ∑ i, v i • Flat.unit i = v := by
    funext i
    simp [Flat.unit,Pi.single_apply]
  conv_lhs => rw [← h]
  simp only [map_sum,map_smul,sum_apply,Pi.smul_apply,smul_eq_mul]

end KS.Tile.ShellChart
