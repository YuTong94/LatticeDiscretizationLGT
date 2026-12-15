import KSRefinement.TiltRotation

/-!
# Gauge invariance of partial traces at the minimum

The proof assigns each logarithm to its diagonal site block. It
keeps the Gram contribution, both Morse factors, the constraint
correction and the link density separate.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Grid Decay Filter Topology Trial Block Cube
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} {Q : ShellChart A k}

theorem gram_regular (hu : Q.near U) : PencilRegular (gramMatrix k U) := by
  have hh := Q.R.valid.chart N T _ (Q.field_regular hu)
  have ha : Gap Q.R.g (gramMatrix k U) := hh.bound.gap
  intro t ht
  have hp : 0 < (1-t)+t*Q.R.g := by
    rcases ht.1.eq_or_lt with h|h
    · rw [← h]; norm_num
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hh.gap)
  apply IsUnit.ne_zero
  refine Gap.det_unit ?_ hp
  intro v
  rw [unitPencil_eq,quad_as_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,
    Matrix.smul_mulVec_assoc]
  change _ ≤ v ⬝ᵥ ((1-t) • v + t • (gramMatrix k U *ᵥ v))
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,mass_dot,
    smul_eq_mul,smul_eq_mul,add_mul,mul_assoc t]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((ha v).trans_eq (quad_as_mulVec _ _)) ht.1)

theorem collect_add {I X : Type} [Fintype I] [DecidableEq X] (a : I → X) (f g : I → ℝ)
    (z : X) : collectAt a (fun i => f i + g i) z = collectAt a f z + collectAt a g z := by
  simp only [collectAt,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

theorem collect_div {I X : Type} [Fintype I] [DecidableEq X] (a : I → X) (f : I → ℝ)
    (b : ℝ) (z : X) : collectAt a (fun i => f i / b) z = collectAt a f z / b := by
  simp only [collectAt,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

theorem collect_trace {I X : Type} [Fintype I] [DecidableEq I] [DecidableEq X]
    {a : Colored I → X} {g : I → Wilson.SU2} {M L : Matrix (Colored I) (Colored I) ℝ}
    (ha : ∀ i, a i = a (i.1,0)) (z : X)
    (h : (Rotation.color g).Carries (Rotation.color g) M L) :
    collectAt a (fun i => M i i) z = collectAt a (fun i => L i i) z := by
  have hp : (Rotation.color g).Preserves (fun i => if a i = z then 1 else 0) := by
    have he : (fun i => if a i = z then (1:ℝ) else 0) =
        fun i => if a (i.1,0) = z then 1 else 0 := by
      funext i
      rw [ha i]
    rw [he]
    exact Rotation.color_preserves g (fun j => if a (j,0) = z then 1 else 0)
  simpa only [collectAt,ite_mul,one_mul,zero_mul] using
    (Rotation.color g).partial_trace hp (M := M) (N := L) h

namespace FrameComparison
variable (h : Q.FrameComparison m U W g)
include h
local notation "Φ" => sourceSpin N T k g

theorem gram (z : Point N T) : gramRoot k U z = gramRoot k W z := by
  have he : (targetSpin N T g).Carries (targetSpin N T g) (gramMatrix k U) (gramMatrix k W) :=
    h.base.mul h.base.transpose
  rw [gramRoot,gramRoot,collect_div,collect_div]
  exact congrArg (· / 2) (collect_trace (fun _ => rfl) z (he.log (gram_regular h.left)))

set_option maxHeartbeats 650000 in
theorem correction (z : Point N T) :
    collectAt (pairRoot N T k) (correctionEntry k (readB U) (Q.solution U (Q.center m U))) z =
    collectAt (pairRoot N T k) (correctionEntry k (readB W) (Q.solution W (Q.center m W))) z := by
  letI := fineMetric N T k
  have hu := Q.solution_small h.left (Q.center_inside m U)
  have hw := Q.solution_small h.right (Q.center_inside m W)
  rw [h.free_eq] at hw ⊢
  have hh := Q.R.valid.chart N T _ (Q.field_regular h.left)
  have hh' := (hh.rect_log (hu.trans Q.R.valid.size.outer)).regular
  have he := (h.normal hu hw).log hh'
  have hg := collect_trace (a := pairRoot N T k) (fun _ => rfl) z he
  exact hg

theorem morse (z : Point N T) :
    collectAt (pairRoot N T k) (morseLogEntry (Q.energy m U) (Q.center m U) 0) z =
    collectAt (pairRoot N T k) (morseLogEntry (Q.energy m W) (Q.center m W) 0) z := by
  letI := fineMetric N T k
  have h₁ := h.average.self_of_nhds
  have h₂ := h.remainder.self_of_nhds
  rw [map_zero] at h₁ h₂
  have hh := (Q.center_control h.left m).logarithms
    (v := 0) (by simpa using Q.d.domain_pos.le)
  unfold morseLogEntry
  rw [collect_add,collect_add,collect_div,collect_div]
  exact congrArg₂ (· + ·) (congrArg (· / 2)
    (collect_trace (a := pairRoot N T k) (fun _ => rfl) z (h₁.log hh.1.regular)))
    (collect_trace (a := pairRoot N T k) (fun _ => rfl) z (h₂.log hh.2.regular))

theorem site_jacobian (z : Point N T) : Q.jacobianRoot m U z = Q.jacobianRoot m W z := by
  rw [jacobianRoot,jacobianRoot,collect_add,collect_add,h.gram z,h.morse z,h.correction z,h.free_eq]
  simp only [sourceSpin,Rotation.color,haar_spin]

end FrameComparison
end KS.Tile.ShellChart
