import KSRefinement.LogSensitivity
import KSRefinement.DensityControl

/-!
# Combining the two quantitative bounds for one summand

Use scalar bounds at the evaluation point until the last composition.
This keeps the locality result on the same domain as the inverse map.
-/
noncomputable section
namespace KS.Flat
open Smooth Decay Real
open scoped Matrix

variable {I J Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [PseudoMetricSpace Z] {p : I → Z} {q : J → Z} {z : Z} {a b : KernelCost} {n : ℕ}
  {f g : (I → ℝ) → ℝ} {x : I → ℝ} {C : ℝ}

structure PointControl (n : ℕ) (p : I → Z) (z : Z) (a : KernelCost)
    (f : (I → ℝ) → ℝ) (x : I → ℝ) : Prop where
  bound : AtBound n f x a.size
  first : ∀ i, |Shell.partialD i f x| ≤ a.weight (p i) z

namespace PointControl

theorem add (h : PointControl n p z a f x) (h' : PointControl n p z b g x) (hn : 1 ≤ n) :
    PointControl n p z (a.add b) (fun y => f y + g y) x := by
  refine ⟨h.bound.add h'.bound,fun i => ?_⟩
  rw [Shell.partialD,fderiv_add ((h.bound.lower hn).smooth.differentiableAt (by simp))
    ((h'.bound.lower hn).smooth.differentiableAt (by simp)),ContinuousLinearMap.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add (h.first i) (h'.first i)).trans (a.weight_add b _ _))

theorem half (h : PointControl n p z a f x) (hn : 1 ≤ n) :
    PointControl n p z a (fun y => f y / 2) x := by
  have he : (fun y => f y / 2) = ((1/2 : ℝ) • f) := by
    ext y
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  have hh : |(1/2:ℝ)| ≤ 1 := abs_le.mpr (by norm_num)
  refine ⟨(h.bound.smul _).mono (mul_le_of_le_one_left a.nonneg hh),fun i => ?_⟩
  have hd := ((h.bound.lower hn).smooth.differentiableAt (by simp)).hasFDerivAt.const_smul (1/2 : ℝ)
  change |fderiv ℝ (fun y => (1/2 : ℝ) • f y) x (unit i)| ≤ _
  rw [hd.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (h.first i)

theorem zero : PointControl n p z a (fun _ => 0) x := by
  refine ⟨AtBound.const (by rw [norm_zero]; exact a.nonneg),fun i => ?_⟩
  rw [Shell.partialD,fderiv_const_apply,ContinuousLinearMap.zero_apply,abs_zero]
  exact a.weight_nonneg _ _

def chainCost (a b : KernelCost) (n : ℕ) (C : ℝ) : KernelCost :=
  (a.comp n C).add (a.chain b)

theorem comp {F : (J → ℝ) → ℝ} {G : (I → ℝ) → J → ℝ} (h : PointControl n q z a F (G x))
    (hG : AtBound n G x C) (hJ : ExpRows p q b.rate b.size (jacobian G x)ᵀ) (hn : 1 ≤ n) :
    PointControl n p z (chainCost a b n C) (F ∘ G) x := by
  have h0 := (a.comp n C).nonneg
  refine ⟨(h.bound.comp hG).mono (le_add_of_nonneg_right (a.chain b).nonneg),fun i => ?_⟩
  have hd := first_chain ((h.bound.lower hn).smooth.differentiableAt (by simp))
    ((hG.lower hn).smooth.differentiableAt (by simp)) hJ a.nonneg b.pos.le a.pos.le h.first i
  rw [min_comm] at hd
  exact hd.trans (KernelCost.weight_mono (a := a.chain b) (min_le_right ..)
    (le_add_of_nonneg_left h0) _ _)

theorem global (h : ∀ x, PointControl (n+1) p z a f x) :
    RootControlAt p z a.rate a.size a.size n f :=
  RootControlAt.of_bound (fun x => (h x).bound) (fun i x => (h x).first i)

end PointControl

end KS.Flat

namespace KS.Decay
open Smooth Flat

variable {I : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace I]
  {H : (I → ℝ) → Matrix I I ℝ} {x : I → ℝ}
  {a b c : KernelCost} {V : VolumeProfile} {n : ℕ} {C : ℝ}

def KernelCost.logCost (a b c : KernelCost) (V : VolumeProfile) (n : ℕ) :=
  (a.logarithm b V n).add (c.resolvent b)

theorem MatrixJet.diagonal (h : MatrixJet (n+1) id id a H x)
    (hp : V.Controls (id : I → I)) (hb : LogBounds b.rate C b.size (H x))
    (hr : RowResponse c H x) (i : I) :
    PointControl n id i (a.logCost b c V n) (fun y => matrixLog (H y) i i) x := by
  have hs := hr.log (fun j k => ((h.lower (Nat.succ_le_succ (Nat.zero_le n))) j k).smooth) hb
  refine ⟨((h.log hp hb) i i).mono (((a.logarithm b V n).weight_le _ _).trans
    (le_add_of_nonneg_right (c.resolvent b).nonneg)),fun k => ?_⟩
  have he := hs k i i
  rw [KernelCost.weight,dist_comm] at he
  exact he.trans (KernelCost.weight_mono (a := c.resolvent b) (min_le_right ..)
    (le_add_of_nonneg_left (a.logarithm b V n).nonneg) k i)

end KS.Decay
