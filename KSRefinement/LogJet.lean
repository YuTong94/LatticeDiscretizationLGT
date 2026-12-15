import KSRefinement.IntervalJet
import KSRefinement.ImplicitJet
import KSRefinement.LogRows

/-!
# Exponential derivative estimates for the matrix logarithm

Both the positive definite case and the small nonsymmetric case use
the same real integral over the straight pencil from the identity.
-/
noncomputable section
namespace KS.Decay
open Smooth Real Finset Set
open scoped Matrix
variable {I E : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {H : E → Matrix I I ℝ}
  {a b : KernelCost} {V : VolumeProfile} {n : ℕ} {C : ℝ}

def KernelCost.one : KernelCost := ⟨1,1,zero_lt_one,zero_le_one⟩

def KernelCost.pencil (a : KernelCost) := one.add (a.add one)

def KernelCost.logarithm (a b : KernelCost) (V : VolumeProfile) (n : ℕ) :=
  (a.add one).product (a.pencil.inverse b V n) V n

theorem MatrixJet.pencil (h : MatrixJet n id id a H x) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    MatrixJet n id id a.pencil (fun y => unitPencil (H y) t) x := by
  have hi : MatrixJet n id id KernelCost.one (fun _ => (1 : Matrix I I ℝ)) x :=
    MatrixJet.identity _ 1 zero_lt_one
  refine hi.add (((h.sub hi).scale t).mono le_rfl ?_)
  simp only [KernelCost.scale,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (a.add KernelCost.one).nonneg ht.2

theorem MatrixJet.log_kernel (h : MatrixJet n id id a H x) (hp : V.Controls (id : I → I))
    (hb : LogBounds b.rate C b.size (H x)) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    MatrixJet n id id (a.logarithm b V n) (fun y => logKernel (H y) t) x := by
  have hi : MatrixJet n id id KernelCost.one (fun _ => (1 : Matrix I I ℝ)) x :=
    MatrixJet.identity _ 1 zero_lt_one
  exact (h.sub hi).mul ((h.pencil t ht).inverse hp (hb.regular t ht) (b := b)
    (hb.inverse t ht)) hp

omit [PseudoMetricSpace I] in
theorem log_kernel_smooth (hs : ∀ i j, ContDiffAt ℝ n (fun y => H y i j) x)
    (hb : PencilRegular (H x)) (i j : I) :
    OnFiber n (fun z => logKernel (H z.1) z.2 i j) x := by
  intro t ht
  have hd (l m : I) : ContDiffAt ℝ n (fun z : E × ℝ => (H z.1-1) l m) (x,t) :=
    ((hs l m).comp (x,t) contDiffAt_fst).sub contDiffAt_const
  let L (z : E × ℝ) := unitPencil (H z.1) z.2
  have hl (l m : I) : ContDiffAt ℝ n (fun z => L z l m) (x,t) :=
    contDiffAt_const.add (contDiffAt_snd.mul (hd l m))
  simp only [logKernel,Matrix.mul_apply]
  exact ContDiffAt.sum fun l _ => (hd i l).mul (inv_smooth_entry hl (hb t ht) l j)

theorem MatrixJet.log [ProperSpace E] (h : MatrixJet (n+1) id id a H x)
    (hp : V.Controls (id : I → I)) (hb : LogBounds b.rate C b.size (H x)) :
    MatrixJet n id id (a.logarithm b V n) (fun y => matrixLog (H y)) x := by
  intro i j
  have hs := log_kernel_smooth (fun k l => (h k l).smooth) hb.regular i j
  exact hs.mean_bound fun t ht => (h.lower (Nat.le_succ n)).log_kernel hp hb t ht i j

end KS.Decay
