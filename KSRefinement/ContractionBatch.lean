import KSRefinement.RotatedContraction

/-!
# Summing contractions with a fixed weight on the first pair

The two integers in the weight are the degree and number of attachments.
The recursion peels off the last pair. Only the initial contraction
carries a spatial weight.
-/
noncomputable section
namespace KS.Shell
open Decay Finset Filter Topology
open scoped Classical Matrix
variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I]
  {L n k : ℕ} {C D : ℝ} {v v' : ℕ → Row J → ℝ} {F G : Row J → ℝ}

namespace PairWord
open RegularTest

def batch (v : ℕ → Row J → ℝ) (F : Row J → ℝ) (L n : ℕ) (p : J → ℝ)
    (W : ℕ → ℕ → ℝ) :=
  mix (fun w : PairWord J L (n+1) => p (w 0).1 * W (degree w) (attachments w))
    (fun w => act v F w)

def bump (W : ℕ → ℕ → ℝ) (o : Option (Fin L)) (d q : ℕ) :=
  W (d + (1 + o.elim 0 Fin.val)) (q + o.elim 0 (fun _ => 1))

theorem batch_first (v : ℕ → Row J → ℝ) (F : Row J → ℝ) (L : ℕ)
    (p : J → ℝ) (W : ℕ → ℕ → ℝ) (x : Row J) :
    batch v F L 0 p W x = ∑ o : Option (Fin L),
      bump W o 0 0 * mix p (fun i => Contraction.act v (i,o) F) x := by
  unfold batch mix
  rw [sum_words,Fintype.sum_unique,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [act_snoc,degree_snoc,attachments_snoc,show (0:Fin (0+1)) = Fin.last 0 from rfl,
    Fin.snoc_last]
  simp only [bump,degree,attachments,Contraction.degree,Contraction.attached,
    Fintype.sum_empty,act]
  ring

theorem batch_succ (hv : Perturbation v L k C D)
    (hf : RegularTest (2*(n+1)+2) F) (hr : 2*(n+1)+2 ≤ k+1)
    (p : J → ℝ) (W : ℕ → ℕ → ℝ) (x : Row J) :
    batch v F L (n+1) p W x = ∑ o : Option (Fin L),
      mix (fun _ => 1) (fun i => Contraction.act v (i,o) (batch v F L n p (bump W o))) x := by
  have ht (w : PairWord J L (n+1)) := regular hv hf hr w
  unfold batch
  simp_rw [act_mix _ ht]
  simp only [mix,one_mul]
  rw [sum_words]
  simp_rw [Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun o _ => sum_congr rfl fun w _ => ?_
  dsimp only
  rw [act_snoc,degree_snoc,attachments_snoc,
    show (0:Fin (n+1+1)) = (0:Fin (n+1)).castSucc from rfl,Fin.snoc_castSucc]
  rfl

theorem batch_regular (hv : Perturbation v L k C D)
    (hf : RegularTest (2*(n+1)+2) F) (hr : 2*(n+1)+2 ≤ k+1)
    (p : J → ℝ) (W : ℕ → ℕ → ℝ) : RegularTest 2 (batch v F L n p W) :=
  mix_test _ fun w => regular hv hf hr w

end PairWord
end KS.Shell
