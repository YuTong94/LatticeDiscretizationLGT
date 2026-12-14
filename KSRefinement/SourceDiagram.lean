import KSRefinement.ClusterSlice
import KSRefinement.TreeSeries

/-!
# A calculus for the connected part of the triangular source

Each variable leaf is an actual derivative tensor of the infinite
rooted tree density. Other leaves can use the assigned Gaussian or a
fixed kernel in the chosen weighted space. Finite sums, restrictions
and connected contractions preserve both estimates of the rule.
-/

noncomputable section
namespace KS.Block
open Iteration Rooted Cluster
open Cover (Component Child)

abbrev Vertex (S : Schedule) (I : Type) [Fintype I] :=
  Kernel (blocks S.s) (2*S.μ) I

def Schedule.Large (S : Schedule) := 4 < (S.s:ℝ)

theorem Schedule.twice (S : Schedule) : 0 ≤ 2*S.μ := mul_nonneg zero_le_two S.positive.le

inductive Diagram (S : Schedule) (d : Degree 5) :
    (I : Type) → [Fintype I] → [Nonempty I] → Type 1 where
  | fixed {I} [Fintype I] [Nonempty I] (f : Vertex S I) : Diagram S d I
  | earlier (e : {e : Degree 5 // e.Earlier d}) (j : ℕ) : Diagram S d (Slots j)
  | quadratic (j : ℕ) : Diagram S d (Slots j)
  | plus {I} [Fintype I] [Nonempty I] (f g : Diagram S d I) : Diagram S d I
  | scale {I} [Fintype I] [Nonempty I] (a : ℝ) (f : Diagram S d I) : Diagram S d I
  | attach {I J K} [Fintype I] [Fintype J] [Fintype K] [Nonempty I] [Nonempty J] [Nonempty K]
      {u : I → K} {v : J → K} (h : Overlap u v) (f : Diagram S d I) (g : Diagram S d J) :
      Diagram S d K
  | restrict {I J} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {u : I → J}
      (h : Function.Surjective u) (f : Diagram S d I) : Diagram S d J
  | keep {I J} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
      (u : J → I) (f : Diagram S d I) : Diagram S d J

namespace Diagram
variable {S : Schedule} {d : Degree 5} {I : Type} [Fintype I] [Nonempty I]

def eval (hs : S.Large) (P : Diagram S d I) : Rule d (Vertex S I) := by
  induction P with
  | fixed f => exact fun _ _ => f
  | earlier e j => exact fun _ z => Axial.differentiate S.positive hs e.val.k j 1 (z e)
  | quadratic j => exact fun i _ => Axial.differentiate S.positive hs 2 j 1 (S.quadratic i)
  | plus _ _ p q => exact fun i z => p i z + q i z
  | scale a _ p => exact fun i z => a • p i z
  | attach h _ _ p q => exact fun i z => Kernel.attach _ S.twice h (p i z) (q i z)
  | restrict h _ p => exact fun i z => Kernel.restrict _ S.twice h (p i z)
  | keep u _ p => exact fun i z => Kernel.keep _ S.twice u (p i z)

theorem local_rule (hs : S.Large) (P : Diagram S d I) : Local S (P.eval hs) := by
  induction P with
  | fixed f => exact Local.fixed S d f
  | earlier e j => exact (Local.argument S e).map (Axial.differentiate S.positive hs e.val.k j 1)
  | quadratic j => exact (S.quadratic_rule d).map (Axial.differentiate S.positive hs 2 j 1)
  | plus _ _ p q => exact p.add q
  | scale a _ p => exact p.map (a • ContinuousLinearMap.id ℝ _)
  | attach h _ _ p q => exact p.bilinear q (Kernel.attach _ S.twice h)
  | restrict h _ p => exact p.map (Kernel.restrict _ S.twice h)
  | keep u _ p => exact p.map (Kernel.keep _ S.twice u)

theorem earlier_entry (hs : S.Large) (e : {e : Degree 5 // e.Earlier d}) (j i : ℕ)
    (z : Earlier d) (y : Slots j → Component) :
    ((earlier e j : Diagram S d _).eval hs i z).val y =
    Axial.iter (Axial.orderOf y) (Axial.density S.μ (z e) (Axial.rootOf y)) 1 :=
  Axial.tensor_eq S.positive hs _ _ _

theorem quadratic_entry (hs : S.Large) (j i : ℕ) (z : Earlier d) (y : Slots j → Component) :
    ((quadratic j : Diagram S d _).eval hs i z).val y =
    Axial.iter (Axial.orderOf y) (Axial.density S.μ (S.quadratic i) (Axial.rootOf y)) 1 :=
  Axial.tensor_eq S.positive hs _ _ _

end Diagram
end KS.Block
