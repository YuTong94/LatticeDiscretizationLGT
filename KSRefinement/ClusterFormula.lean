import KSRefinement.ClusterRename
import KSRefinement.LocalGaussian

/-!
# Finite formulas built from connected kernels

The same computation gives a pointwise absolute bound and, for every
family of local input rules, the two-cutoff comparison estimate. This
keeps track of dependence on the earlier coefficient arrays.
-/

noncomputable section
namespace KS.Cluster
open Block Iteration

variable {X V : Type} (D : Distance X) (μ : ℝ)
  (I : V → Type) [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)]

abbrev Factors := ∀ v, Kernel D μ (I v)

structure Formula (L : Type) [Fintype L] [Nonempty L] where
  run : Factors D μ I → Kernel D μ L
  controlled : ∀ {S : Schedule} {d : Degree 5} (f : Rule d (Factors D μ I)),
    (∀ v, Local S (d := d) (fun i z => f i z v)) →
    Local S (d := d) (fun i z => run (f i z))

namespace Formula
variable {D μ I} {J K L : Type} [Fintype J] [Fintype K] [Fintype L]
  [Nonempty J] [Nonempty K] [Nonempty L]

def atom (D : Distance X) (μ : ℝ) (I : V → Type) [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)]
    (v : V) : Formula D μ I (I v) where
  run f := f v
  controlled _ h := h v

def restrict (P : Formula D μ I K) (hm : 0 ≤ μ) {u : K → L} (h : Function.Surjective u) :
    Formula D μ I L where
  run f := Kernel.restrict D hm h (P.run f)
  controlled f hf := (P.controlled f hf).map (Kernel.restrict D hm h)

def join (P : Formula D μ I J) (Q : Formula D μ I K) (hm : 0 ≤ μ)
    {u : J → L} {v : K → L} (h : Overlap u v) : Formula D μ I L where
  run f := Kernel.attach D hm h (P.run f) (Q.run f)
  controlled f hf := (P.controlled f hf).bilinear (Q.controlled f hf) (Kernel.attach D hm h)

def keep (P : Formula D μ I K) (hm : 0 ≤ μ) (u : L → K) : Formula D μ I L where
  run f := Kernel.keep D hm u (P.run f)
  controlled f hf := (P.controlled f hf).map (Kernel.keep D hm u)

theorem restrict_bound (P : Formula D μ I K) (hm : 0 ≤ μ)
    {u : K → L} (h : Function.Surjective u) (f : Factors D μ I) :
    ‖(P.restrict hm h).run f‖ ≤ ‖P.run f‖ :=
  Kernel.norm_le ((P.run f).bounded.rename hm h)

theorem join_bound (P : Formula D μ I J) (Q : Formula D μ I K) (hm : 0 ≤ μ)
    {u : J → L} {v : K → L} (h : Overlap u v) (f : Factors D μ I) :
    ‖(P.join Q hm h).run f‖ ≤ ‖P.run f‖ * ‖Q.run f‖ :=
  Kernel.norm_le ((P.run f).bounded.glue (Q.run f).bounded hm h)

theorem keep_bound (P : Formula D μ I K) (hm : 0 ≤ μ) (u : L → K) (f : Factors D μ I) :
    ‖(P.keep hm u).run f‖ ≤ ‖P.run f‖ :=
  Kernel.norm_le ((P.run f).bounded.contract hm u)

end Formula
end KS.Cluster
