import KSRefinement.ClusterMaps

/-!
# Relabeling and diagonal restrictions

A surjective map of slots can repeat labels. Repeated labels impose
equalities in the sum and hence have operator norm at most one.
-/

noncomputable section
namespace KS.Cluster
open Rooted

variable {X I J : Type} [Fintype I] [Fintype J] {D : Distance X} {μ A : ℝ}
  {f : Array X I} {u : I → J}

def rename (u : I → J) (f : Array X I) : Array X J := fun x => f (x ∘ u)

theorem Bound.rename (hf : Bound D μ f A) (hm : 0 ≤ μ) (hu : Function.Surjective u) :
    Bound D μ (rename u f) A := by
  refine ⟨hf.nonneg,fun j a => ?_⟩
  obtain ⟨i,rfl⟩ := hu j
  have hinj : Function.Injective (fun x : J → X => x ∘ u) := by
    intro x y h
    funext k
    obtain ⟨l,rfl⟩ := hu k
    exact congrFun h l
  apply (hf.mass i a).inject _ hinj (D.pin_nonneg _ _ _ _)
  intro x
  have hdiam : D.diam x ≤ D.diam (x ∘ u) := by
    apply D.diam_le
    intro k l
    obtain ⟨p,rfl⟩ := hu k
    obtain ⟨q,rfl⟩ := hu l
    exact D.le_diam (x ∘ u) p q
  simp only [Distance.pin,Function.comp_apply,Cluster.rename]
  split
  · exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdiam) hm))
      (abs_nonneg _)
  exact le_rfl

namespace Kernel
variable [Nonempty I] [Nonempty J]

private def restriction (D : Distance X) (hm : 0 ≤ μ) (h : Function.Surjective u) :
    Kernel D μ I →ₗ[ℝ] Kernel D μ J where
  toFun f := mk _ (f.bounded.rename hm h)
  map_add' _ _ := ext (fun _ => rfl)
  map_smul' _ _ := ext (fun _ => rfl)

def restrict (D : Distance X) (hm : 0 ≤ μ) (h : Function.Surjective u) :
    Kernel D μ I →L[ℝ] Kernel D μ J :=
  (restriction D hm h).mkContinuous 1 fun f => by
    rw [one_mul]
    exact norm_le (f.bounded.rename hm h)

theorem restrict_apply (hm : 0 ≤ μ) (h : Function.Surjective u) (f : Kernel D μ I) :
    (restrict D hm h f).val = rename u f.val := rfl

theorem restrict_norm (D : Distance X) (hm : 0 ≤ μ) (h : Function.Surjective u) :
    ‖restrict D hm h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Kernel
end KS.Cluster
