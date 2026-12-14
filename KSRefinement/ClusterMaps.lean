import KSRefinement.ClusterSpace

/-!
# Bounded linear and bilinear maps of connected kernels

The constants in attachment and contraction are both one. No change to
the diameter exponent is necessary in composing these maps.
-/

noncomputable section
namespace KS.Cluster.Kernel
open Rooted

variable {X I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {D : Distance X} {μ : ℝ} {u : I → K} {v : J → K}

private def attaching (D : Distance X) (hm : 0 ≤ μ) (h : Overlap u v) :
    Kernel D μ I →ₗ[ℝ] Kernel D μ J →ₗ[ℝ] Kernel D μ K :=
  LinearMap.mk₂ ℝ (fun f g => mk _ (f.bounded.glue g.bounded hm h))
    (fun _ _ _ => ext fun _ => add_mul _ _ _)
    (fun _ _ _ => ext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => ext fun _ => mul_add _ _ _)
    (fun _ _ _ => ext fun _ => mul_left_comm _ _ _)

private def keeping (D : Distance X) (hm : 0 ≤ μ) [Nonempty J] (w : J → I) :
    Kernel D μ I →ₗ[ℝ] Kernel D μ J where
  toFun f := mk _ (f.bounded.contract hm w)
  map_add' f g := ext (congrFun (contract_add f.bounded g.bounded hm w))
  map_smul' r f := ext (congrFun (contract_smul w f.val r))

variable [Nonempty I] [Nonempty J] [Nonempty K]

def attach (D : Distance X) (hm : 0 ≤ μ) (h : Overlap u v) :
    Kernel D μ I →L[ℝ] Kernel D μ J →L[ℝ] Kernel D μ K :=
  (attaching D hm h).mkContinuous₂ 1 fun f g => by
    rw [one_mul]
    exact norm_le (f.bounded.glue g.bounded hm h)

theorem attach_apply (hm : 0 ≤ μ) (h : Overlap u v) (f : Kernel D μ I)
    (g : Kernel D μ J) :
    (attach D hm h f g).val = glue u v f.val g.val := rfl

theorem attach_norm (D : Distance X) (hm : 0 ≤ μ) (h : Overlap u v) :
    ‖attach D hm h‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _

def keep (D : Distance X) (hm : 0 ≤ μ) (w : J → I) :
    Kernel D μ I →L[ℝ] Kernel D μ J :=
  (keeping D hm w).mkContinuous 1 fun f => by
    rw [one_mul]
    exact norm_le (f.bounded.contract hm w)

theorem keep_apply (hm : 0 ≤ μ) (w : J → I) (f : Kernel D μ I) :
    (keep D hm w f).val = contract w f.val := rfl

theorem keep_norm (D : Distance X) (hm : 0 ≤ μ) (w : J → I) : ‖keep D hm w‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

def eval (D : Distance X) (hm : 0 ≤ μ) (x : I → X) : Kernel D μ I →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    (⟨⟨fun f => f.val x,fun _ _ => rfl⟩,fun _ _ => rfl⟩ : Kernel D μ I →ₗ[ℝ] ℝ)
    1 (fun f => by rw [one_mul,Real.norm_eq_abs]; exact eval_le hm f x)

theorem eval_apply (hm : 0 ≤ μ) (x : I → X) (f : Kernel D μ I) :
    eval D hm x f = f.val x := rfl

end KS.Cluster.Kernel
