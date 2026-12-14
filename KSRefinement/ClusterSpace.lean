import KSRefinement.ClusterContract
import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear

/-!
# Normed space of exponentially summable kernels

The slots form a finite nonempty type. Locations need not be finite.
For a fixed kernel the norm is the least bound valid for all pins.
-/

noncomputable section
namespace KS.Cluster
open Rooted Real
open scoped Classical

variable {X : Type}

def space (D : Distance X) (μ : ℝ) (I : Type) [Fintype I] :
    Submodule ℝ (Array X I) where
  carrier := {f | ∃ A, Bound D μ f A}
  add_mem' := by
    rintro f g ⟨a,h⟩ ⟨b,k⟩
    exact ⟨_,h.add k⟩
  zero_mem' := ⟨_,Bound.zero D μ I⟩
  smul_mem' := by
    rintro r f ⟨a,h⟩
    exact ⟨_,h.scale r⟩

def Kernel (D : Distance X) (μ : ℝ) (I : Type) [Fintype I] := ↥(space D μ I)

namespace Kernel
variable {D : Distance X} {μ A : ℝ} {I : Type} [Fintype I]

instance : AddCommGroup (Kernel D μ I) := inferInstanceAs (AddCommGroup ↥(space D μ I))
instance : Module ℝ (Kernel D μ I) := inferInstanceAs (Module ℝ ↥(space D μ I))

def val (f : Kernel D μ I) : Array X I := (show ↥(space D μ I) from f).val
def mk (f : Array X I) (h : Bound D μ f A) : Kernel D μ I :=
  (⟨f,⟨A,h⟩⟩ : ↥(space D μ I))

@[simp] theorem val_mk (f : Array X I) (h : Bound D μ f A) : (mk f h).val = f := rfl
@[simp] theorem val_add (f g : Kernel D μ I) : (f + g).val = f.val + g.val := rfl
@[simp] theorem val_sub (f g : Kernel D μ I) : (f - g).val = f.val - g.val := rfl
@[simp] theorem val_smul (r : ℝ) (f : Kernel D μ I) : (r • f).val = r • f.val := rfl
@[simp] theorem val_zero : (0 : Kernel D μ I).val = 0 := rfl

@[ext] theorem ext {f g : Kernel D μ I} (h : ∀ x, f.val x = g.val x) : f = g :=
  Subtype.ext (funext h)

def bounds (f : Kernel D μ I) : Set ℝ := {a | Bound D μ f.val a}
theorem exists_bound (f : Kernel D μ I) : f.bounds.Nonempty :=
  (show ↥(space D μ I) from f).property

instance : Norm (Kernel D μ I) where norm f := sInf f.bounds

theorem norm_le {f : Kernel D μ I} (h : Bound D μ f.val A) : ‖f‖ ≤ A :=
  csInf_le (s := f.bounds) ⟨0,fun _ hb => Bound.nonneg hb⟩ h

theorem bounded (f : Kernel D μ I) : Bound D μ f.val ‖f‖ := by
  refine ⟨le_csInf f.exists_bound (fun _ hb => Bound.nonneg hb),fun i a => ?_⟩
  exact Mass.of_sums (D.pin_nonneg _ _ _ _) fun s =>
    le_csInf f.exists_bound (fun _ h => ((Bound.mass h) i a).finset s)

theorem norm_le_iff (f : Kernel D μ I) : ‖f‖ ≤ A ↔ Bound D μ f.val A :=
  ⟨f.bounded.mono,fun h => norm_le h⟩

private theorem zero_norm : ‖(0 : Kernel D μ I)‖ = 0 :=
  le_antisymm (norm_le (Bound.zero _ _ _)) (bounded _).nonneg

private theorem scale_norm (c : ℝ) (f : Kernel D μ I) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  rw [Real.norm_eq_abs]
  refine le_antisymm (norm_le (f.bounded.scale c)) ?_
  by_cases hc : c = 0
  · rw [hc,zero_smul,zero_norm,abs_zero,zero_mul]
  have h := norm_le (f := c⁻¹ • c • f) ((bounded (c • f)).scale c⁻¹)
  rw [inv_smul_smul₀ hc,abs_inv] at h
  simpa only [← mul_assoc,mul_inv_cancel₀ (abs_pos.mpr hc).ne',one_mul] using
    (mul_le_mul_of_nonneg_left h (abs_nonneg c))

variable [Nonempty I]

def core : NormedSpace.Core ℝ (Kernel D μ I) where
  norm_nonneg f := f.bounded.nonneg
  norm_smul := scale_norm
  norm_triangle f g := norm_le (f.bounded.add g.bounded)
  norm_eq_zero_iff f := by
    refine ⟨fun h => ?_,fun h => h.symm ▸ zero_norm⟩
    apply ext
    intro x
    have he := f.bounded.entry (Classical.choice ‹Nonempty I›) x
    rw [h] at he
    exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right he (D.positive _ _))

instance : NormedAddCommGroup (Kernel D μ I) := NormedAddCommGroup.ofCore core
instance : NormedSpace ℝ (Kernel D μ I) := NormedSpace.ofCore core

theorem eval_le (hm : 0 ≤ μ) (f : Kernel D μ I) (x : I → X) : |f.val x| ≤ ‖f‖ :=
  (le_mul_of_one_le_left (abs_nonneg _) (D.one_le hm x)).trans
    (f.bounded.entry (Classical.choice ‹Nonempty I›) x)

end Kernel
end KS.Cluster
