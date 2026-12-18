import KSRefinement.BinaryAverage
import KSRefinement.BlockGauge

/-!
# The infinitesimal gauge transformation of the centered block

The field-dependent frame contributes the tent average of the
vertex gauge, independently of the variation of the input links.
The derivative satisfies the commuting identity with differences.
-/
noncomputable section
namespace KS.Binary
open Cover Finset Fiber Axial
open Block (Offset weight average Tangent raw_tangent)

def vertexMean (θ : Site → Q) (z : Site) : Q := average fun b => θ (base z b)

def edgeDiff (θ : Site → Q) : Variation := fun e => θ (step e.1 e.2) - θ e.1

theorem linear_diff (θ : Site → Q) :
    linear (edgeDiff θ) = edgeDiff (vertexMean θ) := by
  funext e
  unfold linear edgeDiff vertexMean
  simp only [base_step,sub_eq_add_neg]
  rw [average_add,average_add,average_add,average_neg,average_neg]
  abel

theorem vertex_coord (p : Q →ₗ[ℝ] ℝ) (θ : Site → Q) (z : Site) :
    p (vertexMean θ z) = 2 * Block.averaged 2 (fun x => p (θ x)) z := by
  have hh := tent_weights (fun x => p (θ (2 • z + x)))
  simp only [vertexMean,average,map_sum,map_smul,smul_eq_mul,base,Block.averaged,hh]
  push_cast
  ring

variable {U : ℝ → Links} {A : Variation} {g : ℝ → Frame} {θ : Site → Q}

theorem Varies.child (h : Varies U A)
    (hg : ∀ z, Tangent (fun t => g t z) (θ z)) (z : Site) :
    Tangent (fun t => Binary.child (g t) (U t) z) (vertexMean θ z) := by
  obtain ⟨C,hC⟩ := h.connectors
  have hc : ∀ b, Tangent (fun t => connector (Axial.gauge (g t) (U t)) z b)
      (θ (2 • z) + C z b + -θ (base z b)) := by
    intro b
    simp only [connector,path_gauge]
    exact ((hg _).mul (hC z b)).mul (hg _).inv
  have hw := raw_tangent (v := fun t => connector (Axial.gauge (g t) (U t)) z) hc
  have hv := raw_tangent (v := fun t => connector (U t) z) (hC z)
  have ht := (hw.inv.mul (hg (2 • z))).mul hv
  rw [average_add,average_add,Block.average_constant,average_neg] at ht
  rw [show -(θ (2 • z) + average (C z) + -average (fun b => θ (base z b))) + θ (2 • z) +
    average (C z) = vertexMean θ z by unfold vertexMean; abel] at ht
  exact ht

theorem linear_iterate_diff (θ : Site → Q) (k : ℕ) :
    linear^[k] (edgeDiff θ) = edgeDiff (vertexMean^[k] θ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,linear_diff,Function.iterate_succ_apply']

theorem commute (θ : Site → Q) (p : Q →ₗ[ℝ] ℝ) (k : ℕ) (e : Edge) :
    (2:ℝ)^k * Block.block (2^k) (Cover.grad (fun z => p (θ z))) e =
      Cover.grad (fun z => p (vertexMean^[k] θ z)) e := by
  have he := linear_group p (edgeDiff θ) k e
  rw [linear_iterate_diff] at he
  simpa only [edgeDiff,Cover.grad,map_sub] using! he.symm

end KS.Binary
