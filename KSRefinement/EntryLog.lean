import KSRefinement.EntryInverse
import KSRefinement.LogJet

/-!
# Entrywise jets for the integral matrix logarithm

The background can range in an infinite-dimensional normed space.
Pencil invertibility and row bounds are needed only at the evaluation
point. They include both the Gram case and the nonsymmetric correction.
-/
noncomputable section
namespace KS.Smooth
open Decay Set
open scoped Matrix
variable {I E : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → Matrix I I ℝ}
  {n : ℕ} {x : E} {d B C D η : ℝ}

def logCost (n : ℕ) (d B D : ℝ) :=
  productCost n d (B+1) (inverseCost d (1+(B+1)) D n)

theorem Subexponential.logCost {u v w : ℕ → ℝ}
    (hu : Subexponential u) (hv : Subexponential v) (hw : Subexponential w) (n : ℕ) :
    Subexponential (fun i => Smooth.logCost n (u i) (v i) (w i)) := by
  have h₁ := Subexponential.const zero_le_one
  exact hu.productCost (hv.add h₁) (hu.inverseCost (h₁.add (hv.add h₁)) hw n) n

namespace EntryBound

omit [PseudoMetricSpace I] [Fintype I] in
theorem pencil (h : EntryBound n H x B) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    EntryBound n (fun y => unitPencil (H y) t) x (1+(B+1)) := by
  have hs := h.sub unit
  refine unit.add ((hs.smul t).mono ?_)
  rw [abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left hs.nonneg ht.2

theorem kernel (h : EntryBound n H x B) (he : 0 ≤ η) (hd : 0 ≤ D)
    (hb : LogBounds η C D (H x)) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    EntryBound n (fun y => logKernel (H y) t) x (logCost n (Fintype.card I) B D) := by
  have hi := (h.pencil t ht).inverse_rows (p := id) (hb.regular t ht) he hd (hb.inverse t ht)
  exact (h.sub unit).mul hi

theorem logarithm (h : EntryBound (n+1) H x B) (he : 0 ≤ η) (hd : 0 ≤ D)
    (hb : LogBounds η C D (H x)) :
    EntryBound n (fun y => matrixLog (H y)) x (logCost n (Fintype.card I) B D) := by
  have hg := (h.lower (Nat.le_succ n)).kernel he hd hb
  refine ⟨(hg 0 ⟨le_rfl,zero_le_one⟩).nonneg,fun i j => ?_⟩
  have hs := log_kernel_smooth (fun a b => (h.entry a b).smooth) hb.regular i j
  exact hs.mean_bound fun t ht => (hg t ht).entry i j

end EntryBound
end KS.Smooth
