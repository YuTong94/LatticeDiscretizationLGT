import KSRefinement.RouteInputFamily

/-!
# Absolute coefficient bounds for an ordered shell pair

The product has size r / √(pq) after physical rescaling. Its first
input supplies the spatial area. No ordering between p and q is used.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
open Spatial Finset
variable {d : Decay.KernelCost} {p q r : Fin R.J} {C D β : ℝ}
variable {h : Kernels hA k ρ} {E : Type} [Fintype E]

def linearPart (R : Route N T n k) (hA : A.Regular) (ρ : ℝ) (j : ℕ) (p : Fin R.J) :
    R.Inputs →L[ℝ] R.Conn j :=
  (R.gaussianField hA ρ j).comp (R.projectShell p)

def pairPart (R : Route N T n k) (hA : A.Regular) (ρ : ℝ) (j : ℕ) (r p q : Fin R.J) :
    R.Inputs →L[ℝ] R.Inputs →L[ℝ] R.Conn j :=
  (ContinuousLinearMap.compL ℝ _ _ _ (R.propagate S j r)).comp
    ((R.quadraticSource hA ρ r).bilinearComp (R.projectShell p) (R.projectShell q))

theorem linear_part_family (h : Kernels hA k ρ) (j : ℕ) (p : Fin R.J) :
    Spatial.Family (R.fieldPos j) (fun a => R.linearPart hA ρ j p (R.impulse a))
      (h.linear * R.strength p) (R.area p) := gaussian_family h _ _

theorem pair_part_family (h : Kernels hA k ρ) (hj : j ≤ r.val) (p q : Fin R.J) :
    Spatial.Family (R.fieldPos j)
      (fun z : R.Index × R.Index => R.pairPart hA ρ j r p q (R.impulse z.1) (R.impulse z.2))
      (h.second * R.spacing r * R.strength p * R.strength q) (R.area p) := by
  have hz := (joint_family h r p).response (joint_family h r q) (h.step r) (R.microDepth r)
  have ht := (insert_family (p := r) hz).scale (mul_nonneg (R.side_pos r).le
    (inv_nonneg.mpr (show (0:ℝ) ≤ 2 by norm_num)))
  have hf := propagate_family S hj r.isLt.le ht
  apply hf.mono
  have hs := h.second_nonneg
  have hr := (R.spacing_pos r).le
  have hp := (R.strength_pos p).le
  have hq := (R.strength_pos q).le
  let B := h.second * R.spacing r * R.strength p * R.strength q
  have hb : 0 ≤ B := by unfold B; positivity
  apply le_trans _ (show B/2 ≤ B by linarith only [hb])
  apply le_of_eq
  calc
    _ = (R.side r * R.spacing r) * (B/2) := by unfold B Kernels.second; ring
    _ = _ := by rw [side_spacing,one_mul]

theorem linear_part_turn (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (hj : j ≤ R.J) (p : Fin R.J) (d : Fin 3) (x : R.Inputs) :
    R.linearPart hA ρ j p (R.turn d x) = rotate d (R.linearPart hA ρ j p x) := by
  simp only [linearPart,ContinuousLinearMap.comp_apply,projectShell_turn,gaussian_rotate hA hc ρ d hj]

theorem pair_color (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (j : ℕ) (r p q : Fin R.J) :
    R.ColorForm (R.pairPart hA ρ j r p q) := by
  intro d x y
  let B := (R.quadraticSource hA ρ r).bilinearComp (R.projectShell p) (R.projectShell q)
  change R.propagate S j r (B (R.turn d x) (R.turn d y)) = _
  rw [((source_color hA hc ρ r).shells p q) d x y,propagate_rotate]
  rfl

end KS.Tile.Route
