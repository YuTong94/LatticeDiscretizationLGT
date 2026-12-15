import KSRefinement.AveragingProfile

/-!
# From normalized spatial area to a counting-measure kernel

The readout can be any choice of one component per spatial site,
with an arbitrary injective change of spatial locations.
-/
noncomputable section
namespace KS.Reconstruction.Spatial
open Flat KS.Grid Cover Wilson Decay Finset Real Tile Tile.Box Tile.ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T M P s n i j l k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {μ r a b C D : ℝ}
variable {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular}
  {Q : Tile.ShellChart A k} {d : Decay.KernelCost} {v : Target N T → ℝ}
variable {X I J : Type} [Fintype I] [Fintype J]
  {p : X → Center N T} {F : I → X → ℝ} {G : J → X → ℝ} {β γ : ℝ}

open Averaging

omit [NeZero T] in
theorem Family.profile {Y : Type} [Fintype Y] (h : Family p F C β) (e : Y → X)
    (hy : Function.Injective (fun x => foot (p (e x))))
    (ha : 0 < a) (hd : 1 ≤ D) (hb : β ≤ (D*a)^2) :
    Profile (fun x i => F i (e x)) (N:ℝ)⁻¹ a (D^2*C) 1 := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hc := h.nonneg
  obtain ⟨hr,he⟩ := h.matrix e hy
  refine profile_of_rows (by positivity) ha (by positivity) ?_ ?_
  · exact fun x => (hr x).trans (le_mul_of_one_le_left hc (one_le_pow₀ hd))
  intro i
  apply (he i).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hc) (sq_nonneg _)).trans_eq
  rw [div_inv_eq_mul]
  ring

end KS.Reconstruction.Spatial
