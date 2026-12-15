import KSRefinement.SpatialProfile
import KSRefinement.RouteFormTail

/-!
# Reading a spatial component of the explicit fields

A readout includes the choice of component and an optional spatial
shift. The bounds hold for any subsequent matrix with the stated
counting-measure heat estimates.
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
open Averaging
variable {X Y : Type} [Fintype X] [Fintype Y] {H G U V : ℝ}

abbrev Plane (R : Route N T n k) (j : ℕ) := Wilson.Vertex (N*2^(R.L j).i)
abbrev Components (R : Route N T n k) (j : ℕ) := Target (N*2^(R.L j).i) (T*2^(R.L j).i)

structure Readout (R : Route N T n k) (j : ℕ) where
  get : R.Plane j → R.Components j
  inj : Function.Injective (fun x => foot (R.fieldPos j (get x)))

def component (R : Route N T n k) (j : ℕ) (i : Fin 2) (d : Fin 3) : R.Readout j :=
  ⟨fun y => (((0,y),i.succ),d),fun _ _ h => h⟩

def Readout.shift (e : R.Readout j) (a : R.Plane j) : R.Readout j :=
  ⟨fun y => e.get (y+a),fun _ _ h => add_right_cancel (e.inj h)⟩

def Readout.eval (e : R.Readout j) (K : X → R.Plane j → ℝ) (x : X) :
    R.Conn j →L[ℝ] ℝ :=
  ∑ y, K x y • ContinuousLinearMap.proj (e.get y)

omit [NeZero T] [Fintype X] in
theorem Readout.eval_apply (e : R.Readout j) (K : X → R.Plane j → ℝ) (x : X) (v : R.Conn j) :
    e.eval K x v = ∑ y, K x y * v (e.get y) := by
  simp only [eval,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]

omit [NeZero T] in
theorem Readout.profile (e : R.Readout j) {F : E → R.Conn j}
    (hf : Spatial.Family (R.fieldPos j) F C (R.area p)) :
    Profile (fun y a => F a (e.get y)) (R.spacing j) (R.spacing p) (((2:ℝ)^k)^2*C) 1 :=
  hf.profile _ e.inj (R.spacing_pos _) (one_le_pow₀ (by norm_num)) (area_le p)

omit [NeZero T] in
theorem Readout.average_profile (e : R.Readout j) {F : E → R.Conn j}
    (hf : Spatial.Family (R.fieldPos j) F C (R.area p))
    {K : X → R.Plane j → ℝ} (hk : Kernel K (R.spacing j) U H) :
    Profile (fun y a => e.eval K y (F a)) (R.spacing j) (max U (R.spacing p))
      (H * (((2:ℝ)^k)^2*C)) (gain (R.spacing p) U) := by
  have hh := (e.profile hf).smooth hk
  rw [one_mul] at hh
  simp only [Readout.eval_apply]
  exact hh

namespace Kernels
variable (h : Kernels hA k ρ)
def linearNorm := ((2:ℝ)^k)^2*h.linear
def pairNorm := ((2:ℝ)^k)^2*h.second

theorem linearNorm_nonneg : 0 ≤ h.linearNorm := mul_nonneg (sq_nonneg _) h.linear_nonneg
theorem pairNorm_nonneg : 0 ≤ h.pairNorm := mul_nonneg (sq_nonneg _) h.second_nonneg
end Kernels

end KS.Tile.Route
