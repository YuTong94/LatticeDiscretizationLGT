import KSRefinement.RouteRotation
import KSRefinement.NormalBilinear

/-!
# A single product of independent real coordinates

The axis set depends on the step, including its actual stride.
Flattening the history uses a dependent sum of finite sets and
preserves the joint law exactly.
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

open ProbabilityTheory

abbrev Index (R : Route N T n k) := Σ i : Fin R.J, R.Axes i

def flatten (R : Route N T n k) : R.Inputs →L[ℝ] (R.Index → ℝ) :=
  ContinuousLinearMap.pi fun e => (ContinuousLinearMap.proj e.2 : (R.Axes e.1 → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj e.1 : R.Inputs →L[ℝ] (R.Axes e.1 → ℝ))

def assemble (R : Route N T n k) : (R.Index → ℝ) →L[ℝ] R.Inputs :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (⟨i,a⟩ : R.Index)

omit [NeZero N] [NeZero T] in
theorem assemble_flatten (x : R.Inputs) : R.assemble (R.flatten x) = x := rfl

omit [NeZero N] [NeZero T] in
theorem flatten_assemble (z : R.Index → ℝ) : R.flatten (R.assemble z) = z := rfl

theorem flatten_preserves (R : Route N T n k) :
    MeasurePreserving R.flatten R.joint (normals R.Index) := by
  have hm := R.flatten.continuous.measurable
  refine ⟨hm,Eq.symm ?_⟩
  unfold normals
  apply Measure.pi_eq
  intro s hs
  let t := fun i : Fin R.J => Set.pi Set.univ (fun a : R.Axes i => s ⟨i,a⟩)
  have he : R.flatten ⁻¹' Set.pi Set.univ s = Set.pi Set.univ t := by
    ext x
    rw [Set.mem_preimage,Set.mem_univ_pi,Set.mem_univ_pi]
    exact ⟨fun h i => Set.mem_univ_pi.mpr fun a => h ⟨i,a⟩,
      fun h ⟨i,a⟩ => Set.mem_univ_pi.mp (h i) a⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),he,joint,Measure.pi_pi,Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

theorem assemble_preserves (R : Route N T n k) :
    MeasurePreserving R.assemble (normals R.Index) R.joint := by
  have hm := R.assemble.continuous.measurable
  refine ⟨hm,?_⟩
  rw [← R.flatten_preserves.map_eq,Measure.map_map hm R.flatten_preserves.measurable]
  exact Measure.map_id

theorem joint_bilinear_integrable {J : Type} [Fintype J]
    (B : R.Inputs →L[ℝ] R.Inputs →L[ℝ] (J → ℝ)) (e : J) :
    Integrable (fun x => B x x e) R.joint := by
  have h := bilinear_integrable B R.assemble R.assemble e
  rw [← R.flatten_preserves.map_eq] at h
  exact h.comp_measurable R.flatten_preserves.measurable

end KS.Tile.Route
