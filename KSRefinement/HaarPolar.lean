import KSRefinement.HaarLinkChart
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Polar coordinates adapted to the half-angle exponential

Use a radial coordinate and the three generator coordinates. We only
need the Jacobian at radius one and angle zero. The factor one eighth
accounts for all three half angles.
-/
noncomputable section
namespace KS.Cube.Polar
open Wilson Axial Hamiltonian MeasureTheory Set Metric
open scoped Classical ENNReal
set_option synthInstance.maxSize 2048

local instance qMeasurable : MeasurableSpace Q := borel Q
local instance qBorel : BorelSpace Q := ⟨rfl⟩

abbrev Space := ℝ × Color

def coords : Q →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q => (q.re, ![q.imI,q.imJ,q.imK])
    map_add' := by
      intro p q
      apply Prod.ext
      · rfl
      funext i
      fin_cases i <;> rfl
    map_smul' := by
      intro t q
      apply Prod.ext
      · rfl
      funext i
      fin_cases i <;> rfl }

theorem coord_equiv (q : Q) : coords q =
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
      ((WithLp.equiv 2 (Fin 4 → ℝ)) (Quaternion.linearIsometryEquivTuple q)) := by
  apply Prod.ext
  · rfl
  funext i
  fin_cases i <;> rfl

theorem coord_volume : MeasurePreserving coords volume volume := by
  rw [funext coord_equiv]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).comp
    ((PiLp.volume_preserving_ofLp (Fin 4)).comp Quaternion.linearIsometryEquivTuple.measurePreserving)

theorem coord_injective : Function.Injective coords := by
  intro q p h
  rw [coord_equiv,coord_equiv] at h
  exact Quaternion.linearIsometryEquivTuple.injective
    ((WithLp.equiv 2 (Fin 4 → ℝ)).injective
      ((MeasurableEquiv.piFinSuccAbove _ 0).injective h))

theorem coord_one : coords 1 = (1,0) := by
  apply Prod.ext
  · rfl
  funext i
  fin_cases i <;> rfl

theorem coord_embed (x : Color) : coords (embed x) = (0,(1/2:ℝ) • x) := by
  change ((embed x).re,![(embed x).imI,(embed x).imJ,(embed x).imK]) = _
  rw [embed_apply,Fin.sum_univ_three]
  apply Prod.ext
  · simp [gen,axisQ]
  funext i
  fin_cases i <;> simp [gen,axisQ] <;> ring

def point (z : Space) : Q := z.1 • (rotate z.2 : Q)
def chart (z : Space) : Space := coords (point z)
def jac (z : Space) : ℝ := |(fderiv ℝ chart z).det|

theorem smooth : ContDiff ℝ 1 chart := by
  have hr : ContDiff ℝ 1 (fun x => (rotate x : Q)) :=
    contDiff_iff_contDiffAt.mpr (Flat.rotate_smooth 1)
  exact coords.contDiff.comp (contDiff_fst.smul (hr.comp contDiff_snd))

theorem jac_continuous : Continuous jac :=
  (ContinuousLinearMap.continuous_det.comp (smooth.continuous_fderiv (by simp))).abs

theorem rotate_at_zero : HasFDerivAt (fun x => (rotate x : Q)) embed 0 := by
  have he : HasFDerivAt (NormedSpace.exp) (1 : Q →L[ℝ] Q) (embed 0) :=
    by rw [map_zero]; exact hasFDerivAt_exp_zero
  simp_rw [rotate_val]
  exact he.comp 0 embed.hasFDerivAt

def center : Space := (1,0)

theorem chart_linear :
    (fderiv ℝ chart center).toLinearMap =
      (LinearMap.id (R := ℝ) (M := ℝ)).prodMap
        ((1/2:ℝ) • (LinearMap.id (R := ℝ) (M := Color))) := by
  have hf := (ContinuousLinearMap.fst ℝ ℝ Color).hasFDerivAt (x := center)
  have hu := rotate_at_zero.comp center (ContinuousLinearMap.snd ℝ ℝ Color).hasFDerivAt
  have he := coords.hasFDerivAt.comp center (hf.smul hu)
  rw [show fderiv ℝ chart center = _ from he.fderiv]
  apply LinearMap.ext
  intro z
  change coords ((1:ℝ) • embed z.2 + z.1 • (rotate 0 : Q)) = (z.1,(1/2:ℝ) • z.2)
  rw [one_smul,rotate_zero]
  change coords (embed z.2 + z.1 • (1:Q)) = _
  rw [map_add,map_smul,coord_one,coord_embed]
  simp

theorem jac_center : jac center = 1/8 := by
  change |LinearMap.det (fderiv ℝ chart center).toLinearMap| = _
  rw [chart_linear,LinearMap.det_prodMap,LinearMap.det_smul,LinearMap.det_id,LinearMap.det_id]
  norm_num [Color]

end KS.Cube.Polar
