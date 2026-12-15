import KSRefinement.PeriodicCenter
import KSRefinement.AbsoluteField
import KSRefinement.DensityJet

/-!
# Joint bounds for varying the coarse links and the free field

All projections from the bounded logarithm field and from the finite
slice are contractions. Thus recentering in the absolute logarithm
chart costs only derivatives of one fixed two-link function.
-/
noncomputable section
namespace KS
open Smooth Filter Topology Metric
open scoped Classical

namespace Smooth.AtBound
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {x : E} {f : E → F} {C : ℝ}

theorem contraction (hf : AtBound n f x C) (L : F →L[ℝ] G)
    (h : ∀ v, ‖L v‖ ≤ ‖v‖) : AtBound n (fun y => L (f y)) x C := by
  have hl : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v => by simpa using h v
  simpa only [one_mul] using hf.linear L hl

theorem fst {u : E → F × G} (h : AtBound n u x C) :
    AtBound n (fun y => (u y).1) x C :=
  h.contraction (ContinuousLinearMap.fst ℝ F G) (fun v => norm_fst_le v)

theorem snd {u : E → F × G} (h : AtBound n u x C) :
    AtBound n (fun y => (u y).2) x C :=
  h.contraction (ContinuousLinearMap.snd ℝ F G) (fun v => norm_snd_le v)

theorem unitBall (h : ‖x‖ ≤ 1) (n : ℕ) : AtBound n id x 1 := by
  simpa using identity h n

end Smooth.AtBound

namespace Axial
open Cover Cube

def edgeL (e : Edge) : LogField →L[ℝ] Color :=
  LinearMap.mkContinuous
    { toFun := fun x => angles x e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by simpa only [one_mul] using angles_small (le_refl ‖x‖) e)

theorem edgeL_le (e : Edge) (x : LogField) : ‖edgeL e x‖ ≤ ‖x‖ :=
  angles_small (le_refl ‖x‖) e

end Axial

namespace Cube
open Axial Flat

def linkProduct (p : Color × Color) := angle (rotate p.1 * rotate p.2)

def linkQuotient (p : Color × Color) := angle (rotate p.1 * (rotate p.2)⁻¹)

theorem linkProduct_bound (n : ℕ) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ r → AtBound n linkProduct x C := by
  simp_rw [← mem_closedBall_zero_iff]
  apply AtBound.of_compact (isCompact_closedBall _ _)
  intro x _
  have h : SmoothLink n (fun p : Color × Color => rotate p.1) x :=
    (show ContDiffAt ℝ n (fun v => (rotate v : Quaternion ℝ)) x.1 from
      rotate_smooth n _).comp x contDiffAt_fst
  have g : SmoothLink n (fun p : Color × Color => rotate p.2) x :=
    (show ContDiffAt ℝ n (fun v => (rotate v : Quaternion ℝ)) x.2 from
      rotate_smooth n _).comp x contDiffAt_snd
  exact contDiffAt_pi.mpr (h.mul g).log

theorem linkQuotient_bound (n : ℕ) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ r → AtBound n linkQuotient x C := by
  simp_rw [← mem_closedBall_zero_iff]
  apply AtBound.of_compact (isCompact_closedBall _ _)
  intro x _
  have h : SmoothLink n (fun p : Color × Color => rotate p.1) x :=
    (show ContDiffAt ℝ n (fun v => (rotate v : Quaternion ℝ)) x.1 from
      rotate_smooth n _).comp x contDiffAt_fst
  have g : SmoothLink n (fun p : Color × Color => rotate p.2) x :=
    (show ContDiffAt ℝ n (fun v => (rotate v : Quaternion ℝ)) x.2 from
      rotate_smooth n _).comp x contDiffAt_snd
  exact contDiffAt_pi.mpr (h.mul g.inv).log

end Cube

namespace Tile.ShellChart
open Cover Grid Flat Axial Cube

set_option synthInstance.maxSize 1024

def cubeLinks (i : ℕ) (x : LogField) := lift (cubeInput i x)

def readEdge (i : ℕ) (e : Edge) : Edge :=
  (signedSite (project (i+1) (i+1) e.1),e.2)

theorem cubeLinks_eq (i : ℕ) (x : LogField) (e : Edge) :
    cubeLinks i x e = rotate (edgeL (readEdge i e) x) := by
  simp only [cubeLinks,cubeInput,lift,Box.periodic,oriented_pack,sub_zero]
  rfl

theorem cubeLinks_small (i : ℕ) {x : LogField} {s : ℝ} (hx : ‖x‖ ≤ s) :
    Binary.Small (3*s) (cubeLinks i x) := by
  intro e
  rw [cubeLinks_eq]
  exact (rotate_gap _).trans (mul_le_mul_of_nonneg_left ((edgeL_le _ _).trans hx) (by norm_num))

def absolute (i k : ℕ) (p : LogField × CubeSlice i k) : CubeSlice i k :=
  absoluteField (cubeLinks i p.1) p.2

theorem absolute_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i k, ∀ p, ‖p‖ ≤ 1 → AtBound n (absolute i k) p C := by
  obtain ⟨C,hc,h⟩ := linkProduct_bound n 1
  refine ⟨AtBound.compCost n C (max 1 1), AtBound.compCost_nonneg n hc _,fun i k p hp =>
    AtBound.pi (AtBound.compCost_nonneg n hc _) fun e => ?_⟩
  let z := site e.1.val.1
  let a := e.1.val.2
  let V : LogField × CubeSlice i k → Color := fun q => extract e.1 q.2
  obtain ⟨L,hL,hR⟩ : ∃ L : LogField →L[ℝ] Color, (∀ x, ‖L x‖ ≤ ‖x‖) ∧
      ∀ x, sampledRef (i+1) (i+1) k (cubeLinks i x) e.1 = rotate (L x) := by
    by_cases ht : crosses (2^k) z a
    · refine ⟨edgeL (readEdge i (cell (2^k) z,a)),edgeL_le _,fun x => ?_⟩
      change Cube.reference (2^k) _ (z,a) = _
      rw [Cube.reference,if_pos ht,cubeLinks_eq]
    · refine ⟨0,fun x => by simp,fun x => ?_⟩
      change Cube.reference (2^k) _ (z,a) = _
      rw [Cube.reference,if_neg ht,ContinuousLinearMap.zero_apply,rotate_zero]
  have hid := AtBound.unitBall hp n
  have hv : AtBound n V p 1 := hid.snd.contraction _ (fun v => extract_bound v e.1)
  have hu : AtBound n (fun q => L q.1) p 1 := hid.fst.contraction L hL
  have hpair := hv.prod hu
  refine ((AtBound.comp (f := fun y => (V y,L y.1)) (x := p) (h _ (hpair.value.trans (by simp))) hpair).proj e.2).congr
    (Eventually.of_forall fun q => ?_)
  simp only [absolute,absoluteField,recenterLinks,Cube.move,hR,Function.comp_apply,linkProduct,V]

end Tile.ShellChart
end KS
