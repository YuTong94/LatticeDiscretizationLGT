import KSRefinement.DensityJet
import KSRefinement.TaylorNatural
import KSRefinement.ColorTransport
import KSRefinement.SmoothConstraint

/-!
# Exponentiating the two endpoints of a link

The input is the triple consisting of the tail gauge, the link
logarithm and the head gauge. Derivatives use the half-angle
coordinates of the physical chart.
-/
noncomputable section
namespace KS.Cube
open Axial Wilson Flat Smooth Metric
open scoped Classical
abbrev GaugeTriple := Color × Color × Color

def adjust (x : GaugeTriple) : Color :=
  angle (rotate x.1 * rotate x.2.1 * (rotate x.2.2)⁻¹)

@[simp] theorem adjust_zero : adjust 0 = 0 := by simp [adjust]

theorem adjust_smooth (n : ℕ) (x : GaugeTriple) : ContDiffAt ℝ n adjust x := by
  have h {v : GaugeTriple → Color} (hv : ContDiffAt ℝ n v x) :
      SmoothLink n (fun y => rotate (v y)) x :=
    (show ContDiffAt ℝ n (fun a => (rotate a : Q)) (v x) from rotate_smooth n _).comp x hv
  have ha := h (v := Prod.fst) contDiffAt_fst
  have hb := h (v := fun y => y.2.1) (contDiffAt_fst.comp x contDiffAt_snd)
  have hc := h (v := fun y => y.2.2) (contDiffAt_snd.comp x contDiffAt_snd)
  exact contDiffAt_pi.mpr fun i => ((ha.mul hb).mul hc.inv).log i

theorem adjust_cost (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖x‖ ≤ 1 → AtBound n adjust x D := by
  obtain ⟨D,hd,h⟩ := AtBound.of_compact (isCompact_closedBall (0:GaugeTriple) 1) n
    (fun x _ => adjust_smooth n x)
  exact ⟨D,hd,fun x hx => h x (mem_closedBall_zero_iff.mpr hx)⟩

theorem rotate_ray (v : Color) :
    Block.Tangent (fun t : ℝ => rotate (t • v)) (embed v) := by
  have he : (fun t : ℝ => rotate (t • v)) =
      (fun t : ℝ => Binary.linkExp t (embed v) (embed_skew v)) := by
    funext t
    apply Subtype.ext
    rw [rotate_val,map_smul]
    rfl
  rw [he]
  exact Binary.ray_varies (fun _ => embed v) (fun _ => embed_skew v) (0,0)

theorem adjust_first (v : GaugeTriple) :
    fderiv ℝ adjust 0 v = v.1 + v.2.1 - v.2.2 := by
  apply derivative_value ((adjust_smooth 1 _).differentiableAt (by simp))
  apply hasDerivAt_pi.mpr
  intro i
  have h := angle_rate (((rotate_ray v.1).mul (rotate_ray v.2.1)).mul
    (rotate_ray v.2.2).inv) i
  simp only [map_add,map_neg,componentL_eq,embed_coord] at h
  simpa only [adjust,Prod.smul_fst,Prod.smul_snd,Pi.sub_apply,Pi.add_apply,sub_eq_add_neg] using h

def adjustSecond := fderiv ℝ (fderiv ℝ adjust) 0

def tripleSpin (a : SU2) : GaugeTriple →L[ℝ] GaugeTriple :=
  (transportCL a).prodMap ((transportCL a).prodMap (transportCL a))

theorem tripleSpin_apply (a : SU2) (x : GaugeTriple) :
    tripleSpin a x = (transport a x.1, transport a x.2.1, transport a x.2.2) := rfl

theorem adjust_spin (a : SU2) (x : GaugeTriple) :
    adjust (tripleSpin a x) = transport a (adjust x) := by
  simp only [tripleSpin_apply,adjust,transport_angle,rotate_transport]
  apply congrArg angle
  group

theorem spin_second {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (h : ContDiffAt ℝ 2 f 0)
    (L : E →L[ℝ] E) (P : F →L[ℝ] F) (he : ∀ x, f (L x) = P (f x)) (u v : E) :
    fderiv ℝ (fderiv ℝ f) 0 (L u) (L v) = P (fderiv ℝ (fderiv ℝ f) 0 u v) := by
  let I := ContinuousLinearMap.id ℝ E
  let J := ContinuousLinearMap.id ℝ F
  have he' : J ∘ f ∘ L = P ∘ f ∘ I := funext he
  have hh := second_natural h L J u v
  rw [he',second_natural h I P] at hh
  exact hh.symm

theorem adjustSecond_spin (a : SU2) (u v : GaugeTriple) :
    adjustSecond (tripleSpin a u) (tripleSpin a v) = transport a (adjustSecond u v) := by
  have h : ContDiffAt ℝ 2 adjust 0 := by simpa using adjust_smooth 2 0
  exact spin_second h (tripleSpin a) (transportCL a) (adjust_spin a) u v

end KS.Cube
