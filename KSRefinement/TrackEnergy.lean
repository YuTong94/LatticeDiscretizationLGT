import KSRefinement.TrackSmooth
import KSRefinement.TrackMagnetic

/-!
# The two terms of the action as continuous scalar tracks
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

open Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x : E}
  {A B C D : ℝ} {f g : E → Motion N} {a : E → ℝ}

variable {p : Data N} {v : ℝ → Motion N} {l : ℝ}

def starCurve : Track Quat →L[ℝ] Track Quat :=
  LinearMap.mkContinuous ({
    toFun := star
    map_add' := star_add
    map_smul' := fun c f => ContinuousMap.ext fun t => Quaternion.star_smul c (f t) } :
      Track Quat →ₗ[ℝ] Track Quat)
    1 fun f => by rw [one_mul]; exact (norm_star f).le

def realCurve : Track Quat →L[ℝ] Track ℝ :=
  LinearMap.mkContinuous ({
    toFun := fun y => dot y (flat 1)
    map_add' := fun _ _ => ContinuousMap.ext fun _ => by
      simp only [dot_eq,ContinuousMap.add_apply,inner_add_left]
    map_smul' := fun _ _ => ContinuousMap.ext fun _ => by
      simp only [dot_eq,ContinuousMap.smul_apply,real_inner_smul_left,smul_eq_mul,RingHom.id_apply] } :
      Track Quat →ₗ[ℝ] Track ℝ)
    1 fun f => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
      exact (abs_real_inner_le_norm (f t) 1).trans (by simpa using f.norm_coe_le_norm t)

theorem realCurve_le (y : Track Quat) : ‖realCurve y‖ ≤ ‖y‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
  exact (abs_real_inner_le_norm (y t) 1).trans (by simpa using y.norm_coe_le_norm t)

theorem dot_rep (x y : Track Quat) : dot x y = realCurve (x * starCurve y) := by
  apply ContinuousMap.ext
  intro t
  change ⟪x t,y t⟫ = ⟪x t * star (y t),(1:Quat)⟫
  rw [Quaternion.inner_def,Quaternion.inner_def,star_one,mul_one]

theorem dot_jet {u v : E → Track Quat} (hu : AtBound n u x A) (hv : AtBound n v x B) :
    AtBound n (fun y => dot (u y) (v y)) x (2^n*A*B) := by
  simp_rw [dot_rep]
  exact (hu.ringMul (hv.contraction starCurve fun k => (norm_star k).le)).contraction
    realCurve realCurve_le

theorem dot_smooth {u v : E → Track Quat} (hu : ContDiffAt ℝ n u x)
    (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y => dot (u y) (v y)) x := by
  simp_rw [dot_rep]
  exact realCurve.contDiff.contDiffAt.comp x (hu.mul (starCurve.contDiff.contDiffAt.comp x hv))

def pairing (P R : Motion N) := ∑ e : Link N, dot (P e) (R e)

def kinetic (P : Motion N) := pairing P P

def square (Q : Motion N) (z : Vertex N) :=
  flat (1:ℝ) - dot (face Q z).1 (face Q z).2

def spatial (Q : Motion N) := ∑ z : Vertex N, square Q z

theorem pairing_at (P R : Motion N) (t : Time) :
    pairing P R t = innerSum (atTime t P) (atTime t R) := by
  unfold pairing innerSum
  rw [ContinuousMap.sum_apply]
  rfl

theorem kinetic_at (P : Motion N) (t : Time) :
    kinetic P t = ∑ e : Link N, ‖P e t‖^2 := by
  simp only [kinetic,pairing_at,innerSum,at_time,real_inner_self_eq_norm_sq]

theorem spatial_at (Q : Motion N) (t : Time) :
    spatial Q t = magnetic (atTime t Q) := by
  rw [spatial,ContinuousMap.sum_apply]
  rfl

theorem pairing_smooth (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => pairing (f y) (g y)) x := by
  exact ContDiffAt.sum fun e _ => dot_smooth (contDiffAt_pi.mp hf e) (contDiffAt_pi.mp hg e)

def squareCost (n : ℕ) (A : ℝ) := 1 + 2^n * (2^n*A*A) * (2^n*A*A)

theorem square_jet (hf : AtBound n f x A) (z : Vertex N) :
    AtBound n (fun y => square (f y) z) x (squareCost n A) := by
  have hc : ‖flat (1:ℝ)‖ ≤ 1 := by simp
  exact (AtBound.const hc).sub (dot_jet
    ((hf.proj (z,0)).ringMul (hf.proj (z+axis 0,1)))
    ((hf.proj (z,1)).ringMul (hf.proj (z+axis 1,0))))

theorem spatial_smooth (hf : AtBound n f x A) :
    ContDiffAt ℝ n (fun y => spatial (f y)) x :=
  ContDiffAt.sum fun z _ => (square_jet hf z).smooth

end KS.Microscopic.Path
