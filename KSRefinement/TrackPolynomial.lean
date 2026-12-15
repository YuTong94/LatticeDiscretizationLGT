import KSRefinement.TrackFlow
import KSRefinement.HalfInverse

/-!
# Finite-order bounds on time-dependent quaternion polynomials
-/
noncomputable section
namespace KS.Smooth.AtBound

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ} {x : E} {A B : ℝ}

theorem ringMul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : E → R}
    (hf : AtBound n f x A) (hg : AtBound n g x B) :
    AtBound n (fun y => f y * g y) x (2^n * A * B) := by
  have hl := hf.linear (ContinuousLinearMap.mul ℝ R) (ContinuousLinearMap.opNorm_mul_le _ _)
  rw [one_mul] at hl
  exact hl.clm_apply hg

theorem scale {a : E → ℝ} {f : E → F} (ha : AtBound n a x A) (hf : AtBound n f x B) :
    AtBound n (fun y => a y • f y) x (2^n * A * B) := by
  have hl := ha.linear (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
    ContinuousLinearMap.opNorm_lsmul_le
  rw [one_mul] at hl
  exact hl.clm_apply hf

end KS.Smooth.AtBound

namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

open Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x : E}
  {A B C D : ℝ} {f g : E → Motion N} {a : E → ℝ}

def adjoint : Motion N →L[ℝ] Motion N :=
  LinearMap.mkContinuous ({
    toFun := star
    map_add' := fun _ _ => star_add _ _
    map_smul' := fun c f => by
      funext e
      apply ContinuousMap.ext
      intro t
      exact Quaternion.star_smul c (f e t) } : Motion N →ₗ[ℝ] Motion N)
    1 fun f => by rw [one_mul]; exact (norm_star f).le

theorem conjugate (hf : AtBound n f x A) : AtBound n (fun y => star (f y)) x A :=
  hf.contraction adjoint fun v => (norm_star v).le

theorem select (hf : AtBound n f x A) (l : Link N → Link N) :
    AtBound n (fun y => f y ∘ l) x A :=
  AtBound.pi hf.nonneg fun i => hf.proj (l i)

def triple (n : ℕ) (A B C : ℝ) := 2^n * (2^n * A * B) * C

theorem triple_bound {k : E → Motion N} (hf : AtBound n f x A)
    (hg : AtBound n g x B) (hk : AtBound n k x C) :
    AtBound n (fun y => f y * g y * k y) x (triple n A B C) :=
  (hf.ringMul hg).ringMul hk

def stapleCost (n : ℕ) (A : ℝ) := triple n A A A + triple n A A A

theorem staple_jet (hf : AtBound n f x A) :
    AtBound n (fun y => staple (f y)) x (stapleCost n A) :=
  (triple_bound (select hf up₁) (select hf up₂) (conjugate (select hf up₃))).add
    (triple_bound (conjugate (select hf low₁)) (select hf low₂) (select hf low₃))

def forceCost (n : ℕ) (A : ℝ) := |(1/2:ℝ)| *
  (triple n (stapleCost n A) A A + triple n A (stapleCost n A) A)

theorem force_jet (hf : AtBound n f x A) :
    AtBound n (fun y => force (f y)) x (forceCost n A) :=
  ((triple_bound (staple_jet hf) (conjugate hf) hf).sub
    (triple_bound hf (conjugate (staple_jet hf)) hf)).smul (1/2)

def accelCost (n : ℕ) (A B C : ℝ) :=
  |(-1:ℝ)| * triple n B B A + 2^n * (2^n*C*C) * forceCost n A

theorem acceleration_jet (hf : AtBound n f x A) (hg : AtBound n g x B)
    (ha : AtBound n a x C) :
    AtBound n (fun y => acceleration (a y) (f y) (g y)) x (accelCost n A B C) := by
  have he : AtBound n (fun y => (a y)^2) x (2^n*C*C) := by simp only [sq]; exact ha.mul ha
  exact ((triple_bound hg (conjugate hg) hf).smul (-1)).sub (he.scale (force_jet hf))

end KS.Microscopic.Path
