import KSRefinement.SliceScales

/-!
# A fixed choice of minimum, tilt and loop coefficients

The center is chosen by its stationary equation, independently of the
cutoff and the trial coupling. The small-curvature theorem identifies
this choice with the unique constrained minimum.
-/
noncomputable section
namespace KS
open Flat Axial Trial Block Wilson Grid
open scoped Classical

set_option synthInstance.maxSize 1024

namespace Flat

variable {I : Type} [Fintype I] [DecidableEq I] {a b K : ℝ}
  {f : (I → ℝ) → ℝ} {x : I → ℝ}

def stationaryPoint (a : ℝ) (f : (I → ℝ) → ℝ) :=
  Classical.epsilon fun y => ‖y‖ ≤ 2*a ∧ gradVec f y = 0

theorem InteriorMinimum.stationaryPoint_eq (h : InteriorMinimum f a b K x) :
    stationaryPoint a f = x := by
  have he : ∃ y, ‖y‖ ≤ 2*a ∧ gradVec f y = 0 :=
    ⟨x,by linarith [h.interior,norm_nonneg x],h.stationary⟩
  exact h.unique _ (Classical.epsilon_spec he).1 (Classical.epsilon_spec he).2

end Flat
namespace Tile
variable {S : Schedule} {A : Interaction S} {k m N T : ℕ} [NeZero N] [NeZero T]

structure ShellChart {S : Schedule} (A : Interaction S) (k : ℕ) where
  R : Radii k
  d : MorseParameters
  P : SliceRadii R d
  valid : ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Repeats N T B →
    ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ d.c → Axial.Regular δ B → ∀ m,
      ∃ x, d.Valid N T k B δ (constrainedEnergy A m 0 B d.r) x

def shellChart (A : Interaction S) (ha : A.Regular) (k : ℕ) : ShellChart A k :=
  let R := radii k
  let d := (classical_morse A ha k).choose
  ⟨R,d,sliceRadii R d,(classical_morse A ha k).choose_spec⟩

namespace ShellChart
variable (Q : ShellChart A k)

def energy (m : ℕ) (U : SpaceTime N T) (y : Source N T k → ℝ) :=
  constrainedEnergy A m 0 (coarseField (readB U)) Q.d.r y

def center (m : ℕ) (U : SpaceTime N T) := stationaryPoint Q.d.a (Q.energy m U)

def minimum (m : ℕ) (U : SpaceTime N T) := Q.energy m U (Q.center m U)

def tilt (m : ℕ) (U : SpaceTime N T) :=
  Q.R.globalTilt (readB U) Q.d Q.P.u (Q.energy m U) (Q.center m U) S.μ (A.atRatio m)

def coeffs (m : ℕ) (U : SpaceTime N T) := Shell.loopCoeffs (Q.tilt m U)

def margin (m : ℕ) (U : SpaceTime N T) (ε : ℝ) :=
  CentralMargin k (readB U) Q.d (Q.center m U) ε

def bounded (m : ℕ) (U : SpaceTime N T) (D : ℝ) :=
  Shell.Perturbation (Q.tilt m U) 5 9 (Fintype.card (Source N T k) * D) D

theorem center_valid {δ : ℝ} {U : SpaceTime N T} (m : ℕ) (hd : 0 ≤ δ) (hs : δ ≤ Q.d.c)
    (hu : Axial.Regular δ (lift U)) :
    Q.d.Valid N T k (coarseField (readB U)) δ (Q.energy m U) (Q.center m U) := by
  have he : coarseField (readB U) = lift U := by rw [readB,coarseField,(Torus.chart N T).pack_read]
  have hp : Repeats N T (coarseField (readB U)) := repeats _
  obtain ⟨x,hx⟩ := Q.valid N T _ hp hd hs (he.symm ▸ hu) m
  have hv : Q.d.Valid N T k (coarseField (readB U)) δ (Q.energy m U) x := hx
  rw [center,hv.1.minimum.stationaryPoint_eq]
  exact hv

end ShellChart
end Tile
end KS
