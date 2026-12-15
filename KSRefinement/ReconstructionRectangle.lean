import KSRefinement.ReconstructionCubes
import KSRefinement.ReconstructionPull

/-!
# Rectangular tori and the centered cubic approximants

Each coordinate chooses a cube about its own parent vertex. The
joint derivative estimates are independent of the rectangular
periods. The approximation error only uses a common box radius.
-/
noncomputable section
namespace KS.Tile
open KS.Flat KS.Axial KS.Grid KS.Cover Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m i : ℕ} [NeZero N] [NeZero T]
  {R : ℝ}

namespace Box

def fromAngles (x : Target N T → ℝ) : SpaceTime N T :=
  pack fun y a => rotate (fun c => x ((y,a),c))

theorem fromAngles_eq (x : Target N T → ℝ) (z : Point N T) :
    periodic z (angles (pullCoarse z x)) = fromAngles x := by
  unfold periodic fromAngles
  congr 1
  funext y a
  apply congrArg rotate
  funext c
  change x ((z + project N T (signedSite (y-z)),a),c) = _
  rw [project_signed,add_sub_cancel]

theorem fromAngles_read {U : SpaceTime N T} (hu : ∀ e, gap (lift U e) < Chart.width/4) :
    fromAngles (coarseAngles N T (lift U)) = U := by
  refine Eq.trans ?_ (pack_oriented U)
  unfold fromAngles
  congr 1
  funext y a
  change rotate (angle (lift U (site y,a))) = _
  rw [rotate_angle (hu _),lift,project_site]

end Box

namespace ShellChart
open Smooth Box Real
variable (Q : ShellChart A k)

def finiteAngles (m : ℕ) (p : ChartData N T k) :=
  Q.readAngles m (fromAngles p.1) p.2

def centralAxis (i : ℕ) (e : Source N T k) :=
  copyAxis k (pairRoot N T k e) (0 : Point (i+1) (i+1)) e

omit [NeZero N] [NeZero T] in
theorem centralAxis_root (i : ℕ) (e : Source N T k) :
    pairRoot (i+1) (i+1) k (centralAxis i e) = 0 := by
  rw [centralAxis,pairRoot_copy,copy_center]

def localAngles (m i : ℕ) (p : ChartData N T k) (e : Source N T k) :=
  Q.angleRow m i (centralAxis i e) (pullData k (pairRoot N T k e) p)

theorem local_derivatives (hA : A.Regular) (ha : Q.R.Adequate) (n : ℕ) :
    ∃ s C : ℝ, 0 < s ∧ 0 ≤ C ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m i, ∀ p : ChartData N T k,
        ‖p‖ < s → AtBound n (Q.localAngles m i) p C := by
  obtain ⟨s,C,hs,hc,h⟩ := Q.angle_bounds hA ha n
  refine ⟨min s 1,AtBound.compCost n C 1,lt_min hs zero_lt_one,
    AtBound.compCost_nonneg n hc _,?_⟩
  intro N T _ _ m i p hp
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hp
  refine AtBound.pi (AtBound.compCost_nonneg n hc _) (fun e => ?_)
  let z := pairRoot N T k e
  have hg := (AtBound.unitBall h₂.le n).contraction (pullData k z) (pullData_norm k z)
  exact AtBound.comp (f := pullData k z) (x := p)
    (h m i _ (centralAxis_root i e) _ ((pullData_norm k z p).trans_lt h₁)) hg

theorem local_approximation (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s : ℝ, 0 < s ∧ ∃ a : KernelCost,
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m i, ∀ p : ChartData N T k,
        ‖p.1‖ ≤ s → ∀ R, 0 ≤ R → Box.Fits N T R → Box.Fits (i+1) (i+1) R →
        ‖Q.finiteAngles m p - Q.localAngles m i p‖ ≤ a.size * exp (-a.rate*R) := by
  obtain ⟨s,hs,a,h⟩ := Q.angle_locality hA ha
  refine ⟨s/12,by positivity,a,?_⟩
  intro N T _ _ m i p hp R hr hz hy
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg a.nonneg (exp_pos _).le)).mpr fun e => ?_
  let z := pairRoot N T k e
  let v := pullNoise z p.2
  have hb := angles_small ((pullCoarse_norm z p.1).trans hp)
  have hh := h N T (i+1) (i+1) m _ _ (hb.regular z) (hb.regular 0)
    z 0 R hr hz hy (periodic_match hz hy z 0 (fun _ _ => rfl))
    _ _ (noise_matches k hy z 0 v) e rfl
  unfold v at hh
  rw [noise_pull,fromAngles_eq] at hh
  rw [Real.norm_eq_abs]
  exact hh

end ShellChart
end KS.Tile
