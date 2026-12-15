import KSRefinement.UniformPerturbation
import KSRefinement.LoopRoots

/-!
# Site contributions to the classical value and the first loop

At zero shell coordinate the inverse Morse map returns the minimum.
The normal penalty vanishes there. The remaining geometry consists of
two diagonal hard-constraint terms, the Morse logarithm and the Haar factors.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Block Grid Cube Wilson Decay Finset Real Cover
open scoped Classical Matrix

set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {k N T : ℕ} [NeZero N] [NeZero T]
  {U : SpaceTime N T} (Q : ShellChart A k)

def collectAt {I X : Type} [Fintype I] [DecidableEq X]
    (p : I → X) (g : I → ℝ) (x : X) :=
  ∑ i, if p i = x then g i else 0

theorem sum_collectAt {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]
    (p : I → X) (g : I → ℝ) :
    ∑ x, collectAt p g x = ∑ i, g i := by
  unfold collectAt
  rw [sum_comm]
  simp

def coarseRoot (N T k : ℕ) (z : Point (N*2^k) (T*2^k)) :=
  project N T (cell (2^k) (site z))

def pairRoot (N T k : ℕ) (i : Source N T k) := coarseRoot N T k i.1.val.1

def fieldAtMin (m : ℕ) (U : SpaceTime N T) := planted k (readB U) Q.d (Q.center m U)

def oldRoot (m : ℕ) (U : SpaceTime N T) (t : ℝ) (v : Jets) :=
  collectAt (coarseRoot N T k) fun z => scaledRoot S.μ t v (site z) (Q.fieldAtMin m U)

def classicalRoot (m : ℕ) (U : SpaceTime N T) := Q.oldRoot m U 0 (A.atRatio m)

def inheritedRoot (m : ℕ) (U : SpaceTime N T) (j : ℕ) :=
  Q.oldRoot m U 1 (loopJet (A.atRatio m) (j+1))

theorem minimum_sum (hu : Q.near U) (m : ℕ) :
    Q.minimum m U = ∑ z, Q.classicalRoot m U z := by
  have hk := (Q.center_control hu m).1.kernel
  rw [minimum,energy,constrainedEnergy,normalEnergy,hk]
  simp only [Decay.mass,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sum_const_zero,zero_div,add_zero,classicalRoot,oldRoot,sum_collectAt]
  rfl

theorem input_origin (hu : Q.near U) (m : ℕ) : Q.input m U 0 = Q.center m U := by
  letI := fineMetric N T k
  have hv := Q.center_control hu m
  have hd : ‖Q.center m U - Q.center m U‖ ≤ Q.d.domain := by
    simpa using Q.d.domain_pos.le
  have he := (hv.2.coordinates (d := Q.d)).recover hd
  rw [centeredMorse,sub_self,morseMap_zero] at he
  change fromMorse Q.d (Q.energy m U) (Q.center m U) (trimBox Q.P.u 0) = _
  rw [trimBox_inside Q.P.cutoff (by simpa using (half_pos Q.P.cutoff).le)]
  exact he

theorem tilt_origin (hu : Q.near U) (m j : ℕ) :
    Q.tilt m U j 0 =
      (if j = 0 then Q.R.jacobianCost (readB U) Q.d (Q.energy m U)
        (Q.center m U) (Q.center m U) else 0) + ∑ z, Q.inheritedRoot m U j z := by
  change Q.R.localTilt (readB U) Q.d (Q.energy m U) (Q.center m U) S.μ
    (A.atRatio m) j (Q.input m U 0) = _
  rw [Q.input_origin hu,Radii.localTilt,inheritedRoot,oldRoot,sum_collectAt]
  rfl

def gramMatrix (k : ℕ) (U : SpaceTime N T) :=
  let L := baseMatrix N T k (coarseField (readB U))
  L * Lᵀ

def gramRoot (k : ℕ) (U : SpaceTime N T) :=
  collectAt (fun i : Target N T => i.1.1) fun i => matrixLog (gramMatrix k U) i i / 2

theorem gram_sum (hr : PencilRegular (gramMatrix k U)) :
    gramCost k (readB U) = ∑ z, gramRoot k U z := by
  rw [gramRoot,sum_collectAt,← sum_div]
  exact congrArg (· / 2) hr.trace_log.symm

def jacobianRoot (m : ℕ) (U : SpaceTime N T) (z : Point N T) :=
  gramRoot k U z +
  collectAt (pairRoot N T k) (fun i =>
    morseLogEntry (Q.energy m U) (Q.center m U) 0 i +
    correctionEntry k (readB U) (Q.solution U (Q.center m U)) i) z +
  collectAt (fun i : Fine N T k => pairRoot N T k (i,0)) (fun i =>
    -log (haarJac Q.R.d (colors (Q.solution U (Q.center m U)) i))) z

theorem jacobian_sum (hu : Q.near U) (hr : PencilRegular (gramMatrix k U)) (m : ℕ) :
    Q.R.jacobianCost (readB U) Q.d (Q.energy m U) (Q.center m U) (Q.center m U) =
      ∑ z, Q.jacobianRoot m U z := by
  have hh := Q.R.valid.chart N T _ (Q.field_regular hu)
  have hy : Q.Inside m U (Q.center m U) := by
    rw [Inside,sub_self,norm_zero]
    exact Q.domainRadius_pos
  have hz := (Q.solution_cap hu hy).trans_lt
    (Q.P.cap_inside.trans_le (min_le_left ..))
  have hd : ‖Q.center m U - Q.center m U‖ ≤ Q.d.domain := by
    simpa using Q.d.domain_pos.le
  have he := Flat.jacobian_sum (Q.center_control hu m) hh hd hz
  dsimp only at he
  rw [sub_self,gram_sum hr,sum_add_distrib] at he
  simp only [jacobianRoot,sum_add_distrib,sum_collectAt]
  exact he

end KS.Tile.ShellChart
