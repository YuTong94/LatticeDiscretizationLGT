import KSRefinement.ClassicalSlope

/-!
# A classical assignment by subtracting a stationary variation

Choose a reference chart G, in particular the one retaining the
quadratic entry alone. Subtract the reference first variation along
the displacement from its stationary point to the full one. Summing
over children and then over roots cancels the subtraction exactly.
All positive loop orders keep their original assignment.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Decay Smooth Filter Topology Finset
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A B : Interaction S} {k m N T : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {g : Frame} (Q : ShellChart A k)

variable (G : ShellChart B k)

def centerGap (m : ℕ) (U : SpaceTime N T) := Q.center m U - G.center m U

def compensation (m : ℕ) (U : SpaceTime N T) (z : Point N T) :=
  (2:ℝ)^k * collectAt (coarseRoot N T k) (G.siteSlope m U (Q.centerGap G m U)) z

theorem compensation_zero (hB : B.Regular) (hb : G.R.Adequate) (hu : G.near U)
    (m : ℕ) : ∑ z, Q.compensation G m U z = 0 := by
  simp only [compensation,← mul_sum,sum_collectAt,G.sum_slope hB hb hu, mul_zero]

def compensated (_hB : B.Regular) (_hb : G.R.Adequate) : Assignment S where
  outputRoot m U z d := Q.outputRoot m U z d - if d = 0 then Q.compensation G m U z else 0
  admissible m := ColorInvariant S.μ (A.atRatio m)

def compensated_balance (hB : B.Regular) (hb : G.R.Adequate) :
    Balance Q (Q.compensated G hB hb) where
  radius := G.P.σ/2
  pos := half_pos G.P.small
  allowed _ h := h
  balance := by
    intro N T _ _ m U hu d
    simp only [compensated]
    by_cases hd : d = 0
    · simp only [hd,ite_true,sum_sub_distrib,Q.compensation_zero G hB hb hu,sub_zero]
    simp only [ite_eq_right hd,sub_zero]

theorem compensated_zero (hB : B.Regular) (hb : G.R.Adequate) (m : ℕ)
    (U : SpaceTime N T) (z : Point N T) :
    (Q.compensated G hB hb).outputRoot m U z 0 =
      (2:ℝ)^k * collectAt (coarseRoot N T k)
        (fun i => Q.siteEnergy m U i (Q.center m U) - G.siteSlope m U (Q.centerGap G m U) i) z := by
  change Q.outputRoot m U z 0 - Q.compensation G m U z = _
  rw [outputRoot,compensation,← mul_sub,classicalRoot,oldRoot,collectAt,collectAt,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  split
  · rfl
  rw [sub_zero]

theorem compensated_succ (hB : B.Regular) (hb : G.R.Adequate) (m : ℕ)
    (U : SpaceTime N T) (z : Point N T) (d : ℕ) :
    (Q.compensated G hB hb).outputRoot m U z (d+1) = Q.outputRoot m U z (d+1) := by
  simp [compensated]

def reference (S : Schedule) (k : ℕ) := charts S.quadraticOnly S.quadratic_regular k

theorem reference_adequate (S : Schedule) (k : ℕ) : (reference S k).R.Adequate :=
  charts_adequate S.quadraticOnly S.quadratic_regular k

def stationaryAssignment : Assignment S :=
  Q.compensated (reference S k) S.quadratic_regular (reference_adequate S k)

def stationary_balance : Balance Q Q.stationaryAssignment :=
  Q.compensated_balance (reference S k) S.quadratic_regular (reference_adequate S k)

end KS.Tile.ShellChart
