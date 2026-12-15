import KSRefinement.RouteSegment

/-!
# The T3 estimate in terms of the physical mesh sizes

The residual constant is independent of the periods in time, the
number of steps and all unused normal coordinates. The dependence
on the coarsest spacing is exactly its power -12/5 in this estimate.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
variable {C B K D s μ L : ℝ} {x : R.Inputs}

open ScalePair
variable {d : ℝ} {u : R.Fields}
variable {b : Budget hA k ρ L D}

omit [NeZero T] in
theorem residue_eq (R : Route N T n k) (i : ℕ) :
    residue (R.limit R.J) (R.limit i) =
      R.spacing R.J ^ (-12/5:ℝ) * R.spacing i ^ (47/100:ℝ) := by
  unfold residue limit
  rw [← rpow_mul_natCast (R.spacing_pos _).le,← rpow_mul_natCast (R.spacing_pos _).le,
    div_eq_mul_inv,← rpow_neg (R.spacing_pos _).le]
  norm_num

theorem Segment.parent (a : R.Segment hA ρ L D (j+1) u x) (hj : j < R.J)
    (hb : b.Ready R) :
    R.Parent j b.B (u (j+1)) (R.gaussianField hA ρ (j+1) x) :=
  (a.stable hj hb).parent hj a.limited

theorem Segment.defect_le (a : R.Segment hA ρ L D j u x)
    (hb : b.Ready R) (i : Fin R.J) (hi : j ≤ i.val) :
    ‖R.defect hA ρ u x i‖ ≤
      b.residual N * R.spacing R.J ^ (-12/5:ℝ) * R.spacing i ^ (47/100:ℝ) := by
  obtain ⟨l,hl⟩ := i
  obtain ⟨w,hw,he⟩ := a.step l hl hi
  have ht := (a.tail (hi.trans (Nat.le_succ l))).parent hl hb
  have ha := ht.joint hl b.cost b.positive (a.limited ⟨l,hl⟩ hi) hw
  rw [defect_step hl _ _ _ _ w he,mul_assoc,← residue_eq]
  exact ha.residual_step hl b.control hb.chart

/-- The two deterministic bounds needed to use the exact expansion. -/
structure Controlled (R : Route N T n k) (hA : A.Regular) (ρ D C : ℝ)
    (u : R.Fields) (x : R.Inputs) : Prop where
  initial : ‖u R.J‖ ≤ D * exp (4/5*R.final)
  errors : ∀ i : Fin R.J, ‖R.defect hA ρ u x i‖ ≤
    C * R.spacing R.J ^ (-12/5:ℝ) * R.spacing i ^ (47/100:ℝ)

theorem Segment.controlled (a : R.Segment hA ρ L D 0 u x) (hb : b.Ready R) :
    R.Controlled hA ρ D (b.residual N) u x :=
  ⟨R.initial_power ▸ a.start,fun i => a.defect_le hb i (Nat.zero_le _)⟩

theorem Segment.t3 (a : R.Segment hA ρ L D 0 u x) (hb : b.Ready R) :
    R.Controlled hA ρ D (b.residual N) u x ∧
    ∀ j ≤ R.J, u j - R.gaussianField hA ρ j x =
      R.propagate S j R.J (u R.J) + R.quadraticField hA ρ j x x +
        R.accumulate S j (R.defect hA ρ u x) :=
  ⟨a.controlled hb,fun _ hj => duhamel hA ρ u x hj⟩

end KS.Tile.Route
