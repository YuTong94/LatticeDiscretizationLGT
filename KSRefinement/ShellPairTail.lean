import KSRefinement.RootFormula
import KSRefinement.ContractionSum

/-!
# Uniform truncation of the paired coordinates on every chart

For a fixed group length the constants do not depend on the spatial or
temporal period, the incoming ratio or the background in the chart.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Trial Block Grid Decay Finset Real
open scoped Classical

set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {k N T : ℕ} [NeZero N] [NeZero T]
  {U : SpaceTime N T} (Q : ShellChart A k)

theorem root_control (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m j, ∀ U : SpaceTime N T,
      Q.near U → ∀ r, RootControlAt (finePos N T k) (tiltPos N T k r) a.rate a.size a.size n
        (Q.term m U j r) := by
  obtain ⟨a,ha⟩ := Q.diagonal_control hA hR n
  obtain ⟨b,hb⟩ := Q.haar_control hA hR n
  obtain ⟨c,hc⟩ := Q.inherited_control hA hR n
  refine ⟨a.add (b.add c),?_⟩
  intro N T _ _ m j U hu r
  rcases r with r|r|r
  · exact KernelCost.left (ha N T m j U hu r) _
  · exact KernelCost.right a (KernelCost.left (hb N T m j U hu r) c)
  exact KernelCost.right a (KernelCost.right b (hc N T m j U hu r))

theorem pair_control (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m j, ∀ U : SpaceTime N T,
      Q.near U → Flat.PairBound (finePos N T k) a.rate a.size n (Q.tilt m U j) := by
  obtain ⟨a,ha⟩ := Q.root_control hA hR n
  obtain ⟨G,hG,hg⟩ := tilt_growth k (sumRate_pos n a.pos)
  have hc := a.nonneg
  refine ⟨⟨sumRate n a.rate,(a.size+a.size)*3^n*G,sumRate_pos n a.pos,by positivity⟩,?_⟩
  intro N T _ _ m j U hu
  rw [Q.tilt_eq (Q.regular hu)]
  exact (pair_of_roots a.pos.le hc hc (hg N T) (ha N T m j U hu)).const_add _

theorem tilt_smooth (hu : Q.near U) (m j n : ℕ) : ContDiff ℝ n (Q.tilt m U j) :=
  Q.P.top.global_smooth (by linarith : 2*(Q.P.σ^2/2) ≤ Q.P.σ^2) (Q.retained hu)
    (Q.center_control hu m) S.positive _ j n

theorem vertex_control (hA : A.Regular) (hR : Q.R.Adequate) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → Shell.VertexBound (finePos N T k) a.rate a.size 5 (Q.tilt m U) := by
  obtain ⟨a,ha⟩ := Q.pair_control hA hR 10
  have hp := div_pos a.pos (by norm_num : (0:ℝ) < 10)
  obtain ⟨G,_,hg⟩ := fine_growth k hp
  refine ⟨⟨a.rate/10,a.size,hp,a.nonneg⟩,?_⟩
  intro N T _ _ m U hu
  have hs (j : ℕ) : ContDiff ℝ (↑(9+1:ℕ)) (Q.tilt m U j) := Q.tilt_smooth hu m j 10
  have ht : GrowthAt (finePos N T k) (a.rate/10) (max 1 G) :=
    fun z => (hg N T z).trans (le_max_right ..)
  apply Shell.vertex_bound a.pos.le a.nonneg (fun j _ => by simpa using hs j)
    (fun j _ => ha N T m j U hu)
  exact fun j _ i => (((ha N T m j U hu).coordinates a.nonneg hp.le (by norm_num; linarith)).partial_rows a.nonneg (hs j) ht (le_max_left ..) i).test

def pairSource (m : ℕ) (U : SpaceTime N T) (d : ℕ) :=
  Shell.loopSource (pairRoot N T k) (Q.tilt m U) d

def truncatedPairs (m : ℕ) (U : SpaceTime N T) (d : ℕ) (R : ℝ) (x : Point N T) :=
  Shell.nearSource (pairRoot N T k) (finePos N T k) (Flat.position x) (Q.tilt m U) R d x

theorem pair_tail (hA : A.Regular) (hR : Q.R.Adequate) :
    ∃ η D : ℝ, 0 < η ∧ 0 ≤ D ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T, Q.near U →
      ∀ d x, |Q.pairSource m U d x| ≤ D ∧
        ∀ R, |Q.pairSource m U d x - Q.truncatedPairs m U d R x| ≤ D * exp (-η*R) := by
  obtain ⟨a,ha⟩ := Q.vertex_control hA hR
  let η := Shell.PairWord.rate a.rate 3 / 2
  have hp : 0 < η := half_pos (Shell.PairWord.rate_pos a.pos _)
  obtain ⟨G,hG,hg⟩ := fine_growth k hp
  refine ⟨η,Shell.pairCost a.size G,hp,Shell.pairCost_nonneg a.nonneg hG.le,?_⟩
  intro N T _ _ m U hu d x
  have hz (i : Source N T k) (hi : pairRoot N T k i = x) :
      finePos N T k i = Flat.position x := congrArg Flat.position hi
  have hw := Shell.weighted_source (ha N T m U hu) a.nonneg a.pos.le hz
    (hg N T) hG.le (by unfold η; linarith) d
  exact ⟨(Shell.source_bound _ _ _ _ hp.le _ _).trans hw,
    fun R => (Shell.source_tail _ _ _ _ hp.le R _ _).trans
      (mul_le_mul_of_nonneg_right hw (exp_pos _).le)⟩

end KS.Tile.ShellChart
