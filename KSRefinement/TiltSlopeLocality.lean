import KSRefinement.TiltFirstZero
import KSRefinement.BoxComparison

/-!
# Locality of the first fluctuation derivative

Compare the derivative at a single fine axis across tori by summing
the paired scalar terms. Use the canonical copy of the axis, even
for the last coefficient of the potential.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)

open Box Real

def axisSlope (m j : ℕ) (U : SpaceTime N T) (i : Source N T k) :=
  Shell.partialD i (Q.tilt m U j) 0

theorem axisSlope_zero (hc : ColorInvariant S.μ (A.atRatio m)) (hu : lift U = 1)
    (j : ℕ) (i : Source N T k) : Q.axisSlope m j U i = 0 := by
  rw [axisSlope,Shell.partialD,Q.tilt_first_zero hc hu]
  rfl

theorem axis_slope_locality (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s : ℝ, 0 < s ∧ ∃ a : KernelCost,
    ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m j,
    ∀ (U : SpaceTime N T) (W : SpaceTime M P),
    Axial.Regular s (lift U) → Axial.Regular s (lift W) →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ), 0 ≤ R → Box.Fits N T R → Box.Fits M P R →
    Agrees z y R (lift U) (lift W) → ∀ i, pairRoot N T k i = z →
      |Q.axisSlope m j U i - Q.axisSlope m j W (copyAxis k z y i)| ≤ a.size * exp (-a.rate*R) := by
  obtain ⟨s,η,C,hs,hη,hc,h⟩ := Q.term_transfer hA ha
  obtain ⟨a,ha'⟩ := Q.root_control hA ha 1
  let θ := min (sumRate 1 a.rate / 2) (η/2^1/3)
  have ht : 0 < θ := lt_min (half_pos (sumRate_pos 1 a.pos)) (by positivity)
  have hl : 2*θ ≤ sumRate 1 a.rate := by
    linarith [show θ ≤ sumRate 1 a.rate/2 from min_le_left ..]
  have hu : 3*θ ≤ η/2^1 := by linarith [show θ ≤ η/2^1/3 from min_le_right ..]
  obtain ⟨G,hg,hg'⟩ := tilt_growth k ht
  refine ⟨min s (Q.P.σ/2),lt_min hs (half_pos Q.P.small),
    ⟨θ/3,compareCost a 1 C G,by positivity,compareCost_nonneg _ _ hc hg.le⟩,?_⟩
  intro N T M P _ _ _ _ m j U W hU hW z y R hR hz hy he i hi
  have hU' : Q.near U := hU.weaken (min_le_right ..)
  have hW' : Q.near W := hW.weaken (min_le_right ..)
  have hr : 0 ≤ R/3 := by positivity
  have hr' : R/3 ≤ R := by linarith
  have h₄ : 2*(R/3) ≤ R := by linarith
  let b := alignment k z y hr (hz.lower h₄) (hy.lower h₄)
  have hm (r : LocalRoot k z (R/3)) : ScalarMatch b.rel (C * exp (-η*(R/3)))
      (Q.term m U j r.val) (Q.term m W j (b.roots r).val) := by
    intro v w hw
    have hdist : dist (Flat.position z) (tiltPos N T k r.val) ≤ 2*(R/3) := r.property
    have hh : Matches z y R v w := fun l hl => (paired_eq hr (hz.lower h₄) (hy.lower h₄)
      hr' hy hw l hl).symm
    refine (h N T M P m U W (hU.weaken (min_le_left ..)) (hW.weaken (min_le_left ..))
      z y R hz hy he v w hh j r.val (hdist.trans h₄)).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (by linarith) (neg_nonpos.mpr hη.le))) hc
  have hp : b.rel i (copyAxis k z y i) := by
    apply (alignment_rel k z y hr (hz.lower h₄) (hy.lower h₄) _ _).mpr
    refine ⟨?_,rfl⟩
    change dist (Flat.position z) (Flat.position (pairRoot N T k i)) ≤ _
    rw [hi,dist_self]
    exact hr
  rw [axisSlope,axisSlope,← coordinate_one,← coordinate_one,
    Q.tilt_eq (Q.regular hU'),Q.tilt_eq (Q.regular hW')]
  simp only [show -(θ/3)*R = -θ*(R/3) by ring]
  exact coordinate_root_compare ht.le hl hc hr (hg' N T) (hg' M P) (ha' N T m j U hU')
    (ha' M P m j W hW') b.roots hu hm b.within _ _ _ _ (by decide) le_rfl (fun _ => hp)

end KS.Tile.ShellChart
