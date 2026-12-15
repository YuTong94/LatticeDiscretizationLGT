import KSRefinement.SlopeTransfer

/-!
# Locality after collecting the classical variations

Only the fine-site summands occur in the redistribution. Embed them
in the same index set as the direct site contributions, giving zero
to the other two kinds of summands.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Decay Smooth Set Real Box
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A B : Interaction S} {k m N T M P : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {U : SpaceTime N T} {W : SpaceTime M P} {z : Point N T} {y : Point M P}
  {R η C D L : ℝ} (Q : ShellChart A k) (G : ShellChart B k)

def slopeTerm (m : ℕ) (U : SpaceTime N T) : TiltRoot N T k → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (G.siteSlope m U (Q.centerGap G m U)))

theorem compensation_eq (m : ℕ) (U : SpaceTime N T) (z : Point N T) :
    Q.compensation G m U z = (2:ℝ)^k * collectAt (tiltRoot N T k) (Q.slopeTerm G m U) z := by
  rw [collectAt,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [slopeTerm,Sum.elim_inl,Sum.elim_inr,ite_self,Finset.sum_const_zero,zero_add]
  rfl

theorem compensation_locality (hA : A.Regular) (ha : Q.R.Adequate) (hB : B.Regular)
    (hb : G.R.Adequate) :
    ∃ s : ℝ, 0 < s ∧ ∃ a : KernelCost,
    ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m,
    ∀ (U : SpaceTime N T) (W : SpaceTime M P),
    Axial.Regular s (lift U) → Axial.Regular s (lift W) →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ), 0 ≤ R → Box.Fits N T R → Box.Fits M P R →
    Agrees z y R (lift U) (lift W) →
      |Q.compensation G m U z - Q.compensation G m W y| ≤ a.size * exp (-a.rate*R) := by
  obtain ⟨s,η,C,hs,ht,hc,h⟩ := Q.slope_transfer G hA ha hB hb
  obtain ⟨E,he,hE⟩ := tilt_growth k zero_lt_one
  refine ⟨s,hs,⟨η,(2:ℝ)^k*(C*E),ht,by positivity⟩,?_⟩
  intro N T M P _ _ _ _ m U W hu hw z y R hr hz hy h₀
  have hz' := hz.lower (show 2*(R/2) ≤ R by linarith)
  have hy' := hy.lower (show 2*(R/2) ≤ R by linarith)
  have hf := alignment_centered k z y (div_nonneg hr zero_le_two) hz' hy'
  have hh (i : TiltRoot N T k) (hi : tiltRoot N T k i = z) :
      |Q.slopeTerm G m U i - Q.slopeTerm G m W (copyRoot k z y i)| ≤ C * exp (-η*R) := by
    rcases i with i|i|i
    · change |(0:ℝ)-0| ≤ _
      rw [sub_zero,abs_zero]
      positivity
    · change |(0:ℝ)-0| ≤ _
      rw [sub_zero,abs_zero]
      positivity
    exact h N T M P m U W hu hw z y R hr hz hy h₀ i hi
  have hd := collect_compare _ hf (div_nonneg hr zero_le_two) (hE N T)
    (Q.slopeTerm G m U) (Q.slopeTerm G m W)
    (mul_nonneg hc (exp_pos (-η*R)).le) (fun i hi => hh _ hi)
  change _ ≤ (2:ℝ)^k*(C*E)*exp (-η*R)
  rw [compensation_eq,compensation_eq,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^k),mul_assoc ((2:ℝ)^k),mul_right_comm C]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

end KS.Tile.ShellChart
