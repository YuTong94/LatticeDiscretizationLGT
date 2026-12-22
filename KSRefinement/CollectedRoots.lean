import KSRefinement.ShellAlignment

/-!
# Comparing the uncontracted terms at a prescribed coarse site

The constant coefficient includes the diagonal Gram logarithm. The
other rooted terms coincide pointwise with the original shell terms
at zero. All multiplicities depend only on the fixed group length.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Trial Block Grid Decay Finset Real
open scoped Classical
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {k m N T M P : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {U : SpaceTime N T} {V : SpaceTime M P} (Q : ShellChart A k)
  {z : Point N T} {y : Point M P} {R C G : ℝ}

def tiltRoot (N T k : ℕ) : TiltRoot N T k → Point N T :=
  Sum.elim (pairRoot N T k) (Sum.elim (fun i => pairRoot N T k (i,0)) (coarseRoot N T k))

theorem tiltRoot_pos (i : TiltRoot N T k) :
    Flat.position (tiltRoot N T k i) = tiltPos N T k i := by
  rcases i with i|i|i <;> rfl

def classicalTerm (m : ℕ) (U : SpaceTime N T) : TiltRoot N T k → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun z =>
    scaledRoot S.μ 0 (A.atRatio m) (site z) (Q.fieldAtMin m U))

def atOrigin (m : ℕ) (U : SpaceTime N T) (j : ℕ) :=
  collectAt (tiltRoot N T k) (fun r => Q.term m U j r 0)

theorem classical_eq (m : ℕ) (U : SpaceTime N T) (z : Point N T) :
    Q.classicalRoot m U z = collectAt (tiltRoot N T k) (Q.classicalTerm m U) z := by
  rw [collectAt,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [classicalTerm,Sum.elim_inl,Sum.elim_inr,ite_self,sum_const_zero,zero_add]
  rfl

theorem term_origin (hu : Q.near U) (m j : ℕ) (r : TiltRoot N T k) :
    Q.term m U j r 0 = Q.R.localTerm (readB U) Q.d (Q.energy m U) (Q.center m U)
      S.μ (A.atRatio m) j r (Q.center m U) := by
  change Q.R.localTerm (readB U) Q.d (Q.energy m U) (Q.center m U)
    S.μ (A.atRatio m) j r (Q.input m U 0) = _
  rw [Q.input_origin hu]

theorem atOrigin_eq (hu : Q.near U) (m j : ℕ) (z : Point N T) :
    Q.inheritedRoot m U j z + (if j = 0 then Q.jacobianRoot m U z else 0) =
      Q.atOrigin m U j z + (if j = 0 then gramRoot k U z else 0) := by
  rw [atOrigin,collectAt,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp_rw [Q.term_origin hu]
  by_cases hj : j = 0
  · simp only [tiltRoot,Radii.localTerm,Sum.elim_inl,Sum.elim_inr,hj,ite_true,sub_self,
      inheritedRoot,oldRoot,jacobianRoot,fieldAtMin,solution,collectAt]
    abel
  simp only [tiltRoot,Radii.localTerm,Sum.elim_inl,Sum.elim_inr,ite_eq_right hj,ite_self,
    sum_const_zero,zero_add,add_zero,inheritedRoot,oldRoot,fieldAtMin,collectAt]

theorem output_succ (hu : Q.near U) (m j : ℕ) (z : Point N T) :
    Q.outputRoot m U z (j+1) = ((2:ℝ)^k)⁻¹ ^ j *
      (Q.atOrigin m U j z + (if j = 0 then gramRoot k U z else 0) + Q.pairSource m U j z) := by
  rw [outputRoot,← Q.atOrigin_eq hu]
  by_cases hj : j = 0
  · simp [hj,fluctuation,pairSource,Shell.loopSource_zero]
  simp [hj,fluctuation,pairSource]

def Alignment.centered (b : Alignment k z y R) :=
  ∀ r, tiltRoot N T k r.val = z ↔ tiltRoot M P k (b.roots r).val = y

theorem collect_local (f : TiltRoot N T k → ℝ) (z : Point N T) (hr : 0 ≤ R) :
    collectAt (tiltRoot N T k) f z =
      ∑ r : LocalRoot k z R, if tiltRoot N T k r.val = z then f r.val else 0 := by
  refine Eq.trans ?_ (Shell.interior_eq (tiltPos N T k) (Flat.position z) (2*R)
    (fun r => if tiltRoot N T k r = z then f r else 0)).symm
  refine sum_congr rfl fun r _ => ?_
  by_cases h : tiltRoot N T k r = z
  · simp [← tiltRoot_pos,h,show 0 ≤ 2*R by positivity]
  simp [h]

theorem center_weight {θ : ℝ} (hg : GrowthAt (tiltPos N T k) θ G)
    (z : Point N T) (R : ℝ) :
    ∑ r : LocalRoot k z R, exp (-θ * dist (Flat.position z) (tiltPos N T k r.val)) ≤ G := by
  exact (sum_injection_le _ Subtype.val_injective
    (fun r => exp (-θ * dist (Flat.position z) (tiltPos N T k r))) (fun _ => (exp_pos _).le)).trans
    (hg _)

theorem collect_compare (b : Alignment k z y R) (hb : b.centered)
    (hr : 0 ≤ R) (hg : GrowthAt (tiltPos N T k) 1 G)
    (f : TiltRoot N T k → ℝ) (g : TiltRoot M P k → ℝ) (hc : 0 ≤ C)
    (he : ∀ r, tiltRoot N T k r.val = z → |f r.val - g (b.roots r).val| ≤ C) :
    |collectAt (tiltRoot N T k) f z - collectAt (tiltRoot M P k) g y| ≤ C*G := by
  rw [collect_local f z hr,collect_local g y hr,← b.roots.sum_comp
    (fun r => if tiltRoot M P k r.val = y then g r.val else 0),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (center_weight hg z R) hc))
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  by_cases h : tiltRoot N T k r.val = z
  · simp only [h,(hb r).mp h,ite_true,← tiltRoot_pos,dist_self,mul_zero,exp_zero,mul_one]
    exact he r h
  have h' := mt (hb r).mpr h
  simp only [ite_eq_right h,ite_eq_right h',sub_self,abs_zero]
  positivity

end KS.Tile.ShellChart
