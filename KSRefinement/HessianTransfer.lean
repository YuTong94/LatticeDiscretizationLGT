import KSRefinement.DerivativeTransfer

/-!
# Hessian comparison on a common inner patch

The perturbing directions are copied between the two lattices.
The change in the arguments remains fixed in the interior norm.
One margin is reserved for this interpolation and one for the
later comparison of the Morse Jacobians.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Grid Axial Decay Real Trial Block Box Smooth Set
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T M P k m : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P] {U : SpaceTime N T} {W : SpaceTime M P}
  {z : Point N T} {y : Point M P} {R η L D t : ℝ}
  {x u : Source N T k → ℝ} {w : Source M P k → ℝ} (Q : ShellChart A k)

def bufferRadius := (Q.domainRadius+Q.innerRadius)/2
def marginSize := (Q.domainRadius-Q.innerRadius)/2

theorem marginSize_pos : 0 < Q.marginSize := half_pos (sub_pos.mpr Q.inner_lt)

theorem buffer_lt : Q.bufferRadius < Q.domainRadius := by
  unfold bufferRadius
  linarith [Q.inner_lt]

theorem add_small (hu : ‖u‖ ≤ 1) (ht : t ∈ Icc 0 Q.marginSize) :
    ‖t • u‖ ≤ Q.marginSize := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right ht.1 hu).trans ht.2

theorem perturb_inner (hx : ‖x‖ < Q.innerRadius) (hu : ‖u‖ ≤ 1)
    (ht : t ∈ Icc 0 Q.marginSize) : ‖x+t • u‖ < Q.bufferRadius := by
  refine (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le hx (Q.add_small hu ht)).trans_eq ?_)
  unfold bufferRadius marginSize
  ring

theorem perturb_buffer (hx : ‖x-Q.center m U‖ < Q.bufferRadius) (hu : ‖u‖ ≤ 1)
    (ht : t ∈ Icc 0 Q.marginSize) : Q.Inside m U (x+t • u) := by
  rw [Inside,add_sub_right_comm]
  refine (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le hx (Q.add_small hu ht)).trans_eq ?_)
  unfold bufferRadius marginSize
  ring

theorem gradient_slope (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ x, Q.Inside m U x →
        SlopeAt (gradVec (Q.energy m U)) (hessian (Q.energy m U)) x D := by
  obtain ⟨a,h⟩ := Q.energy_jet hA ha 1
  obtain ⟨V,hV⟩ := cell_profile k
  have := a.mass_nonneg V
  refine ⟨2^(1:ℕ)*a.mass V*1,by positivity,?_⟩
  intro N T _ _ m U hu x hx
  have hs := (Q.center_control hu m).1.smooth _ (Q.inside_norm hu hx) 2
  exact ⟨gradVec_derivative (by simpa using hs),
    fun u he => (h N T m U hu x hx).mulVec (AtBound.const he) (hV N T).1⟩

def HessianComparison (η L D : ℝ) :=
  ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m : ℕ,
    ∀ (U : SpaceTime N T) (W : SpaceTime M P), Q.near U → Q.near W →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ) (hz : Box.Fits N T R) (hy : Box.Fits M P R),
    Agrees z y R (lift U) (lift W) →
    ∀ (x : Source N T k → ℝ) (w : Source M P k → ℝ),
    ‖x-Q.center m U‖ < Q.bufferRadius → ‖w-Q.center m W‖ < Q.bufferRadius →
    let F := fineMap k z y hz hy
    InteriorError (finePos N T k) (Flat.position z) R η L (x - F.mat *ᵥ w) →
    Transfers (finePos N T k) (Flat.position z) R (η/2) D F.mat F.mat
      (hessian (Q.energy m U) x) (hessian (Q.energy m W) w)

theorem hessian_transfer (hA : A.Regular) (ha : Q.R.Adequate) (H : HardControl Q.R)
    (hη : 0 ≤ η) (ht : η ≤ H.rate) (hμ : η ≤ S.μ/12) (hL : 0 ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ Q.HessianComparison η L D := by
  obtain ⟨C,hc,h⟩ := Q.gradient_transfer hA H hη ht hμ hL
  obtain ⟨D,hd,hg⟩ := Q.gradient_slope hA ha
  refine ⟨slopeCost Q.marginSize C (D+D),slope_nonneg Q.marginSize_pos hc (add_nonneg hd hd),?_⟩
  intro N T M P _ _ _ _ m U W hu hw z y R hz hy he x w hx hw' F hi
  apply F.derivative hη Q.marginSize_pos hd hd
    (fun u h₁ _ h₂ => hg N T m U hu _ (Q.perturb_buffer hx h₁ h₂))
    (fun u h₁ _ h₂ => hg M P m W hw _ (Q.perturb_buffer hw' h₁ h₂))
  intro v hv t ht
  exact h N T M P m U W hu hw z y R hz hy he _ _
    (Q.perturb_buffer hx ((F.mul_norm v).trans hv) ht) (Q.perturb_buffer hw' hv ht)
    (by rw [F.matched_sub]; exact hi)

end KS.Tile.ShellChart
