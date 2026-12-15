import KSRefinement.QuadraticInteraction

/-!
# Cancellation of the classical site derivatives

At a stationary point of the total constrained energy the normal
projection vanishes. The sum of the first variations of all the
planted site energies therefore vanishes in every direction.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Decay Smooth Filter Topology Finset
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A B : Interaction S} {k m N T : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {g : Frame} (Q : ShellChart A k)

def siteEnergy (m : ℕ) (U : SpaceTime N T) (z : Point (N*2^k) (T*2^k))
    (x : Source N T k → ℝ) :=
  scaledRoot S.μ 0 (A.atRatio m) (site z) (planted k (readB U) Q.d x)

def siteSlope (m : ℕ) (U : SpaceTime N T) (v : Source N T k → ℝ)
    (z : Point (N*2^k) (T*2^k)) :=
  fderiv ℝ (Q.siteEnergy m U z) (Q.center m U) v

theorem site_bound (hA : A.Regular) (ha : Q.R.Adequate) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ z x, Q.Inside m U x → AtBound n (Q.siteEnergy m U z) x C := by
  obtain ⟨D,_,hd⟩ := Q.solution_bound ha n
  obtain ⟨_,ha',hu⟩ := controlled n
  obtain ⟨C,hc,h⟩ := root_derivatives S.positive n (zero_le_one.trans ha')
  obtain ⟨M,hm,hv⟩ := A.initial hA
  refine ⟨AtBound.compCost n (M*C) D,AtBound.compCost_nonneg n (mul_nonneg hm.le hc) D,?_⟩
  intro N T _ _ m U hU z x hx
  have hh := h (hu N T k (lift U)) (hv m) (t := 0) (by simp) (site z)
  have hf : AtBound n (clippedRoot N T k S.μ 0 (A.atRatio m) (lift U) z) (Q.solution U x) (M*C) :=
    ⟨hh.amplitude,hh.smooth.contDiffAt,fun l hl => by
      simpa only [one_pow,mul_one] using hh.estimate l hl (Q.solution U x)⟩
  apply (hf.comp (hd N T m U hU x hx)).congr
  filter_upwards [Q.inside_nhds hx] with w hw
  rw [siteEnergy,Q.planted_clipped hU hw]
  rfl

theorem site_diff (hA : A.Regular) (ha : Q.R.Adequate) (hu : Q.near U) (m : ℕ) (z) :
    DifferentiableAt ℝ (Q.siteEnergy m U z) (Q.center m U) := by
  obtain ⟨_,_,h⟩ := Q.site_bound hA ha 1
  exact (h N T m U hu z _ (Q.center_inside m U)).smooth.differentiableAt (by simp)

theorem sum_slope (hA : A.Regular) (ha : Q.R.Adequate) (hu : Q.near U)
    (m : ℕ) (v : Source N T k → ℝ) : ∑ z, Q.siteSlope m U v z = 0 := by
  let L := baseMatrix N T k (coarseField (readB U))
  have hv := (Q.center_control hu m).1
  have he : Q.energy m U = fun x => (∑ z, Q.siteEnergy m U z x) + normalEnergy L x := rfl
  have hs := HasFDerivAt.sum (u := univ) (fun z _ =>
    (Q.site_diff hA ha hu m z).hasFDerivAt)
  have hn := ((normalEnergy_smooth L 1).differentiable (by simp) (Q.center m U)).hasFDerivAt
  have hh : fderiv ℝ (Q.energy m U) (Q.center m U) v = 0 := by
    rw [fderiv_grad,hv.minimum.stationary,dotProduct_zero]
  rw [he,(hs.add hn).fderiv,ContinuousLinearMap.add_apply,normalEnergy_gradient,
    normalPair_apply] at hh
  have hk : flatProjection L *ᵥ Q.center m U = 0 := hv.kernel
  rw [hk,zero_dotProduct,add_zero,ContinuousLinearMap.sum_apply] at hh
  exact hh

end KS.Tile.ShellChart
