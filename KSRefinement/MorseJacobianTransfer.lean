import KSRefinement.BackwardTransfer

/-!
# The two coordinate Jacobians on a common box

A second directional interpolation gives transfer of the derivative of
the forward map. In the factorization into the root and the near-identity
remainder, the latter can then be recovered using the first root inverse.
-/
noncomputable section
namespace KS
open Flat Grid Axial Decay Real Trial Block Smooth Finset
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

namespace Decay

variable {I J Z : Type} [Fintype I] [Fintype J] [DecidableEq I] [PseudoMetricSpace Z]
    {p : I → Z} {z : Z} {R η θ D C U V : ℝ}
    {P : Matrix I J ℝ} {S A : Matrix I I ℝ} {T B : Matrix J J ℝ}

theorem Transfers.factor (h : Transfers p z R η D P P (S*A) (T*B))
    (hs : Transfers p z R η C P P S T) (hi : S⁻¹*S = 1)
    (hr : ExpRows p p θ U S⁻¹) (hb : ∀ i, ∑ j, |B i j| ≤ V)
    (he : 0 ≤ η) (ht : η ≤ θ) (hd : 0 ≤ D) (hc : 0 ≤ C) (hv : 0 ≤ V) :
    Transfers p z R η (U*(D+C*V)) P P A B := by
  have hh := (InteriorRows.add h (InteriorRows.neg (InteriorRows.right hs hb hv))).left
    hr he ht (by positivity)
  have hx : defect P P (S*A) (T*B) + -(defect P P S T * B) = S * defect P P A B := by
    rw [defect,defect,defect,Matrix.sub_mul,Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  rwa [hx,← Matrix.mul_assoc,hi,Matrix.one_mul] at hh

end Decay

namespace Tile.ShellChart
open Box

variable {S : Schedule} {A : Interaction S} {N T M P k m : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P] {U : SpaceTime N T} {W : SpaceTime M P}
  {z : Point N T} {y : Point M P} {R η L C D : ℝ}
  {v : Source N T k → ℝ} {w : Source M P k → ℝ} (Q : ShellChart A k)

def JacobianComparison (s η L D : ℝ) :=
  ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m : ℕ,
    ∀ (U : SpaceTime N T) (W : SpaceTime M P),
    Axial.Regular s (lift U) → Axial.Regular s (lift W) →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ) (hz : Box.Fits N T R) (hy : Box.Fits M P R),
    Agrees z y R (lift U) (lift W) →
    ∀ (v : Source N T k → ℝ) (w : Source M P k → ℝ),
    ‖v‖ < Q.innerRadius → ‖w‖ < Q.innerRadius →
    let F := fineMap k z y hz hy
    InteriorError (finePos N T k) (Flat.position z) R η L (v-F.mat *ᵥ w) →
    Transfers (finePos N T k) (Flat.position z) R (η/2/2) D F.mat F.mat
      (jacobian (Q.forward m U) v) (jacobian (Q.forward m W) w)

theorem jacobian_transfer (hA : A.Regular) (ha : Q.R.Adequate) (B : Q.ComparisonScale)
    (hη : 0 ≤ η) (ht : η ≤ B.rate) (hl : 0 ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ Q.JacobianComparison B.radius η L D := by
  obtain ⟨C,hc,h⟩ := Q.forward_transfer hA ha B hη ht hl
  obtain ⟨D,hd,hg⟩ := Q.forward_bound hA ha 2
  refine ⟨slopeCost Q.marginSize C (D+D),slope_nonneg Q.marginSize_pos hc (add_nonneg hd hd),?_⟩
  intro N T M P _ _ _ _ m U W hu hw z y R hz hy he v w hv hw' F hi
  apply F.derivative (div_nonneg hη zero_le_two) Q.marginSize_pos hd hd
    (fun u h₁ _ h₂ => SlopeAt.of_bound (hg N T m U (hu.weaken B.near) _
      ((Q.perturb_inner hv h₁ h₂).trans Q.buffer_lt)))
    (fun u h₁ _ h₂ => SlopeAt.of_bound (hg M P m W (hw.weaken B.near) _
      ((Q.perturb_inner hw' h₁ h₂).trans Q.buffer_lt)))
  intro u hu' t ht
  exact h N T M P m U W hu hw z y R hz hy he _ _
    (Q.perturb_inner hv ((F.mul_norm u).trans hu') ht) (Q.perturb_inner hw' hu' ht)
    (by rw [F.matched_sub]; exact hi)

theorem remainder_transfer {F : Matrix (Source N T k) (Source M P k) ℝ}
    (hu : Q.near U) (hw : Q.near W) (hv : ‖v‖ < Q.innerRadius) (hw' : ‖w‖ < Q.innerRadius)
    (he : 0 ≤ η) (ht : η ≤ Q.d.η) (hd : 0 ≤ D) (hc : 0 ≤ C)
    (hj : Transfers (finePos N T k) (Flat.position z) R η D F F
      (jacobian (Q.forward m U) v) (jacobian (Q.forward m W) w))
    (hs : Transfers (finePos N T k) (Flat.position z) R η C F F
      (Q.root m U v) (Q.root m W w)) :
    Transfers (finePos N T k) (Flat.position z) R η (Q.d.inverse*(D+C*(1+1/2))) F F
      (Q.remainder m U v) (Q.remainder m W w) := by
  letI := fineMetric N T k
  letI := fineMetric M P k
  have hx := (Q.center_control hu m).2.roots v
    (((hv.trans Q.inner_lt).trans Q.domain_lt).le.trans Q.d.window.inside.le)
  have hy := ((Q.center_control hw m).2.bracket Q.d.window
    ((hw'.trans Q.inner_lt).trans Q.domain_lt).le).1
  have hr : ExpRows (finePos M P k) (finePos M P k) Q.d.ρ (1+1/2) (Q.remainder m W w) :=
    (ExpRows.one _ _).add hy
  rw [(Q.factor hu hv m).eq_of_nhds,(Q.factor hw hw' m).eq_of_nhds] at hj
  exact hj.factor hs (posDef_inverse hx.pos).2 (θ := Q.d.η) hx.inverse
    (hr.plain Q.d.decay.le) he ht hd hc (by norm_num)

end Tile.ShellChart
end KS
