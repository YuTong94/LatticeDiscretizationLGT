import KSRefinement.ConstrainedTransfer

/-!
# Recovering a displacement from the constrained gradient

Differentiating the exact Morse energy identity gives two factors,
the transpose of the coordinate Jacobian and the positive square root.
The previously verified inverse rows of the factors work on the same
weighted interior norm, even for arbitrary fine periods.
-/
noncomputable section
namespace KS.Flat
open Decay Filter Topology
open scoped Classical Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {x v : I → ℝ}
  {f : (I → ℝ) → ℝ} {d : MorseParameters}

theorem jacobian_rate {J : Type} [Fintype J] {F : (I → ℝ) → J → ℝ}
    (h : DifferentiableAt ℝ F v) :
    HasFDerivAt F (Matrix.toLin' (jacobian F v)).toContinuousLinearMap v := by
  apply h.hasFDerivAt.congr_fderiv
  ext u i
  exact congrFun (jacobian_apply F v u) i |>.symm

theorem normal_identity :
    (fun w : I → ℝ => mass w / 2) = normalEnergy (1 : Matrix I I ℝ) := by
  funext w
  simp [normalEnergy,flatProjection]

theorem grad_mass (w : I → ℝ) : gradVec (fun u => mass u / 2) w = w := by
  rw [normal_identity,gradVec_normal (L := (1 : Matrix I I ℝ)) (by simp [normal])]
  simp [flatProjection]

variable [PseudoMetricSpace I]

theorem MorseCoordinates.gradient (h : MorseCoordinates d f x)
    (hv : ‖v‖ < d.domain) (hf : DifferentiableAt ℝ f (x+v)) :
    gradVec f (x+v) = (jacobian (morseMap f x) v)ᵀ *ᵥ morseMap f x v := by
  have h₁ : (fun u => f (x+u)-f x) =ᶠ[𝓝 v] (fun w => mass w/2) ∘ morseMap f x := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hv)] with u hu
    exact h.energy _ (le_of_lt hu)
  have h₂ : gradVec (fun u => f (x+u)-f x) v = gradVec f (x+v) := by
    have ha : HasFDerivAt (fun u => x+u) (ContinuousLinearMap.id ℝ (I → ℝ)) v :=
      (hasFDerivAt_id (𝕜 := ℝ) v).const_add x
    have ht := ((hf.hasFDerivAt.comp v ha).sub_const (f x)).fderiv
    funext i
    rw [gradVec]
    exact DFunLike.congr_fun ht (unit i)
  have hm : DifferentiableAt ℝ (fun w : I → ℝ => mass w / 2) (morseMap f x v) := by
    rw [normal_identity]
    exact (normalEnergy_smooth _ 1).differentiable (by simp) _
  have hj := (h.smooth v hv.le 1).differentiableAt (by simp)
  rw [← h₂,show gradVec (fun u => f (x+u)-f x) v =
    gradVec ((fun w => mass w/2) ∘ morseMap f x) v by
      funext i
      exact DFunLike.congr_fun (h₁.fderiv_eq (𝕜 := ℝ)) (unit i),
    gradVec_comp hm (jacobian_rate hj),grad_mass]

end KS.Flat

namespace KS.Tile.ShellChart
open Flat Decay Block Grid
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U : SpaceTime N T} {x : Source N T k → ℝ} {z : Center N T} {R η L : ℝ}
  (Q : ShellChart A k)

theorem displacement_from_gradient (hu : Q.near U) (hx : Q.Inside m U x)
    (he : 0 ≤ η) (ht : η ≤ Q.d.ρ) (hl : 0 ≤ L)
    (h : InteriorError (finePos N T k) z R η L (gradVec (Q.energy m U) x)) :
    InteriorError (finePos N T k) z R η (Q.d.inverse*(2*Q.d.inverse*L))
      (x - Q.center m U) := by
  letI := fineMetric N T k
  let v := x - Q.center m U
  let S := morseRoot (Q.energy m U) (Q.center m U) v
  let J := jacobian (morseMap (Q.energy m U) (Q.center m U)) v
  have hv : ‖v‖ < Q.d.domain := lt_trans hx Q.domain_lt
  obtain ⟨ha,hb⟩ := Q.center_control hu m
  have hf : DifferentiableAt ℝ (Q.energy m U) (Q.center m U+v) := by
    rw [show Q.center m U + v = x from add_sub_cancel ..]
    exact (ha.smooth _ (Q.inside_norm hu hx) 1).differentiableAt (by simp)
  have hg := (hb.coordinates (d := Q.d)).gradient hv hf
  rw [show Q.center m U + v = x from add_sub_cancel ..] at hg
  have hu' := hv.le.trans Q.d.window.inside.le
  have hr : ExpRows (finePos N T k) (finePos N T k) Q.d.ρ Q.d.inverse S⁻¹ :=
    hb.root_inverse hu'
  have hs : IsUnit S.det := isUnit_iff_ne_zero.mpr (hb.roots _ hu').pos.det_pos.ne'
  obtain ⟨hj,_,_,hj'⟩ := hb.inverse_rows Q.d.window hv.le
  have hJ : ExpRows (finePos N T k) (finePos N T k) Q.d.ρ (2*Q.d.inverse) (J⁻¹)ᵀ := hj'
  rw [hg] at h
  change InteriorError _ _ _ _ _ (Jᵀ *ᵥ (S *ᵥ v)) at h
  have hd := Q.d.inverse_pos
  have h₁ := (h.mulVec hJ he ht hl).mulVec hr he ht (by positivity)
  have heq : (J⁻¹)ᵀ * Jᵀ = 1 := by
    rw [← Matrix.transpose_mul,show J*J⁻¹ = 1 from hj,Matrix.transpose_one]
  rw [Matrix.mulVec_mulVec (S *ᵥ v),heq,Matrix.one_mulVec,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hs,Matrix.one_mulVec] at h₁
  exact h₁

end KS.Tile.ShellChart
