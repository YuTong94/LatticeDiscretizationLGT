import KSRefinement.MatrixJet

/-!
# Exponential bounds for arbitrary finite orders of the inverse

The only inverse estimate required is the zero-order row bound at the
base point. The differentiated identity uses two products at each order.
-/
noncomputable section
namespace KS.Decay
open Smooth Finset Filter Topology
open scoped Matrix

variable {I J K Z E : Type} [PseudoMetricSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {n : ℕ}

theorem matDir_congr {M N : E → Matrix I J ℝ} (h : M =ᶠ[𝓝 x] N) (u : E) :
    matDir M u x = matDir N u x := by
  ext i j
  have he : (fun y => M y i j) =ᶠ[𝓝 x] (fun y => N y i j) :=
    h.mono fun _ hy => congrArg (fun L : Matrix I J ℝ => L i j) hy
  simp only [matDir,Matrix.of_apply,fixedDir,he.fderiv_eq]

theorem matDir_mul [Fintype J] {M : E → Matrix I J ℝ} {N : E → Matrix J K ℝ}
    (h : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x)
    (g : ∀ j k, DifferentiableAt ℝ (fun y => N y j k) x) (u : E) :
    matDir (fun y => M y * N y) u x = M x * matDir N u x + matDir M u x * N x := by
  ext i k
  have he := (HasFDerivAt.sum (u := univ) fun j _ =>
    (h i j).hasFDerivAt.mul (g j k).hasFDerivAt).fderiv
  simp only [matDir,Matrix.of_apply,fixedDir,Matrix.mul_apply,Matrix.add_apply,he,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

variable [Fintype I] [DecidableEq I] {M : E → Matrix I I ℝ}

theorem inv_smooth_entry (hs : ∀ i j, ContDiffAt ℝ n (fun y => M y i j) x)
    (hi : (M x).det ≠ 0) (i j : I) : ContDiffAt ℝ n (fun y => (M y)⁻¹ i j) x := by
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
  refine ((det_smooth hs).inv hi).mul (det_smooth fun k l => ?_)
  by_cases h : k = j
  · simp only [h,Matrix.updateRow_self]
    exact contDiffAt_const
  simp only [Matrix.updateRow_ne h]
  exact hs _ _

theorem matDir_inv (hs : ∀ i j, ContDiffAt ℝ (↑(1 : ℕ)) (fun y => M y i j) x)
    (hi : (M x).det ≠ 0) (u : E) :
    matDir (fun y => (M y)⁻¹) u x = -((M x)⁻¹ * matDir M u x * (M x)⁻¹) := by
  have he : (fun y => M y * (M y)⁻¹) =ᶠ[𝓝 x] (fun _ => (1 : Matrix I I ℝ)) := by
    filter_upwards [(det_smooth hs).continuousAt.eventually_ne hi] with y hy
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy)
  have h := matDir_congr he u
  rw [matDir_mul (fun i j => (hs i j).differentiableAt (by simp))
    (fun i j => (inv_smooth_entry hs hi i j).differentiableAt (by simp))] at h
  have h0 : matDir (fun _ : E => (1 : Matrix I I ℝ)) u x = 0 := by
    ext
    simp [matDir,fixedDir,fderiv_const]
  rw [h0] at h
  have hh := congrArg (fun U => (M x)⁻¹ * U) h
  simp only [Matrix.mul_add,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hi), Matrix.one_mul,Matrix.mul_zero] at hh
  exact eq_neg_of_add_eq_zero_left hh

def KernelCost.inverse (a b : KernelCost) (V : VolumeProfile) : ℕ → KernelCost
  | 0 => b
  | n+1 =>
    let d := a.inverse b V n
    b.add ((d.product a V n).product d V n)

variable {p : I → Z} {V : VolumeProfile} {a b : KernelCost}

theorem MatrixJet.inverse (h : MatrixJet n p p a M x) (hp : V.Controls p)
    (hi : (M x).det ≠ 0) (hb : ExpRows p p b.rate b.size (M x)⁻¹) :
    MatrixJet n p p (a.inverse b V n) (fun y => (M y)⁻¹) x := by
  have h0 (i j : I) : ‖(M x)⁻¹ i j‖ ≤ b.weight (p i) (p j) := by
    rw [Real.norm_eq_abs,KernelCost.weight,dist_comm]
    exact hb.decay _ _
  induction n with
  | zero =>
    intro i j
    refine AtBound.zero ?_ (h0 i j)
    simpa using inv_smooth_entry (fun i j => (h i j).smooth) hi i j
  | succ n ih =>
    have hg := ih (h.lower (Nat.le_succ n))
    rw [KernelCost.inverse]
    refine MatrixJet.succ (inv_smooth_entry (fun i j => (h i j).smooth) hi) h0 fun u hu => ?_
    refine ((hg.mul (h.dir hu) hp).mul hg hp).neg.congr ?_
    have hs := h.lower (show 1 ≤ n+1 by omega)
    have he : ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ (↑(1 : ℕ)) (fun z => M z i j) y :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        (hs i j).smooth.eventually (by simp)
    filter_upwards [he,(det_smooth (fun i j => (hs i j).smooth)).continuousAt.eventually_ne hi]
      with y hy hd
    exact matDir_inv hy hd u

end KS.Decay
