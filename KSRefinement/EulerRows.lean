import KSRefinement.EulerInverse

/-!
# Uniform exponential rows for the constrained linear solution
-/
noncomputable section
namespace KS.Flat
open Axial Block Decay
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule}


theorem gaussian_inverse (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ η M : ℝ, 0 < η ∧ 0 < M ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m : ℕ,
      let H := flatHessian (constraintMatrix N T k) (gaussianMatrix N T k (2^m) S.c)
      H⁻¹*H = 1 ∧ ExpRows (finePos N T k) (finePos N T k) η M H⁻¹ := by
  obtain ⟨_,_,_,_,d,θ,U,_,_,_,_,_,_,_,_,hd,_,hθ,hU,_,_,_,h⟩ := uniform_energy_bounds A hA k
  obtain ⟨b,hb,hb'⟩ := classical_gap S k
  obtain ⟨η,W,hη,_,hw,hf⟩ := fine_spectrum k hθ hU hb
  refine ⟨η,W/(b/2),hη,by positivity,?_⟩
  intro N T _ _ m
  let := fineMetric N T k
  have ht : |(0:ℝ)| ≤ 1 := by simp
  have hr := ((h N T 1 (fun _ _ _ _ => rfl) le_rfl hd.le identity_flat).2 m ht).reference_rows hd.le
  have hs := reference_symm N T k 1 A hA m ht
  have he : referenceHessian N T k 1 (freeEnergy A m 0 1) =
      flatHessian (constraintMatrix N T k) (gaussianMatrix N T k (2^m) S.c) := by
    rw [referenceHessian,baseMatrix,hardMatrix,constraint_jacobian,freeEnergy_one,
      (classical_hessian A hA N T k m).2.2]
  rw [he,mul_zero,add_zero] at hr
  rw [he] at hs
  have ht' := hf N T (flatHessian (constraintMatrix N T k) (gaussianMatrix N T k (2^m) S.c))
    (fun i j => congrFun (congrFun hs j) i) (hb' N T m) hr
  have h0 := (ht'.2.1 0 le_rfl).2
  rw [shift,zero_smul,add_zero,add_zero] at h0
  exact h0

structure EulerRows {I J Z : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [PseudoMetricSpace Z] (f : I → Z) (c : J → Z) (η C : ℝ)
    (L : Matrix J I ℝ) (H : Matrix I I ℝ) : Prop where
  right : L * normal L = 1
  inverse : (flatHessian L H)⁻¹ * flatHessian L H = 1
  block : ExpRows c f η C L
  adjoint : ExpRows f c η C Lᵀ
  energy : ExpRows f f η C H
  force : ExpRows f f η C (forceInverse L H)
  lift : ExpRows f c η C (blockInverse L H)

theorem uniform_euler_rows (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ η M : ℝ, 0 < η ∧ 0 < M ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m : ℕ,
      EulerRows (finePos N T k) (coarsePos N T) η M
        (constraintMatrix N T k) (gaussianMatrix N T k (2^m) S.c) := by
  obtain ⟨r,_,α,C,hr,_,hα,hα',hc,h⟩ := hard_chart k
  obtain ⟨s,L,hs,hl,hL⟩ := jacobian_rows k
  obtain ⟨H,_,hh,_,hH⟩ := free_rows A hA k
  obtain ⟨β,D,hβ,hd,hD⟩ := gaussian_inverse A hA k
  let η := min α (min (S.μ/12) β)
  let F := max C H
  let M := max (max L F) (max (D*F) (D*(F+F*F)*F))
  have he : 0 < η := by have := S.positive; unfold η; positivity
  have hf : 0 < F := lt_max_of_lt_left hc
  refine ⟨η,M,he,lt_max_of_lt_left (lt_max_of_lt_left hl),?_⟩
  intro N T _ _ m
  have h1 : η ≤ α := min_le_left ..
  have h2 : η ≤ S.μ/12 := (min_le_right ..).trans (min_le_left ..)
  have h3 : η ≤ β := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨hi,hi'⟩ := hD N T m
  have hb := (h N T 1 (fun _ _ _ _ => rfl) (identity_flat.weaken hr.le)).bound
  have ht := hb.right
  have hp := hb.projection
  have hk := hb.kernel
  have hn := hb.sectionRows
  have hr' := hL N T 1 (identity_flat.weaken hs.le) 0 (by simpa using hs.le)
  have ha := hr'.2.1
  have ha' := hr'.2.2
  have heq : hardMatrix N T k 1 0 = constraintMatrix N T k := constraint_jacobian ..
  rw [heq] at ht hp hk hn ha ha'
  have hu := (hH N T 1 m (by norm_num : |(0:ℝ)| ≤ 1) 0 0 (by norm_num) (by norm_num)).1
  rw [freeEnergy_one,(classical_hessian A hA N T k m).2.2] at hu
  have hf' : H ≤ F := le_max_right ..
  have hc' : C ≤ F := le_max_left ..
  have hm : L ≤ M := (le_max_left ..).trans (le_max_left ..)
  have hm' : F ≤ M := (le_max_right ..).trans (le_max_left ..)
  obtain ⟨ht',hw⟩ := euler_rows he.le hf.le ((hu.restrict h2).mono hf')
    ((hp.restrict h1).mono hc') ((hk.restrict h1).mono hc') ((hn.restrict h1).mono hc')
    (hi'.restrict h3)
  exact ⟨ht,hi,(ha.restrict (h1.trans hα')).mono hm,(ha'.restrict (h1.trans hα')).mono hm,
    (hu.restrict h2).mono (hf'.trans hm'),ht'.mono ((le_max_left ..).trans (le_max_right ..)),
    hw.mono ((le_max_right ..).trans (le_max_right ..))⟩

end KS.Flat
