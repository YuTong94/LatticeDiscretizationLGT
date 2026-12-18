import KSRefinement.ContinuedSystem

/-!
# Holomorphic dependence of all blocks
-/

noncomputable section
namespace KS.Strip
open Fiber Finset Real Metric
open scoped ComplexConjugate

variable {N : ℕ} {θ : Momentum} {z : Point} {c : ℝ}

theorem average_holo (z : Point) (x : Links N) :
    DifferentiableAt ℂ (fun u => average N u x) z := by
  apply (differentiableAt_piLp 2).mpr
  intro i
  simp only [average_apply]
  exact DifferentiableAt.fun_sum fun m _ => (link_holo false m i z).mul (differentiableAt_const _)

theorem inject_holo (z : Point) (N : ℕ) (v : Vector) :
    DifferentiableAt ℂ (fun u => inject N u v) z := by
  apply (differentiableAt_piLp 2).mpr
  rintro ⟨m,i⟩
  exact (link_holo true m i z).mul (differentiableAt_const _)

theorem flux_holo (z : Point) (x : Links N) (m : Alias N) :
    DifferentiableAt ℂ (fun u => flux N u x m) z := by
  simp only [flux_apply]
  exact DifferentiableAt.fun_sum fun i _ => (diff_holo true m i z).mul (differentiableAt_const _)

theorem row_holo (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (h : z ∈ ball (center θ) (radius c))
    (x : Links N) : DifferentiableAt ℂ (fun u => row N u x) z := by
  simp only [row_apply]
  exact ((gram_holo N z).inv (gram_ne hN hθ (radius_gram h))).mul
    (DifferentiableAt.fun_sum (fun m _ => (vertex_holo m z).mul (flux_holo z x m)))

theorem correction_holo (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (h : z ∈ ball (center θ) (radius c))
    (x : Links N) : DifferentiableAt ℂ (fun u => column N u (row N u x)) z := by
  apply (differentiableAt_piLp 2).mpr
  rintro ⟨m,i⟩
  exact (diff_holo false m i z).mul ((vertex_holo m z).mul (row_holo hN hθ h x))

theorem face_holo (hN : 0 < N) (h : z ∈ ball (center θ) (radius c)) (x : Links N)
    (m : Alias N) (i j : Dir) : DifferentiableAt ℂ
      (fun u => faceMap (weight c u) (rotate (diff false u) x) (m,i,j)) z := by
  simp only [faceMap_apply,rotate_apply,div_eq_mul_inv]
  exact (weight_holo hN h _).mul ((((diff_holo false m i z).mul (differentiableAt_const _)).sub
    ((diff_holo false m j z).mul (differentiableAt_const _))).mul (differentiableAt_const _))

theorem elastic_holo (hN : 0 < N) (h : z ∈ ball (center θ) (radius c)) (x : Links N) :
    DifferentiableAt ℂ (fun u => elastic N c u x) z := by
  apply (differentiableAt_piLp 2).mpr
  rintro ⟨m,i⟩
  simp only [elastic,fromFaces,ContinuousLinearMap.comp_apply,reverse_apply,div_eq_mul_inv]
  exact DifferentiableAt.fun_sum fun j _ => ((diff_holo true m j z).mul
    ((face_holo hN h x m j i).sub (face_holo hN h x m i j))).mul (differentiableAt_const _)

theorem elliptic_holo (hN : 0 < N) (h : z ∈ ball (center θ) (radius c)) (x : Links N) :
    DifferentiableAt ℂ (fun u => elliptic N c u x) z := by
  simp only [elliptic_apply]
  refine (elastic_holo hN h x).add ((differentiableAt_piLp 2).mpr ?_)
  rintro ⟨m,i⟩
  exact (diff_holo false m i z).mul (flux_holo z x m)

theorem system_holo (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (h : z ∈ ball (center θ) (radius c)) :
    DifferentiableAt ℂ (system N c) z := by
  apply Disk.operator
  intro p
  simp only [system_apply]
  exact (((elliptic_holo hN h p.1).sub (correction_holo hN hθ h p.1)).add
    (inject_holo z N p.2)).prodMk (average_holo z p.1)

end KS.Strip
