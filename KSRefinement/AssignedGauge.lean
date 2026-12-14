import KSRefinement.AssignedBounds

/-!
# Gauge invariance of the rooted quadratic density
-/

noncomputable section
namespace KS.Axial
open Wilson Hamiltonian
open scoped RealInnerProductSpace

theorem logQ_re (q : SU2) : (logQ q).re = 0 := by
  have h := congrArg (fun z : Q => z.re) (logQ_skew q)
  simp only [Quaternion.star_re,Quaternion.neg_re] at h
  linarith

theorem component_pair (p q : SU2) :
    (∑ i, component i p * component i q) = 4 * ⟪logQ p,logQ q⟫ := by
  simp [Fin.sum_univ_three,component,axisQ,Quaternion.inner_def,Quaternion.mul_re,logQ_re]
  ring

theorem component_sq (p : SU2) :
    (∑ i, component i p ^ 2) = 4 * ‖logQ p‖^2 := by
  simp only [sq,component_pair,real_inner_self_eq_norm_sq]

theorem adj_pair (g : SU2) (p q : Q) : ⟪adj g p,adj g q⟫ = ⟪p,q⟫ := by
  have he : adj g p + adj g q = adj g (p+q) := by rw [adj,adj,adj,mul_add,add_mul]
  have h := norm_add_sq_real (adj g p) (adj g q)
  rw [he,adj_norm,adj_norm,adj_norm,norm_add_sq_real] at h
  linarith

end KS.Axial

namespace KS.SlabTime
open Finset Axial
open Cover (Site Edge)
open scoped RealInnerProductSpace

variable {N : ℕ} {c : ℝ}

theorem color_sum (hc : Short c) (hN : 0 < N) (z : Site) (U : Links) :
    HasSum (fun p : Edge × Edge => rooted N c 0 p.1 p.2 * (4 * ⟪χ z U p.1,χ z U p.2⟫))
      (colorPower N c z U) := by
  have h := hasSum_sum (s := univ) (fun i _ =>
    assigned_sum hc hN (Cover.tempered_of_bounded (coordinates_bounded z U i)))
  refine h.congr_fun fun p => ?_
  rw [← mul_sum]
  exact congrArg (_ * ·) (component_pair _ _).symm

theorem colorPower_gauge (hc : Short c) (hN : 0 < N) (z : Site) (g : Frame) (U : Links) :
    colorPower N c z (gauge g U) = colorPower N c z U := by
  refine HasSum.unique (color_sum hc hN z (gauge g U))
    ((color_sum hc hN z U).congr_fun fun p => ?_)
  rw [χ_gauge,χ_gauge,adj_pair]

end KS.SlabTime
