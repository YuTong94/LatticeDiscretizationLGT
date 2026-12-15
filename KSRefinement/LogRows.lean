import KSRefinement.TraceLog
import KSRefinement.PositiveRoot

/-!
# Weighted row and column estimates for the two logarithms

The nonsymmetric case uses the small perturbation of identity. For
positive matrices we reuse the pencil bounds from the spectral estimate.
-/
noncomputable section
namespace KS.Decay
open Set Matrix Real

variable {X : Type} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
  {H B : Matrix X X ℝ} {η C D V g : ℝ}

structure LogBounds (η C D : ℝ) (H : Matrix X X ℝ) : Prop where
  rate : 0 ≤ η
  size : 0 ≤ C
  cost : 0 ≤ D
  regular : PencilRegular H
  rows : Rows η C (H-1)
  columns : Rows η C (H-1)ᵀ
  inverse : ∀ t ∈ Icc (0:ℝ) 1, Rows η D (unitPencil H t)⁻¹
  transpose : ∀ t ∈ Icc (0:ℝ) 1, Rows η D ((unitPencil H t)⁻¹)ᵀ

theorem LogBounds.log (h : LogBounds η C D H) :
    trace (matrixLog H) = Real.log H.det ∧ Rows η (C*D) (matrixLog H) ∧
      Rows η (C*D) (matrixLog H)ᵀ := by
  refine ⟨h.regular.trace_log,h.regular.rows (fun t ht =>
    h.rows.product (h.inverse t ht) h.rate h.size h.cost),?_⟩
  refine integrated_rows (fun t => (logKernel H t)ᵀ) (fun i j => h.regular.continuous j i) ?_
  intro t ht
  dsimp only
  rw [logKernel,Matrix.transpose_mul,mul_comm C D]
  exact (h.transpose t ht).product h.columns h.rate h.cost h.size

theorem small_log (he : 0 ≤ η) (h : Rows η (1/2) B) (ht : Rows η (1/2) Bᵀ) :
    LogBounds η (1/2) 2 (1+B) := by
  have hi {M : Matrix X X ℝ} (hr : Rows η (1/2) M) (t : ℝ) (hp : t ∈ Icc (0:ℝ) 1) :
      0 < (1+t • M).det ∧ Rows η 2 (1+t • M)⁻¹ := by
    have hx := (hr.scale hp.1).enlarge (show t*(1/2) ≤ 1/2 by linarith [hp.2])
    have hb : ExpRows (id : X → X) id η (1/2) (t • M) := hx
    have hm : Rows η (1/2) (1-(1+t • M)) := by
      rw [sub_add_eq_sub_sub,sub_self,zero_sub]
      intro i
      simpa only [Matrix.neg_apply,abs_neg] using hx i
    refine ⟨hb.det_pos he,?_⟩
    simpa only [show 1/(1-1/2) = (2:ℝ) by norm_num] using
      (hm.nearIdentity he (by norm_num)).2.2
  refine ⟨he,by norm_num,by norm_num,?_,by simpa using h,by simpa using ht,?_,?_⟩
  · intro t hp
    simpa only [unitPencil,add_sub_cancel_left] using (hi h t hp).1.ne'
  · intro t hp
    simpa only [unitPencil,add_sub_cancel_left] using (hi h t hp).2
  · intro t hp
    rw [Matrix.transpose_nonsing_inv,unitPencil,add_sub_cancel_left,
      Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_one]
    exact (hi ht t hp).2

theorem Functions.log_bounds (h : Functions η V g C H) (he : 0 ≤ η) (hg : 0 < g)
    (hv : 0 < V) (hc : 0 ≤ C) : LogBounds η (C+1) (pencilCost V g) H := by
  obtain ⟨S,_,U,d,hs,hss,_,_,_,_,hd,hu,hh,_⟩ := h.2.2.2
  have ht : Hᵀ = H := by rw [← hss,Matrix.transpose_mul,transpose_posDef hs]
  have hi {t : ℝ} (hp : t ∈ Icc (0:ℝ) 1) :
      (unitPencil H t).det ≠ 0 ∧ Rows η (pencilCost V g) (unitPencil H t)⁻¹ := by
    have hm := rep_pencil hu hh hd hp
    rw [unitPencil_eq,inv_eq_right_inv hm]
    refine ⟨?_,h.2.1.pencil hg hv hp hm⟩
    have hn := congrArg Matrix.det hm
    rw [det_mul,det_one] at hn
    exact left_ne_zero_of_mul_eq_one hn
  have hr := h.2.2.1.difference (rows_one (η := η))
  refine ⟨he,by positivity,zero_le_one.trans (le_max_left ..),
    fun _ hp => (hi hp).1,hr,?_,fun _ hp => (hi hp).2,?_⟩
  · rw [Matrix.transpose_sub,ht,Matrix.transpose_one]
    exact hr
  intro t hp
  rw [Matrix.transpose_nonsing_inv,unitPencil,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.transpose_sub,ht,Matrix.transpose_one]
  exact (hi hp).2

end KS.Decay
