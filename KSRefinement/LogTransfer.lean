import KSRefinement.MatrixTransfer

/-!
# Comparing matrix logarithms on two finite lattices

The two resolvents multiply the transported discrepancy of the original
matrices. The numerator has no small-parameter singularity at zero.
-/
noncomputable section
namespace KS.Decay
open Matrix Finset Real MeasureTheory
open scoped Matrix

variable {I J Z : Type} [Fintype J] [PseudoMetricSpace Z]
  {p : I → Z} {z : Z} {R η θ C D U V E : ℝ}

theorem InteriorRows.integral (F : ℝ → Matrix I J ℝ)
    (hc : ∀ i j, ContinuousOn (fun t => F t i j) (Set.Icc 0 1))
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, InteriorRows p z R η C (F t)) :
    InteriorRows p z R η C (Matrix.of fun i j => ∫ t in (0:ℝ)..1, F t i j) := by
  intro i
  let f (j : J) (t : ℝ) := innerWeight z R η (p i) * |F t i j|
  have hf (j : J) (_ : j ∈ univ) : ContinuousOn (f j) (Set.uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (hc i j).abs
  rw [mul_sum]
  calc
    _ ≤ ∑ j, ∫ t in (0:ℝ)..1, f j t := by
      refine sum_le_sum fun j _ => ?_
      dsimp only [f,Matrix.of_apply]
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.abs_integral_le_integral_abs zero_le_one) (innerWeight_pos ..).le
    _ = ∫ t in (0:ℝ)..1, ∑ j, f j t :=
      (intervalIntegral.integral_finset_sum (f := f)
        (fun j hj => (hf j hj).intervalIntegrable)).symm
    _ ≤ ∫ _t in (0:ℝ)..1, C := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (continuousOn_finset_sum _ hf).intervalIntegrable intervalIntegrable_const ?_
      intro t ht
      simpa only [f,mul_sum] using hr t ht i
    _ = C := by simp

variable [Fintype I] [DecidableEq I] [DecidableEq J]
  {M : Matrix I I ℝ} {N : Matrix J J ℝ} {P : Matrix I J ℝ}

theorem logKernel_defect (h : PencilRegular M) (g : PencilRegular N) (P : Matrix I J ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    defect P P (logKernel M t) (logKernel N t) =
      (unitPencil M t)⁻¹ * defect P P M N * (unitPencil N t)⁻¹ := by
  have hi := isUnit_iff_ne_zero.mpr (h _ ht)
  have hj := isUnit_iff_ne_zero.mpr (g _ ht)
  have hc : unitPencil M t * (M-1) = (M-1) * unitPencil M t := by
    simp only [unitPencil,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul]
  have he : (M-1) * P * unitPencil N t - unitPencil M t * P * (N-1) = defect P P M N := by
    rw [defect,unitPencil,unitPencil,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,Matrix.add_mul,
      Matrix.smul_mul]
    simp only [Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
    abel
  have hf : unitPencil M t * defect P P (logKernel M t) (logKernel N t) * unitPencil N t =
      defect P P M N := by
    rw [defect,Matrix.mul_sub,Matrix.sub_mul,logKernel,logKernel,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,hc,Matrix.mul_assoc (M-1),
      mul_nonsing_inv _ hi,Matrix.mul_one,← Matrix.mul_assoc (unitPencil M t) P,
      Matrix.mul_assoc (unitPencil M t * P),Matrix.mul_assoc (N-1),
      nonsing_inv_mul _ hj,Matrix.mul_one,he]
  rw [← hf,← Matrix.mul_assoc,← Matrix.mul_assoc,nonsing_inv_mul _ hi,Matrix.one_mul,
    Matrix.mul_assoc,mul_nonsing_inv _ hj,Matrix.mul_one]

omit [DecidableEq I] [DecidableEq J] in
theorem integrated_defect {F : ℝ → Matrix I I ℝ} {H : ℝ → Matrix J J ℝ}
    (hf : ∀ i j, ContinuousOn (fun t => F t i j) (Set.Icc 0 1))
    (hh : ∀ i j, ContinuousOn (fun t => H t i j) (Set.Icc 0 1))
    (P : Matrix I J ℝ)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, Transfers p z R η C P P (F t) (H t)) :
    Transfers p z R η C P P (Matrix.of fun i j => ∫ t in (0:ℝ)..1, F t i j)
        (Matrix.of fun i j => ∫ t in (0:ℝ)..1, H t i j) := by
  have ha (i : I) (j : J) (k : I) (_ : k ∈ univ) :
      ContinuousOn (fun t => F t i k * P k j) (Set.Icc 0 1) :=
    (hf i k).mul continuousOn_const
  have hb (i : I) (j : J) (k : J) (_ : k ∈ univ) :
      ContinuousOn (fun t => P i k * H t k j) (Set.Icc 0 1) :=
    continuousOn_const.mul (hh k j)
  have hc (i : I) (j : J) : ContinuousOn (fun t => defect P P (F t) (H t) i j) (Set.Icc 0 1) :=
    (continuousOn_finset_sum _ (ha i j)).sub (continuousOn_finset_sum _ (hb i j))
  have hi := InteriorRows.integral (fun t => defect P P (F t) (H t)) hc hr
  refine Eq.mp (congrArg (InteriorRows p z R η C) ?_) hi
  ext i j
  simp only [defect,Matrix.of_apply,Matrix.sub_apply,Matrix.mul_apply]
  have hc' := continuousOn_finset_sum _ (ha i j)
  have hd' := continuousOn_finset_sum _ (hb i j)
  have hu := Set.uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)
  rw [intervalIntegral.integral_sub ((hu.symm ▸ hc').intervalIntegrable)
    ((hu.symm ▸ hd').intervalIntegrable),
    intervalIntegral.integral_finset_sum (fun k hk => (hu.symm ▸ ha i j k hk).intervalIntegrable),
    intervalIntegral.integral_finset_sum (fun k hk => (hu.symm ▸ hb i j k hk).intervalIntegrable)]
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]

theorem Transfers.log [PseudoMetricSpace J] {β A : ℝ}
    (h : Transfers p z R η C P P M N)
    (hg : LogBounds β A V N)
    (hm : PencilRegular M)
    (ha : ∀ t ∈ Set.Icc (0:ℝ) 1, ExpRows p p θ U (unitPencil M t)⁻¹)
    (hη : 0 ≤ η) (ht : η ≤ θ) (hc : 0 ≤ C) :
    Transfers p z R η (U*C*V) P P (matrixLog M) (matrixLog N) := by
  refine integrated_defect hm.continuous hg.regular.continuous P ?_
  intro t hₜ
  rw [Transfers,logKernel_defect hm hg.regular P hₜ]
  exact (InteriorRows.left h (ha t hₜ) hη ht hc).right
    (ExpRows.plain (p := id) (q := id) (hg.inverse _ hₜ) hg.rate) hg.cost

end KS.Decay
