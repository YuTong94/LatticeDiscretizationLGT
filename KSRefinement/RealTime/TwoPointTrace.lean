import KSRefinement.RealTime.TwoPoint
import KSRefinement.RealTime.PathAlgebra
import KSRefinement.RealTime.ColumnTrace

/-!
# Complex-time two-point traces in every basis

At least one of the two heat factors has positive real time, even on
the edges of the strip. Split that factor in half to justify the trace,
then evaluate it in the energy basis using the absolutely convergent series.
-/
noncomputable section
namespace KS.RealTime.Ensemble
open Real ComplexConjugate Set ContinuousLinearMap
open scoped InnerProductSpace

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (M : Ensemble α E)
  {t : ℝ} {z : ℂ}

private theorem heat_columns (ht : 0 < t) (F : E →L[ℂ] E) :
    Summable (fun i => ‖F (M.heat t (M.H.b i))‖^2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    _ ((M.finite (2*t) (by positivity)).mul_right (‖F‖^2))
  intro i
  have hb := F.le_opNorm (M.H.b i)
  rw [M.H.b.orthonormal.norm_eq_one,mul_one] at hb
  rw [M.heat_eigen ht.le,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),mul_pow,show -(2*t)*M.H.energy i =
      -t*M.H.energy i + -t*M.H.energy i by ring,Real.exp_add,← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb _) (sq_nonneg _)

theorem sandwich_trace (ht : 0 < t) (F H : E →L[ℂ] E) :
    ∃ c, Gibbs.HasTrace (F * M.heat t * H) c := by
  let : CompleteSpace E := M.H.b.repr.toIsometryEquiv.completeSpace
  have hs := half_pos ht
  let K := M.heat (t/2)
  have he : F * M.heat t * H = F * K * (K * H) := by
    have hk : K*K = M.heat t := (M.heat_add hs.le hs.le).trans (by rw [add_halves])
    rw [← hk,mul_assoc,mul_assoc,mul_assoc]
  rw [he]
  refine ⟨_,trace_pair M.H.b _ _ (fun i => adjoint H (K (M.H.b i))) ?_
    (M.heat_columns hs F) (M.heat_columns hs (adjoint H))⟩
  intro i v
  rw [adjoint_inner_left,M.heat_inner _ _ hs.le]
  rfl

/-- On the closed right half-plane this is the spectral multiplier exp(-z H). -/
def complexHeat (z : ℂ) := M.heat z.re * M.H.U z.im

theorem complexHeat_real (s : ℝ) : M.complexHeat s = M.heat s := by
  unfold complexHeat
  rw [Complex.ofReal_re,Complex.ofReal_im,show M.H.U 0 = 1 from
    ContinuousLinearMap.ext M.H.U_zero,mul_one]

theorem complexHeat_acts (hz : 0 ≤ z.re) (x : E) :
    M.H.Acts z x (M.complexHeat z x) := by
  have h := (M.H.U_acts z.im x).add (M.heat_acts hz _)
  rw [imaginary,Complex.re_add_im] at h
  exact h

def pairOperator (a b : α) (z : ℂ) :=
  M.complexHeat (M.β-z) * M.A a * M.complexHeat z * M.A b

variable (a b : α)

private theorem trace_exists (z : ℂ) : ∃ c, Gibbs.HasTrace (M.pairOperator a b z) c := by
  unfold pairOperator
  by_cases h : 0 < z.re
  · rw [show M.complexHeat z = M.heat z.re * M.H.U z.im from rfl,← mul_assoc,
      mul_assoc _ (M.H.U _)]
    exact M.sandwich_trace h _ _
  have ht : 0 < ((M.β:ℂ)-z).re := by
    rw [Complex.sub_re,Complex.ofReal_re]
    linarith [M.pos]
  rw [complexHeat]
  simp only [mul_assoc]
  simpa only [one_mul] using M.sandwich_trace ht 1
    (M.H.U ((M.β:ℂ)-z).im * (M.A a * (M.complexHeat z * M.A b)))

private theorem split_weight (z : ℂ) (i j : ℕ) :
    (M.Z:ℂ) * phase z (M.jump (i,j)) * ((M.amp 0 j:ℂ)*(M.amp 0 j:ℂ)) =
      phase (M.β-z) (M.H.energy j) * phase z (M.H.energy i) := by
  rw [← Complex.ofReal_mul,amp_mul,sub_zero,sub_zero,Complex.ofReal_div,← mul_div_assoc,
    mul_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr M.Z_pos.ne')]
  simp only [phase,jump,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_sub,← Complex.exp_add]
  ring_nf

private theorem row_sum (hz : z.re ∈ Icc 0 M.β) (j : ℕ) :
    HasSum (fun i => (M.Z:ℂ) * M.term a b z (i,j))
      ⟪M.H.b j,M.pairOperator a b z (M.H.b j)⟫_ℂ := by
  have hw : 0 ≤ ((M.β:ℂ)-z).re := by
    rw [Complex.sub_re,Complex.ofReal_re]
    exact sub_nonneg.mpr hz.2
  change HasSum _ ⟪M.H.b j,M.complexHeat (M.β-z)
    (M.A a (M.complexHeat z (M.A b (M.H.b j))))⟫_ℂ
  rw [M.complexHeat_acts hw _ j,← M.symmetric]
  refine ((M.H.b.hasSum_inner_mul_inner _ _).mul_left _).congr_fun fun i => ?_
  rw [M.complexHeat_acts hz.1 _ i,term,amplitude,amplitude,map_mul,Complex.conj_ofReal,
    inner_conj_symm]
  dsimp only
  rw [← mul_assoc (M.Z:ℂ),mul_mul_mul_comm (M.amp 0 j:ℂ) _ (M.amp 0 j:ℂ),
    ← mul_assoc,M.split_weight]
  ring

/-- The trace defining F_AB on the full closed thermal strip. -/
theorem twoPoint_trace (hz : z.re ∈ Icc 0 M.β) :
    Gibbs.HasTrace (M.pairOperator a b z) ((M.Z:ℂ) * M.twoPoint a b z) := by
  obtain ⟨c,hc⟩ := M.trace_exists a b z
  have h := (M.term_sum a b hz).hasSum.mul_left (M.Z:ℂ)
  have he := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h).prod_fiberwise (M.row_sum a b hz)
  exact (hc M.H.b).unique he ▸ hc

end KS.RealTime.Ensemble
