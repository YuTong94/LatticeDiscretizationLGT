import KSRefinement.Spectral
import KSRefinement.IntegratedRows
import KSRefinement.LogPencil
import KSRefinement.LogIntegral

/-!
# Positive matrix functions in the weighted row norm

Use a common orthonormal eigenbasis for both integrals. The logarithm
is the real spectral logarithm. The last theorem keeps all constants
uniform over the four Hessians, all tori and all refinement levels.
-/
noncomputable section
namespace KS.Decay
open Matrix Finset Real MeasureTheory
variable {X : Type} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
  {H U : Matrix X X ℝ} {d : X → ℝ} {η V g C : ℝ}

theorem Controlled.logarithm (h : Controlled η V g H) (hg : 0 < g) (hV : 0 < V)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (rows : Rows η C H)
    (hu : U * Uᵀ = 1) (he : H = rep U d) (hd : ∀ k, 0 < d k) :
    Rows η ((C+1)*pencilCost V g) (rep U (fun k => log (d k))) := by
  let f := fun k (t : ℝ) => (d k - 1) * ((1-t) + t*d k)⁻¹
  let F := fun t => rep U (fun k => f k t)
  have hc (i j : X) : ContinuousOn (fun t => F t i j) (Set.Icc 0 1) := by
    simp only [F, rep_entry]
    exact continuousOn_finset_sum univ fun k _ =>
      continuousOn_const.mul (log_integral (hd k)).1
  have hr (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      Rows η ((C+1)*pencilCost V g) (F t) := by
    have hb := h.pencil hg hV ht (rep_pencil hu he hd ht)
    have hp : 0 ≤ pencilCost V g := le_trans zero_le_one (le_max_left ..)
    have hx := (rows.difference rows_one).product hb hη (by positivity) hp
    rw [rep_difference hu he, rep_mul hu] at hx
    exact hx
  have eq : rep U (fun k => log (d k)) =
      Matrix.of (fun i j => ∫ t in (0:ℝ)..1, F t i j) := by
    ext i j
    simp only [F, Matrix.of_apply, rep_entry]
    have hi (k : X) (_ : k ∈ univ) :
        IntervalIntegrable (fun t => U i k * U j k * f k t) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_const.mul (log_integral (hd k)).1
    rw [intervalIntegral.integral_finset_sum hi]
    refine sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, show (∫ t in (0:ℝ)..1, f k t) = log (d k)
      from (log_integral (hd k)).2]
  rw [eq]
  exact integrated_rows F hc hr

/-- Both inverses are genuine two-sided inverses. The logarithm is
specified by diagonalizing H in the same formula, independent of the
choice of orthonormal coordinates. -/
def Functions (η V g C : ℝ) (H : Matrix X X ℝ) : Prop :=
  Gap g H ∧ Controlled η V g H ∧ Rows η C H ∧
  ∃ (S T U : Matrix X X ℝ) (d : X → ℝ),
    S.PosDef ∧ S * S = H ∧ S * T = 1 ∧ T * S = 1 ∧
    Rows η (V / sqrt (g/2)) T ∧ Rows η (C * (V / sqrt (g/2))) S ∧
    (∀ k, 0 < d k) ∧ U * Uᵀ = 1 ∧ H = rep U d ∧
    Rows η ((C+1)*pencilCost V g) (rep U (fun k => log (d k)))

theorem Controlled.functions (h : Controlled η V g H) (hg : 0 < g) (hV : 0 < V)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (rows : Rows η C H) (gap : Gap g H)
    (symm : ∀ i j, H i j = H j i) : Functions η V g C H := by
  obtain ⟨S,T,U,d,hs,hss,hst,hts,hd,hu,he,ht,hr⟩ := spectral_resolvent hg gap symm
  have rt := h.integrate hg hd ht hr
  have rs := rows.product rt hη hC (by positivity)
  have hst' : H * T = S := by rw [← hss, Matrix.mul_assoc, hst, Matrix.mul_one]
  rw [hst'] at rs
  exact ⟨gap,h,rows,S,T,U,d,hs,hss,hst,hts,rt,rs,hd,hu,he,
    h.logarithm hg hV hη hC rows hu he hd⟩

omit [Fintype X] [DecidableEq X] [PseudoMetricSpace X] in
theorem AtFour.combine {P R S : Matrix X X ℝ → Prop}
    {H Q : ℝ → Matrix X X ℝ} (h : AtFour P H Q) (k : AtFour R H Q)
    (f : ∀ K, P K → R K → S K) : AtFour S H Q :=
  ⟨f _ h.1 k.1, f _ h.2.1 k.2.1, f _ h.2.2.1 k.2.2.1, f _ h.2.2.2 k.2.2.2⟩

/-- A single choice simultaneously controls the shifted inverses, the
two square roots and the spectral logarithm at every refinement level. -/
theorem all_functions {ι : Type} (J : KS.JetData ι)
    (L : Type) [Fintype L] [DecidableEq L] (hγ : 0 < γ) (hA : 0 < A)
    (hB : 0 < B) (hμ : 0 < μ) {a : ℝ} (ha : 0 ≤ a) (b p : ℕ) :
    ∃ M ρ η V W : ℝ, 0 < M ∧ 0 < ρ ∧ 0 < η ∧ η ≤ μ/2 ∧ 0 < V ∧ 0 < W ∧
      ∀ (i : ι) (j : ℕ) (n m k : ℕ) [NeZero n] [NeZero m] [NeZero k]
        (H Q : ℝ → Matrix (TorusIndex n m k L) (TorusIndex n m k L) ℝ)
        (C δ r : ℝ), C ≤ a * (1 + J.size i j)^b →
        0 ≤ δ → δ ≤ ρ → 0 ≤ r → r ≤ ρ →
        LocalChart H Q γ A B μ C M δ r p →
        AtFour (Functions η V (flatGap γ A B / 4) W) H Q := by
  obtain ⟨M,ρ,η,V,W,hM,hρ,hη,hη',hV,hW,all⟩ :=
    all_refinements J L hγ hA hB hμ ha b p
  refine ⟨M,ρ,η,V,W,hM,hρ,hη,hη',hV,hW,?_⟩
  intro i j n m k _ _ _ H Q C δ r hC hδ hδ' hr hr' hc
  obtain ⟨hi,hf⟩ := all i j n m k H Q C δ r hC hδ hδ' hr hr' hc
  have hg : 0 < flatGap γ A B := lt_min one_pos (div_pos hγ (mul_pos hA hB))
  exact AtFour.combine hi hf fun _ h f =>
    h.2.functions (by positivity) hV hη.le hW.le (f.2.restrict (by linarith)) h.1 f.1

end KS.Decay
