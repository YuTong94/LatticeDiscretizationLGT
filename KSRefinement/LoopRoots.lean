import KSRefinement.LoopFormula

/-!
# Triangularity and first-pair roots for the fluctuation coefficients

The empty word is the undifferentiated inherited term. Every nonempty
word is rooted at the site of its first contracted coordinate. Its
value depends only on gradients of strictly lower orders near zero.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory Finset Filter Topology Metric
open scoped NNReal

variable {J X : Type} [Fintype J] [DecidableEq J]
  {v v' : ℕ → Row J → ℝ} {F G : Row J → ℝ} {L n d m : ℕ} {C D : ℝ}

omit [DecidableEq J] in
theorem RegularTest.ray_congr (h : F =ᶠ[𝓝 0] G) (m : ℕ) :
    ray m F =ᶠ[𝓝 0] ray m G := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ball_mem_nhds (0 : Row J) hδ] with x hx
  refine intervalIntegral.integral_congr fun t ht => congrArg (_ * ·) (h ?_)
  rw [Set.uIcc_of_le zero_le_one] at ht
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  rw [mem_ball,dist_zero_right] at hx
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hx

/-- Equality of all first partials in a neighborhood of zero. -/
def SameGradient (F G : Row J → ℝ) :=
  ∀ i, partialD i F =ᶠ[𝓝 0] partialD i G

omit [Fintype J] in
theorem SameGradient.of_eq (h : F =ᶠ[𝓝 0] G) : SameGradient F G := by
  intro i
  filter_upwards [show fderiv ℝ F =ᶠ[𝓝 0] fderiv ℝ G from h.fderiv] with x hx
  exact DFunLike.congr_fun hx (unit i)

theorem Contraction.act_congr (a : Contraction J L) (hf : SameGradient F G)
    (hv : ∀ j : Fin L, a.2 = some j → SameGradient (v j) (v' j)) :
    act v a F =ᶠ[𝓝 0] act v' a G := by
  have hg : expose a.1 F =ᶠ[𝓝 0] expose a.1 G := RegularTest.ray_congr (hf _) 0
  rcases a with ⟨i,_|j⟩
  · exact SameGradient.of_eq hg i
  · exact hg.mul (hv j rfl i)

namespace PairWord

theorem act_congr (w : PairWord J L n) (hf : SameGradient F G)
    (hv : ∀ i, ∀ j : Fin L, (w i).2 = some j → SameGradient (v j) (v' j)) :
    SameGradient (act v F w) (act v' G w) ∧
      (0 < n → act v F w =ᶠ[𝓝 0] act v' G w) := by
  induction n with
  | zero => exact ⟨hf,fun h => (Nat.lt_irrefl _ h).elim⟩
  | succ n ih =>
    have h := Contraction.act_congr (w (Fin.last n))
      (ih (Fin.init w) (fun i => hv i.castSucc)).1 (hv _)
    simp only [act]
    exact ⟨SameGradient.of_eq h,fun _ => h⟩

theorem contribution_congr (w : PairWord J L (n+1))
    (hv : ∀ i < d, SameGradient (v i) (v' i)) (m : ℕ) :
    contribution v (v m) m w d = contribution v' (v' m) m w d := by
  unfold contribution
  split
  next h =>
    have hm : m < d := by have := length_le w; omega
    have he := (act_congr w (v := v) (v' := v') (hv m hm)
      (fun i j hj => hv j (by have := vertex_le w i j hj; omega))).2 (Nat.succ_pos _)
    rw [he.self_of_nhds]
  rfl

theorem empty_sum (v : ℕ → Row J → ℝ) (m d : ℕ) :
    (∑ w : PairWord J 5 0, contribution v (v m) m w d) = if d = m then v m 0 else 0 := by
  simp [contribution,degree,attachments,act,factor]

end PairWord

open PairWord

variable [Fintype X] [DecidableEq X]

/-- Root at the anchor of the first paired coordinate, before summing the
internal and color indices of that pair. -/
def loopSource (anchor : J → X) (v : ℕ → Row J → ℝ) (d : ℕ) (x : X) : ℝ :=
  ∑ m ∈ range 5, ∑ n ∈ range 4, ∑ w : PairWord J 5 (n+1),
    if anchor (w 0).1 = x then contribution v (v m) m w d else 0

omit [Fintype X] in
theorem loopSource_congr (anchor : J → X) (hv : ∀ i < d, SameGradient (v i) (v' i)) (x : X) :
    loopSource anchor v d x = loopSource anchor v' d x := by
  unfold loopSource
  exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun w _ => by
    rw [contribution_congr w hv m]

omit [Fintype X] in
theorem loopSource_zero (anchor : J → X) (v : ℕ → Row J → ℝ) (x : X) :
    loopSource anchor v 0 x = 0 := by
  refine sum_eq_zero fun m _ => sum_eq_zero fun n _ => sum_eq_zero fun w _ => ?_
  have hw : 0 ≠ m + degree w := by have := length_le w; omega
  simp [contribution,hw]

theorem Perturbation.triangular (h : Perturbation v 5 9 C D) (anchor : J → X)
    (d : ℕ) (hd : d ≤ 4) :
    loopCoeffs v d = v d 0 + ∑ x, loopSource anchor v d x := by
  rw [h.loop_formula d hd]
  have he (m : ℕ) : (∑ n ∈ range 5, ∑ w : PairWord J 5 n, contribution v (v m) m w d) =
      (if d = m then v m 0 else 0) +
        ∑ n ∈ range 4, ∑ w : PairWord J 5 (n+1), contribution v (v m) m w d := by
    rw [sum_range_succ',empty_sum,add_comm]
  have hm : d < 5 := by omega
  simp_rw [he]
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_range.mpr hm)]
  unfold loopSource
  rw [sum_comm (s := univ)]
  refine congrArg (_ + ·) (sum_congr rfl fun m _ => ?_)
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s := univ)]
  simp

end KS.Shell
