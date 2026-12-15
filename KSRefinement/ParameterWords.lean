import KSRefinement.ParameterContraction

/-!
# Parameter bounds for finite words of contractions

The number of contracted pairs is fixed. Every contraction consumes
at most three derivative orders. The sum over all pair positions
therefore costs a fixed polynomial in the dimension.
-/
noncomputable section
namespace KS.Shell
open Smooth Filter Topology Finset
variable {E J X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J] [DecidableEq J]
  {v : ℕ → E × Row J → ℝ} {x : E} {n l L : ℕ} {C : ℝ}

def wordCost : ℕ → ℕ → ℝ → ℝ
  | 0, _, C => C
  | l+1, n, C => contractCost n (wordCost l (n+3) C) C

theorem word_cost {u : ℕ → ℝ} (hu : Subexponential u) (l n : ℕ) :
    Subexponential (fun i => wordCost l n (u i)) := by
  induction l generalizing n with
  | zero => exact hu
  | succ l ih => exact (ih (n+3)).contractCost hu n

theorem word_bound (hv : ∀ j, AtBound (n+3*l) (v j) (x,0) C)
    (hx : ‖x‖ ≤ 1) (m : ℕ) (w : PairWord J L l) :
    AtBound n (fun q => PairWord.act (fun j z => v j (q.1,z))
      (fun z => v m (q.1,z)) w q.2) (x,0) (wordCost l n C) := by
  induction l generalizing n with
  | zero => exact hv m
  | succ l ih =>
    have hh := ih (n := n+3) (fun j => (hv j).lower (by omega)) (Fin.init w)
    exact contraction_bound hh (v := v) (fun j => (hv j).lower (by omega)) hx (w (Fin.last l))

omit [Fintype J] [DecidableEq J] in
theorem factor_bound (m : ℕ) : |PairWord.factor m| ≤ 1 := by
  rw [PairWord.factor,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by simp)

theorem contribution_bound (hv : ∀ j, AtBound (n+3*l) (v j) (x,0) C)
    (hx : ‖x‖ ≤ 1) (m d : ℕ) (w : PairWord J L l) :
    AtBound n (fun y => PairWord.contribution (fun j z => v j (y,z)) (fun z => v m (y,z))
      m w d) x (AtBound.compCost n (wordCost l n C) (max 1 1)) := by
  have he := word_bound hv hx m w
  have h := AtBound.comp (f := fun y => (y,(0:Row J))) (x := x) he
    ((AtBound.unitBall hx n).prod (AtBound.const (by simp : ‖(0:Row J)‖ ≤ 1)))
  unfold PairWord.contribution
  split
  · exact (h.smul (PairWord.factor (PairWord.attachments w))).mono
      (mul_le_of_le_one_left h.nonneg (factor_bound _))
  exact AtBound.const (by rw [norm_zero]; exact h.nonneg)

def wordSumCost (l n : ℕ) (d C : ℝ) :=
  (d*6)^l * AtBound.compCost n (wordCost l n C) (max 1 1)

theorem word_sum_cost {u v : ℕ → ℝ} (hu : Subexponential u) (hv : Subexponential v)
    (l n : ℕ) : Subexponential (fun i => wordSumCost l n (u i) (v i)) := by
  have h₁ := Subexponential.const zero_le_one
  exact ((hu.mul (Subexponential.const (by norm_num : (0:ℝ) ≤ 6))).pow l).mul
    ((word_cost hv l n).compose (h₁.max h₁) n)

theorem word_sum [DecidableEq X] (hv : ∀ j, AtBound (n+3*(l+1)) (v j) (x,0) C)
    (hx : ‖x‖ ≤ 1) (m d : ℕ) (p : J → X) (z : X) :
    AtBound n (fun y => ∑ w : PairWord J 5 (l+1), if p (w 0).1 = z then
      PairWord.contribution (fun j t => v j (y,t)) (fun t => v m (y,t)) m w d else 0)
      x (wordSumCost (l+1) n (Fintype.card J) C) := by
  have h := Tile.ShellChart.collect_bound
    (f := fun y (w : PairWord J 5 (l+1)) =>
      PairWord.contribution (fun j t => v j (y,t)) (fun t => v m (y,t)) m w d)
    (fun w => p (w 0).1) (fun w => contribution_bound hv hx m d w) z
  have he : (Fintype.card (PairWord J 5 (l+1)) : ℝ) = ((Fintype.card J:ℝ)*6)^(l+1) := by
    simp only [PairWord,Contraction,Fintype.card_fun,Fintype.card_prod,
      Fintype.card_option,Fintype.card_fin]
    norm_num
  rw [he] at h
  exact h

end KS.Shell
