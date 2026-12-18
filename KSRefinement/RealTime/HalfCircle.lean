import KSRefinement.RealTime.PathColumns

/-!
# The two half-circle columns

The stride b is the number of microscopic slabs in a retained interval.
The k unused edges after the last loop, together with the terminal
edge, supply the remaining Boltzmann weight for that column.
-/
noncomputable section
namespace KS.RealTime
open MeasureTheory Wilson Hamiltonian Real Function
open scoped InnerProductSpace

variable {α : Type} {N : ℕ} [NeZero N] (M : Model N) (γ : α → Rectangle) (n : ℕ)

namespace Arc
variable {t : ℝ} {K : SlabKernel (N*2^n)}

def tailVector (t : ℝ) (k i : ℕ) :=
  (exp (-((k+1:ℝ)*t)*(M.spectrum n).energy i) : ℂ) • (M.spectrum n).basis i

theorem half_columns (hk : StepKernel (M.spectrum n) K t) (ht : 0 < t)
    (b k : ℕ) (l : EndList α) :
    KernelColumns (M.spectrum n) (half K (loop M γ n) b k l)
      (fun i => (ensemble M γ n).chain (b*t) l (tailVector M n t k i)) := by
  let P := ensemble M γ n
  have he (i : ℕ) : P.path t (encode b k l) (P.heat t (P.H.b i)) =
      P.chain (b*t) l (tailVector M n t k i) := by
    rw [P.path_encode ht.le]
    change P.chain _ _ ((P.heat _ * P.heat t) (P.H.b i)) = _
    rw [P.heat_add (by positivity) ht.le,← add_one_mul,P.heat_eigen (by positivity)]
    rfl
  have hc := path_columns M γ n hk hk ht ht (encode b k l)
  dsimp only [P] at he
  simp only [he] at hc
  exact hc

end Arc
end KS.RealTime
