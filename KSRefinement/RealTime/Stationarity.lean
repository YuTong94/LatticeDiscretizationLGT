import KSRefinement.RealTime.Result
import KSRefinement.PhysicalCorrelations

/-!
# Stationarity and agreement with the equal-time theory

At every finite lattice level and in the limit, a common real-time
translation leaves the ordered product expectation unchanged.
-/
noncomputable section
namespace KS.RealTime
open Filter Topology Wilson
open scoped InnerProductSpace

variable {α : Type} {N m : ℕ} [NeZero N]

theorem System.product_shift (S : System α) (l : List (α × ℝ)) (s : ℝ) (x : S.H) :
    S.product (l.map fun p => (p.1,p.2+s)) x =
      S.L.U (-s) (S.product l (S.L.U s x)) := by
  induction l with
  | nil =>
    change x = S.L.U (-s) (S.L.U s x)
    rw [S.L.U_add,neg_add_cancel,S.L.U_zero]
  | cons a l ih =>
    change S.L.U (-(a.2+s)) (S.A a.1 (S.L.U (a.2+s)
      (S.product (l.map fun p => (p.1,p.2+s)) x))) =
      S.L.U (-s) (S.L.U (-a.2) (S.A a.1 (S.L.U a.2 (S.product l (S.L.U s x)))))
    rw [ih,S.L.U_add,S.L.U_add,add_neg_cancel_right,neg_add_rev]

theorem System.correlation_shift (S : System α) (l : List (α × ℝ)) (s : ℝ) :
    S.correlation (l.map fun p => (p.1,p.2+s)) = S.correlation l := by
  rw [correlation,product_shift,S.stationary,← S.L.U_inner s,S.stationary]
  rfl

variable (p : PhysicalParameters N) (γ : Fin m → Rectangle)

theorem value_shift (n : ℕ) (t : Fin m → ℝ) (s : ℝ) :
    value p γ n (fun j => t j + s) = value p γ n t := by
  simpa only [value,orderedList,List.map_map,Function.comp_def] using
    (physical p.model γ n).correlation_shift (orderedList t) s

theorem limit_shift (t : Fin m → ℝ) (s : ℝ) :
    limitValue p γ (fun j => t j + s) = limitValue p γ t :=
  tendsto_nhds_unique (tendsto_value p γ _) ((tendsto_value p γ t).congr
    fun n => (value_shift p γ n t s).symm)

theorem value_diagonal (n : ℕ) (s : ℝ) :
    value p γ n (fun _ => s) = (p.model.correlation ((List.finRange m).map γ) n : ℂ) := by
  have h := value_shift p γ n 0 s
  simp only [Pi.zero_apply,zero_add] at h
  let b := Paper.energyBasis p n
  rw [h,← timeTrace_eq p γ n b b,at_zero,Paper.thermal_eq]

theorem limit_diagonal (s : ℝ) :
    limitValue p γ (fun _ => s) = (p.limitValue ((List.finRange m).map γ) : ℂ) := by
  have h := tendsto_value p γ (fun _ => s)
  simp only [value_diagonal] at h
  exact tendsto_nhds_unique h
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (p.tendsto_correlation _))

end KS.RealTime
