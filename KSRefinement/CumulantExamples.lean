import KSRefinement.PhysicalCumulants
import KSRefinement.PhysicalConnected

/-!
# Low orders of the partition formula
-/
noncomputable section
namespace KS
open Filter Topology Finset Wilson
open scoped Classical
variable {N : ℕ} [NeZero N] {m : ℕ}

theorem jointCumulant_one (F : List Rectangle → ℝ) (γ : Fin 1 → Rectangle) :
    jointCumulant F γ = F [γ 0] := by
  let P := Finpartition (univ : Finset (Fin 1))
  have hs : (univ : Finset P) = {⊤} := by unfold P; decide
  have ht : (⊤ : P).parts = {univ} := by unfold P; decide
  have he : (univ : Finset (Fin 1)).sort (· ≤ ·) = [0] := by rw [Fin.sort_univ]; rfl
  rw [jointCumulant, hs, sum_singleton, ht, prod_singleton,he]
  simp

theorem jointCumulant_two (F : List Rectangle → ℝ) (γ : Fin 2 → Rectangle) :
    jointCumulant F γ = F [γ 0, γ 1] - F [γ 0]*F [γ 1] := by
  let P := Finpartition (univ : Finset (Fin 2))
  have hs : (univ : Finset P) = {⊤,⊥} := by unfold P; decide
  have hn : (⊤ : P) ≠ ⊥ := by unfold P; decide
  have ht : (⊤ : P).parts = {univ} := by unfold P; decide
  have hb : (⊥ : P).parts = {{0},{1}} := by unfold P; decide
  have he : (univ : Finset (Fin 2)).sort (· ≤ ·) = [0,1] := by rw [Fin.sort_univ]; rfl
  have h₂ : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  rw [jointCumulant,hs,sum_pair hn,ht,hb,prod_singleton,prod_pair h₂,he]
  simp [card_pair h₂,sub_eq_add_neg]

theorem PhysicalParameters.cumulant_two (p : PhysicalParameters N) (γ : Fin 2 → Rectangle) :
    p.cumulant γ = p.covariance [γ 0] [γ 1] := by
  funext n
  rw [cumulant,jointCumulant_two]
  rfl

end KS
