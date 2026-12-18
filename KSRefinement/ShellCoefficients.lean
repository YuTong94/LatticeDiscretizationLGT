import KSRefinement.ShellFreeEnergy
import KSRefinement.RayTaylor

/-!
# Intrinsic coefficients of the shell logarithm

We work at positive variance. A coefficient determined by an asymptotic
expansion is independent of the proof of a particular uniform bound.
-/
noncomputable section
namespace KS.Shell
open Finset MeasureTheory Filter Topology
open scoped NNReal Classical

def coefficient (k : ℕ) (f : ℝ≥0 → ℝ) : ℕ → ℝ :=
  if h : ∃ a, Envelope.Expansion k (fun t : ℝ => f t.toNNReal) a then
    fun j => if j ≤ k then h.choose j else 0
  else fun _ => 0

variable {k : ℕ} {C : ℝ} {f : ℝ≥0 → ℝ} {a : ℕ → ℝ}

theorem coefficient_eq (h : Envelope.Expansion k (fun t : ℝ => f t.toNNReal) a)
    (j : ℕ) (hj : j ≤ k) : coefficient k f j = a j := by
  have h' : ∃ b, Envelope.Expansion k (fun t : ℝ => f t.toNNReal) b := ⟨a,h⟩
  rw [coefficient,dite_eq_left h',ite_eq_left hj]
  have hz : Envelope.Remainder k (fun t : ℝ => f t.toNNReal - f t.toNNReal - t^k*0) :=
    ⟨0,Eventually.of_forall fun t => by simp⟩
  simpa using Envelope.coefficients h'.choose_spec h hz j hj

theorem expansion_of_bound {τ : ℝ} (hτ : 0 < τ)
    (he : ∀ t : ℝ≥0, t ≠ 0 → (t:ℝ) ≤ τ →
      |f t - ∑ j ∈ range (k+1), (t:ℝ)^j * a j| ≤ C * (t:ℝ)^(k+1)) :
    Envelope.Expansion k (fun t : ℝ => f t.toNNReal) a := by
  refine ⟨C,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hτ)] with t ht hu
  have hp : 0 < t := ht
  have hn : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hp).ne'
  simpa only [Envelope.trunc,Real.coe_toNNReal t hp.le] using
    he t.toNNReal hn (by rwa [Real.coe_toNNReal t hp.le])

theorem Expansion.intrinsic (h : Expansion (k+1) C f) :
    (∀ j, |coefficient k f j| ≤ C) ∧ ∀ t : ℝ≥0, t ≠ 0 → (t:ℝ) ≤ 1 →
      |f t - ∑ j ∈ range (k+1), (t:ℝ)^j * coefficient k f j| ≤ C * (t:ℝ)^(k+1) := by
  obtain ⟨hc,a,ha,he⟩ := h
  have hi := expansion_of_bound zero_lt_one he
  constructor
  · intro j
    by_cases hj : j ≤ k
    · rw [coefficient_eq hi j hj]
      exact ha _
    simp only [coefficient,dite_eq_left (show ∃ a, Envelope.Expansion k (fun t : ℝ => f t.toNNReal) a
      from ⟨_,hi⟩),ite_eq_right hj,abs_zero]
    exact hc
  intro t ht hu
  refine le_trans (le_of_eq ?_) (he t ht hu)
  congr 2
  exact sum_congr rfl fun j hj => by rw [coefficient_eq hi j (Nat.le_of_lt_succ (mem_range.mp hj))]

def loopCoeffs {J : Type} [Fintype J] (v : ℕ → Row J → ℝ) :=
  coefficient 4 (freeEnergy (potential v 5))

end KS.Shell
