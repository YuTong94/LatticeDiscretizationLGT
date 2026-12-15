import KSRefinement.PhysicalTrace

/-!
# Product of multiplication operators for the equal-time insertion

All members of a list act on one spatial Hilbert space at a given
level. Each factor can use its own positive flow time.
-/
noncomputable section
namespace KS
open Wilson Filter Topology
open scoped Classical
variable {N : ℕ} [NeZero N]
open MeasureTheory
open scoped InnerProductSpace

namespace Model
variable (M : Model N) (γ η : List Rectangle) (n : ℕ)

theorem insertion_append (U : Config (N*2^n)) :
    M.insertion (γ ++ η) n U = M.insertion γ n U * M.insertion η n U := by
  simp only [insertion,observable,List.map_append,List.prod_append]

theorem insertionOperator_nil : M.insertionOperator [] n = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.one_apply]
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [(M.loop [] n).multiplier_apply (M.spectrum n) x] with U h
  exact h.trans (by simp [loop,insertion,observable])

theorem insertionOperator_append :
    M.insertionOperator (γ ++ η) n = M.insertionOperator γ n * M.insertionOperator η n := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.mul_apply]
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [(M.loop (γ ++ η) n).multiplier_apply (M.spectrum n) x,
      (M.loop γ n).multiplier_apply (M.spectrum n) (M.insertionOperator η n x),
      (M.loop η n).multiplier_apply (M.spectrum n) x] with U h hγ hη
  refine h.trans (Eq.trans ?_ hγ.symm)
  simp only [insertionOperator,loop] at hη ⊢
  rw [hη,insertion_append,Complex.ofReal_mul,mul_assoc]

theorem insertionOperator_prod :
    M.insertionOperator γ n = (γ.map (fun r => M.insertionOperator [r] n)).prod := by
  induction γ with
  | nil => exact M.insertionOperator_nil n
  | cons r γ ih =>
    rw [List.map_cons,List.prod_cons,← ih,← insertionOperator_append]
    rfl

/-- The factor in the operator product is multiplication by half
the two-dimensional matrix trace of a single flowed holonomy. -/
theorem loop_multiplier (r : Rectangle) (x : M.Space n) :
    ∀ᵐ U ∂spatialHaar (N*2^n),
      (M.insertionOperator [r] n x).val U =
        ((fundamental (holonomy (M.flow n r.time U) (r.onMesh N n).path)).trace / 2) *
          x.val U := by
  filter_upwards [(M.loop [r] n).multiplier_apply (M.spectrum n) x] with U h
  refine h.trans ?_
  rw [fundamental_trace,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  simp [loop,insertion,observable,loopValue,Rectangle.onMesh]

/-- The numerator is the trace of the Gibbs operator composed with
the product of the individual physical multiplication operators. -/
theorem product_trace_ratio (b : HilbertBasis ℕ ℂ (M.Space n)) :
    (∑' j, ⟪b j, M.gibbsOperator n
      ((γ.map (fun r => M.insertionOperator [r] n)).prod (b j))⟫_ℂ) /
    (∑' j, ⟪b j, M.gibbsOperator n (b j)⟫_ℂ) = (M.correlation γ n : ℂ) := by
  rw [← insertionOperator_prod]
  exact M.trace_ratio γ n b

end Model
end KS
