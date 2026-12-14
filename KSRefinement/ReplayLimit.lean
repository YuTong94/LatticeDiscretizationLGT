import KSRefinement.ReplayBalance
import KSRefinement.PhysicalExistence

/-!
# From single-step comparisons and successful histories to the trace bound

The coefficient and moment induction, stopping rules, disintegrations,
likelihood ratios and choices of scales are all internal to this theorem.
The two substantive inputs concern one microscopic or grouped step, and
the successful fields of the particular backward law constructed here.
-/
noncomputable section
namespace KS
open MeasureTheory Real Tile Block

variable {N T i₀ : ℕ} [NeZero N] [NeZero T] {M : Model N}
  {S : Schedule} {F : Block.System S} {ρ c b A B q K D : ℝ} {γ : List Wilson.Rectangle}

theorem Model.regular_limit {I : Interaction S} (hi : I.Regular) (h : Rules M T S.k i₀ S.μ ρ I.atRatio c b A)
    (hw : M.Success T γ I ρ c b B q K D)
    (hr : 0 < ρ) (hc : 0 < c) (hb : c ≤ b) (ha : 0 ≤ A) (hB : 0 ≤ B) (hq : 0 < q) :
    RefinementBound (M.correlation γ) M.L M.a₀ := by
  obtain ⟨C,r,y,hC,hr',hlaw⟩ := Model.grid_tv_regular hi h hr hc hb ha
  obtain ⟨p,z,hp,hfail⟩ := h.failure hi S.steps hr hc hb ha
  let P := max 2 (max B (1+A))
  let δ := min q (min r p)
  let d := max (level N (max 5 i₀)) (max (max y z) (max D (1+A)))
  have hP : 2 ≤ P := le_max_left ..
  have hδ : 0 < δ := lt_min hq (lt_min hr' hp)
  have hW := hw.enlarge hB ((le_max_left B (1+A)).trans (le_max_right 2 _))
    (min_le_left q (min r p))
  have levels (i) (hi : d ≤ level N i) : 5 ≤ i ∧ i₀ ≤ i := by
    exact max_le_iff.mp (level_reflect ((le_max_left ..).trans hi))
  refine (Model.blocked_limit (M := M) (T := T) (γ := γ) (D := d)
    S.steps (le_max_left 1 K) (one_le_two.trans hP) hC hδ ?_ ?_).refinement
      M.length_pos M.spacing_pos M.grid
  · intro i hi n m hn hm
    obtain ⟨hi',h₀⟩ := levels i hi
    have hy := (max_le_iff.mp (max_le_iff.mp hi).2).1
    exact (hlaw i hi' h₀ ((max_le_iff.mp hy).1) n m hn hm).2.trans
      (lawCost_enlarge ((le_max_right B _).trans (le_max_right 2 _)) hC
        ((min_le_right ..).trans (min_le_left ..)) _ _)
  · intro n i j hi hj hd hk ht
    obtain ⟨hj',h₀⟩ := levels j hd
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (max_le_iff.mp hd).2
    obtain ⟨hD,hA⟩ := max_le_iff.mp h₂
    have hf := hfail j n (hj.le.trans hi) hj' h₀ (max_le_iff.mp h₁).2
    have hk' := (mul_le_mul_of_nonneg_right (le_max_right 1 K) (Trial.nonneg N j)).trans hk
    exact hW.observation h ha hP hδ hi hj hj' h₀ hD hk' hA ht
      (hf.trans (rare_smaller ((min_le_right ..).trans (min_le_right ..)) _))

theorem Model.replay_limit (h : Rules M T S.k i₀ S.μ ρ F.interaction.atRatio c b A)
    (hw : M.Success T γ F.interaction ρ c b B q K D)
    (hr : 0 < ρ) (hc : 0 < c) (hb : c ≤ b) (ha : 0 ≤ A) (hB : 0 ≤ B) (hq : 0 < q) :
    RefinementBound (M.correlation γ) M.L M.a₀ :=
  Model.regular_limit F.regular h hw hr hc hb ha hB hq

theorem PhysicalParameters.replay_trace (p : PhysicalParameters N)
    (h : Rules p.model T S.k i₀ S.μ ρ F.interaction.atRatio c b A)
    (hw : p.model.Success T γ F.interaction ρ c b B q K D)
    (hr : 0 < ρ) (hc : 0 < c) (hb : c ≤ b) (ha : 0 ≤ A) (hB : 0 ≤ B) (hq : 0 < q)
    (basis : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ := by
  simp only [Model.trace_ratio,Complex.ofReal_re]
  exact Model.replay_limit h hw hr hc hb ha hB hq

end KS
