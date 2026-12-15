import KSRefinement.RecoveryBounds
import KSRefinement.ReplayInitial

/-!
# All steps of a reverse route on a common full-measure set

The quantifier over coarse frame changes is inside the conclusion
for each history. Hence the frame may use previous reconstructions.
-/
noncomputable section
namespace KS.Tile.Route
open MeasureTheory ProbabilityTheory Block Trial Flat Transport Set
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T n j : ℕ} [NeZero N] [NeZero T] {S : Schedule} {A : Interaction S}
    {hA : A.Regular} {R : Route N T n S.k} {ξ : Measure (States N T n)} [IsFiniteMeasure ξ]
    {c ρ B : ℝ} {H : RecoveryBounds N A hA ρ c}

def Recovered (R : Route N T n S.k) (H : RecoveryBounds N A hA ρ c)
    (j : ℕ) (hj : j+1 ≤ R.J) (U : States N T (R.L (j+1)).i) :=
  let i := (R.L j).i
  let l := (R.L (j+1)).i
  let d := R.cuts c (preliminaryWidth (charts A hA) c)
  U ∈ Trial.support _ _ (d (j+1)) ∧
    (charts A hA (i-l)).Recovery (n-i) U (R.reverse d S.positive ρ A.atRatio j U)
      (readFine N T (R.stride _ hj).1.le) (localCoupling N ρ i) H.z H.d₀ H.L

theorem recovered_forward (H : RecoveryBounds N A hA ρ c)
    (hf : R.FullAfterFirst) (hi : H.first ≤ (R.L R.J).i) (hj : j+1 ≤ R.J) :
    let d := R.cuts c (preliminaryWidth (charts A hA) c)
    ∀ᵐ U ∂forward N T (R.L j).i (R.L (j+1)).i (d (j+1)) (R.trial d S.μ ρ A.atRatio j),
      R.Recovered H j hj U := by
  let Q := charts A hA
  let b := preliminaryWidth Q c
  obtain ⟨hlt,hle⟩ := R.stride j hj
  have hl := hi.trans (R.span hj le_rfl).1
  change KernelEstimate N T hlt.le (n-(R.L j).i) (Q ((R.L j).i-(R.L (j+1)).i)) ρ
    (R.cuts c b j) (R.cuts c b (j+1)) H.z H.d₀ H.L
  rw [R.cuts_pos c b (Nat.succ_pos j)]
  rcases hle.eq_or_lt with he|he
  · rw [R.full_cut c b he]
    exact H.step _ _ hl hlt _ c (Or.inr ⟨he,rfl⟩) T
  obtain ⟨hn,hb⟩ := R.short_cut c b hj he hf
  rw [show R.cuts c b j = width N (R.L j).i b by rw [hn,hb]]
  exact H.step _ _ hl hlt _ b (Or.inl ⟨he,rfl⟩) T

theorem Steps.recovered (H : RecoveryBounds N A hA ρ c)
    (h : R.Steps ξ S.μ ρ A.atRatio (R.cuts c (preliminaryWidth (charts A hA) c)) B)
    (hb : 0 ≤ B) (hf : R.FullAfterFirst) (hi : H.first ≤ (R.L R.J).i) :
    let d := R.cuts c (preliminaryWidth (charts A hA) c)
    ∀ᵐ U ∂R.reverseLaw ξ d S.positive ρ A.atRatio, ∀ j, ∀ hj : j+1 ≤ R.J,
      R.Recovered H j hj (R.projectTo (j+1) U) := by
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => ?_
  have hv := (h.forward_ac S.positive hb hj).ae_le (recovered_forward H hf hi hj)
  rw [← h.marginal S.positive hb hj] at hv
  exact ae_of_ae_map (R.project_measurable _).aemeasurable hv

end KS.Tile.Route
