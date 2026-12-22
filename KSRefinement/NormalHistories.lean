import KSRefinement.PhysicalTracking

/-!
# Reduction of successful histories to a joint normal event

The remaining probability estimate concerns only the unrestricted
product of standard normals. The tracking condition contains the
deterministic evolution, including the comparison of flowed loops.
-/
noncomputable section
namespace KS

open Tile Trial Block MeasureTheory ProbabilityTheory Reconstruction
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T n i j k : ℕ} [NeZero N] [NeZero T] {c : ℝ}
  {p : PhysicalParameters N} {γ : List Wilson.Rectangle}

theorem Good.lower {B q y z a b : ℝ} (h : Good B q y z b) (hab : a ≤ b) : Good B q y z a := by
  obtain ⟨M,d,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨M,d,h₁,h₂,h₃,fun hh he => hab.trans (h₄ hh he)⟩

theorem Good.measurable (B q y z : ℝ) : MeasurableSet {a | Good B q y z a} := by
  let f : ℝ → ℝ := fun a => if Good B q y z a then 1 else 0
  have hf : Antitone f := by
    intro a b hab
    unfold f
    by_cases h : Good B q y z b
    · rw [ite_eq_left h,ite_eq_left (h.lower hab)]
    rw [ite_eq_right h]
    split <;> norm_num
  have he : {a | Good B q y z a} = f ⁻¹' {1} := by
    ext a
    by_cases h : Good B q y z a <;> simp [f,h]
  rw [he]
  exact hf.measurable (measurableSet_singleton _)

namespace Model

def unsuccessful (M : Model N) (T : ℕ) [NeZero T] (γ : List Wilson.Rectangle)
    (B q : ℝ) (n i j : ℕ) :=
  {U | ¬Good B q (level N i) (level N j) (M.discrepancy T γ n i U)}

theorem unsuccessful_measurable (M : Model N) (T : ℕ) [NeZero T] (γ : List Wilson.Rectangle)
    (B q : ℝ) (n i j : ℕ) : MeasurableSet (M.unsuccessful T γ B q n i j) := by
  let L := (M.lattice T).family γ
  have hm : Measurable (M.discrepancy T γ n i) :=
    continuous_abs.measurable.comp ((L.measurable n).sub ((L.measurable i).comp (Binary.measurable_endpoint N T n i)))
  exact (hm (Good.measurable _ _ _ _)).compl

end Model
namespace PhysicalParameters.Trajectory
variable (R : p.Trajectory T)

def NormalHistories (H : R.Bounds c) (γ : List Wilson.Rectangle) :=
  ∀ C : ℝ, 0 < C → ∃ B q K D : ℝ, 0 ≤ B ∧ 0 < q ∧
    ∀ n i j (hi : i ≤ n) (hj : Grouped R.S.k i j) (hj' : 5 ≤ j),
    D ≤ level N j → K * level N j ≤ level N i →
    let P := R.canonical (hj.le.trans hi) hj'
    ∃ E : Set P.Inputs, MeasurableSet E ∧ P.joint.real E ≤ B * rare q (level N j) ∧
      ∃ A : R.Tracks H (hj.le.trans hi) hj' E (p.model.unsuccessful T γ B q n i j), A.starts C

theorem histories_of_normals (hc : 0 < c) {H : R.Bounds c} (h : R.NormalHistories H γ) :
    R.Histories γ := by
  obtain ⟨C,hC,ht⟩ := R.tracking_bound hc H
  obtain ⟨B,q,K,D,hB,hq,h⟩ := h C hC
  obtain ⟨d,hd⟩ := ht q
  refine ⟨c,B+2,q,K,max D d,hc,by positivity,hq,?_⟩
  intro n i j hi hj hj' hD hK
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hD
  obtain ⟨E,hE,hp,A,hA⟩ := h n i j hi hj hj' h₁ hK
  let F := p.model.unsuccessful T γ B q n i j
  have hF : MeasurableSet F := Model.unsuccessful_measurable _ _ _ _ _ _ _ _
  refine ⟨Fᶜ,hF.compl,?_,?_⟩
  · rw [compl_compl,add_mul]
    exact (hd _ _ _ _ h₂ E F hE hF A hA).trans (add_le_add hp le_rfl)
  intro U hU
  have hu : Good B q (level N i) (level N j) (p.model.discrepancy T γ n i U) := not_not.mp hU
  exact hu.enlarge (abs_nonneg _) (by linarith) le_rfl

theorem refinement_of_normals (hc : 0 < c)
    (h : ∀ H : R.Bounds c, R.NormalHistories H γ)
    (basis : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ := by
  obtain ⟨H⟩ := recovery_bounds N R.evolution.regular R.evolution.matched.invariant
    R.sufficient (mul_pos p.coupling_pos p.length_pos) hc
  exact R.refinement (R.histories_of_normals hc (h H)) basis

end PhysicalParameters.Trajectory
end KS
