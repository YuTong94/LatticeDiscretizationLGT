import KSRefinement.UniformPerturbation
import KSRefinement.ConcreteTrace

/-!
# Uniform perturbations on the physical support

One bound works for every allowed grouping length, every temporal
period and every incoming ratio. A single threshold in the coarse level
suffices for the entire sequence of comparisons.
-/
noncomputable section
namespace KS.Tile
open Trial Flat Block Grid Filter Topology Finset
open scoped Classical
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T i j m k : ℕ} [NeZero N] [NeZero T]
  {ρ b c D H : ℝ}

def charts (A : Interaction S) (ha : A.Regular) (k : ℕ) :=
  (adequate_chart A ha k).choose

theorem charts_adequate (A : Interaction S) (ha : A.Regular) (k : ℕ) :
    (charts A ha k).R.Adequate := (adequate_chart A ha k).choose_spec

theorem ShellChart.bounded_mono {Q : ShellChart A k} {U : SpaceTime N T} {E : ℝ}
    (h : Q.bounded m U D) (he : D ≤ E) : Q.bounded m U E := by
  have hc := mul_le_mul_of_nonneg_left he
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Source N T k)))
  exact ⟨h.size.trans hc,h.row.trans he,fun l hl w => (h.bound l hl w).trans hc,h.diff,
    fun l hl i => (h.deriv l hl i).weaken he⟩

theorem common_perturbation (A : Interaction S) (hA : A.Regular)
    (Q : ∀ k, ShellChart A k) (hq : ∀ k, (Q k).R.Adequate) (k : ℕ) :
    ∃ s D : ℝ, 0 < s ∧ 0 ≤ D ∧ ∀ l ≤ k, ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ m, ∀ U : SpaceTime N T, Axial.Regular s (lift U) → (Q l).bounded m U D := by
  choose r M hr hm hh using fun l => (Q l).uniform_perturbation hA (hq l)
  let K := range (k+1)
  have hn : K.Nonempty := ⟨k,mem_range.mpr (Nat.lt_succ_self _)⟩
  refine ⟨K.inf' hn r,∑ l ∈ K, M l,(lt_inf'_iff hn).mpr (fun l _ => hr l),
    sum_nonneg (fun l _ => hm l),?_⟩
  intro l hl N T _ _ m U hu
  have he : l ∈ K := mem_range.mpr (Nat.lt_succ_of_le hl)
  exact ShellChart.bounded_mono (hh l N T m U (hu.weaken (inf'_le r he)))
    (single_le_sum (f := M) (fun i _ => hm i) he)

theorem physical_perturbation (N : ℕ) [NeZero N] (A : Interaction S) (hA : A.Regular)
    (Q : ∀ k, ShellChart A k) (hq : ∀ k, (Q k).R.Adequate) (hc : 0 < c) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ n : ℕ, ∀ j ≥ n, ∀ k ≤ S.k, ∀ T, ∀ [NeZero T], ∀ m,
      ∀ U ∈ support (N*2^j) (T*2^j) (width N j c), (Q k).bounded m U D := by
  obtain ⟨s,D,hs,hd,h⟩ := common_perturbation A hA Q hq S.k
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((chordScale_zero N c).eventually (ge_mem_nhds hs))
  refine ⟨D,hd,n,?_⟩
  intro j hj k hk T _ m U hu
  have he := Cube.belongs (chordScale_pos N j hc) (chordScale_sq N j hc).le hu
  exact h k hk _ _ m U (he.weaken (hn j hj))

/-- The two remaining small-curvature estimates at a grouped step. -/
def MarginAndLocalization (N T i j m : ℕ) [NeZero N] [NeZero T]
    (Q : ShellChart A (i-j)) (ρ b c H : ℝ) : Prop :=
  (∀ U ∈ support (N*2^j) (T*2^j) (width N j c), Q.margin m U (chordScale N i b)) ∧
  ∃ a : Point (N*2^j) (T*2^j) → ℕ → ℝ, ∀ U ∈ support (N*2^j) (T*2^j) (width N j c),
    Localized S.μ (localCoupling N ρ j) H (A.atRatio (m+(i-j))) U
      (Shell.rescaleEnergy (localCoupling N ρ i) (localCoupling N ρ j)
        (Q.minimum m U) (Q.coeffs m U)) a

theorem MarginAndLocalization.step {Q : ShellChart A (i-j)}
    (h : MarginAndLocalization N T i j m Q ρ b c H)
    (hd : ∀ U ∈ support (N*2^j) (T*2^j) (width N j c), Q.bounded m U D) :
    StepEstimates N T i j m Q ρ b c D H := by
  obtain ⟨a,hf⟩ := h.2
  exact ⟨a,fun U hu => ⟨h.1 U hu,hd U hu,hf U hu⟩⟩

end KS.Tile
