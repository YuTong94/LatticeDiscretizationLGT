import KSRefinement.UniformRecovery
import KSRefinement.OrbitSteps

/-!
# Uniform reconstruction for every allowed grouped trial step

The constants are chosen before the incoming depth and the number
of time slices. The hypothesis on the initial aspect and stride is
the same curvature gain used for the step comparison.
-/
noncomputable section
namespace KS.Tile
open Flat Axial Grid Trial Block Cube Wilson MeasureTheory ProbabilityTheory
open scoped Classical Matrix ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m i j : ℕ} [NeZero N] [NeZero T]
  {U : States N T j} {Q : ShellChart A k}
  {b c δ ε t z ρ d₀ s τ L : ℝ}

open Finset Filter Topology

theorem common_recovery (N : ℕ) [NeZero N] (hA : A.Regular)
    (Q : ∀ k, ShellChart A k) (hq : ∀ k, (Q k).R.Adequate)
    (hr : 0 < ρ) (hz : 0 < z) :
    ∃ s τ d₀ L : ℝ, 0 < s ∧ 0 < τ ∧ 0 < d₀ ∧ 0 ≤ L ∧
      ∀ k ≤ S.k, (Q k).StepBound N ρ z s τ d₀ L := by
  choose r u a C hr' hu ha hc h using fun k => (Q k).step_bound N hA (hq k) hr hz
  let K := range (S.k+1)
  have hn : K.Nonempty := ⟨S.k,mem_range.mpr (Nat.lt_succ_self _)⟩
  refine ⟨K.inf' hn r,K.inf' hn u,K.inf' hn a,∑ l ∈ K, C l,(lt_inf'_iff hn).mpr (fun l _ => hr' l),
    (lt_inf'_iff hn).mpr (fun l _ => hu l),(lt_inf'_iff hn).mpr (fun l _ => ha l),
    sum_nonneg (fun l _ => hc l),?_⟩
  intro k hk
  have he : k ∈ K := mem_range.mpr (Nat.lt_succ_of_le hk)
  exact (h k).weaken (inf'_le r he) (inf'_le u he) (inf'_le a he)
    (single_le_sum (f := C) (fun i _ => hc i) he) hr

def KernelEstimate (N T : ℕ) [NeZero N] [NeZero T] {i j : ℕ} (hj : j ≤ i)
    (m : ℕ) (Q : ShellChart A (i-j)) (ρ b c z d₀ L : ℝ) :=
  ∀ᵐ U ∂forward N T i j c (Trial.raw N T S.μ ρ i b (A.atRatio m)),
    U ∈ Trial.support _ _ c ∧
    Q.Recovery m U (backward N T S.positive ρ i j b (A.atRatio m) U)
      (readFine N T hj) (localCoupling N ρ i) z d₀ L

theorem ShellChart.kernel_estimate (N T : ℕ) [NeZero N] [NeZero T] (hj : j ≤ i)
    (Q : ShellChart A (i-j)) (h : Q.StepBound N ρ z s τ d₀ L)
    (hi : i ≤ j+S.k) (hcolor : ColorInvariant S.μ (A.atRatio m)) (hr : 0 < ρ)
    (ht : localCoupling N ρ i ≤ τ) (hd : δ ≤ s) (he : ε ≤ s)
    (hb : 2*b ≤ Q.R.σ^2) (hc : 2*c ≤ Q.R.σ^2)
    (hw : ∀ W ∈ Trial.support (N*2^j) (T*2^j) c,
      Q.Window m W b (localCoupling N ρ i) c z δ ε) :
    KernelEstimate N T hj m Q ρ b c z d₀ L := by
  have hv := backward_law (R := Q.R) N T S.positive hr hj hb hc (A.atRatio m)
  filter_upwards [hv,ae_restrict_mem (Trial.support_measurable _ _ c)] with U hu hU
  exact ⟨hU,h i j T hi m hcolor U b c δ ε ht hd he hU hw _ _ _
    (readFine_continuous N T hj).measurable (hu (Q.minimum m U))⟩

end KS.Tile
