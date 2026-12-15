import KSRefinement.TrackUniform
import KSRefinement.OrbitTrace

/-!
# From the explicit six energies to the physical trace

Choose the heat comparison threshold before any spatial grid.
The remaining microscopic input is a localized Taylor identification
of the explicit coefficients with a compatible initial array.
-/
noncomputable section
namespace KS
open Tile Trial Flat Block Grid Filter Transport Rooted Microscopic
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T : ℕ} [NeZero N] [NeZero T]
  {S : Schedule} {c B q K D : ℝ} {γ : List Wilson.Rectangle} {v : Jets}

namespace Microscopic.Path

def aspectLimit := min radius start_of_identification.choose

theorem aspectLimit_pos : 0 < aspectLimit :=
  lt_min radius_pos start_of_identification.choose_spec.1

theorem start_identified {P : PhysicalParameters N} (ht : P.aspect T ≤ aspectLimit)
    (hv : WKB.Identified P T S.μ v (mesh N)) : Start P T S.μ v :=
  start_of_identification.choose_spec.2 (ht.trans (min_le_right ..)) S.positive hv

end Microscopic.Path

namespace PhysicalParameters

variable (p : PhysicalParameters N)

theorem microscopic_schedule (k₀ : ℕ) :
    ∃ (T : ℕ) (S : Schedule), 0 < T ∧ S.c = p.aspect T ∧ S.c < Path.aspectLimit ∧
      k₀ ≤ S.k ∧ SufficientGroup S.c S.k :=
  p.short_schedule Path.aspectLimit_pos k₀

theorem identified_power (h : InitialJets S v) (hk : SufficientGroup S.c S.k)
    (ht : p.aspect T ≤ Path.aspectLimit) (hv : WKB.Identified p T S.μ v (Path.mesh N))
    (K D : ℝ) (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∃ i j, Grouped S.k n i ∧ Grouped S.k i j ∧
      Scales (level N n) (level N i) (level N j) K D ∧
      ∀ m ≥ n, Comparison.tv (p.model.blocked T n i) (p.model.blocked T m i) ≤
        B * Real.exp (-level N n / 32) :=
  p.start_power h hk (Path.start_identified ht hv) K D hK

theorem identified_trace (h : InitialJets S v) (hk : SufficientGroup S.c S.k)
    (ht : p.aspect T ≤ Path.aspectLimit) (hv : WKB.Identified p T S.μ v (Path.mesh N))
    (hw : p.model.Success T γ h.evolve.F (p.G*p.L) c (h.evolve.width c) B q K D)
    (hc : 0 < c) (hB : 0 ≤ B) (hq : 0 < q)
    (basis : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ :=
  p.orbit_trace h hk (Path.start_identified ht hv) hw hc hB hq basis

end PhysicalParameters
end KS
