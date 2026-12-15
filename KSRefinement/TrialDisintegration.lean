import KSRefinement.SpaceTimeDensity

/-!
# Disintegration of the actual unnormalized trial pushforward

The periods of a finer level can be written in two ways. Reindexing
by the elementary equality of the side lengths allows the one-block
formula to apply directly to the stopped route.
-/
noncomputable section
namespace KS
open Cube MeasureTheory Trial Block
open scoped ENNReal NNReal Classical

set_option synthInstance.maxSize 1024

namespace Flat
variable {M P N T k : ℕ} [NeZero N] [NeZero T]
  {r d a σ g η C b c : ℝ} {t : ℝ≥0}

def align {M P N T : ℕ} (hm : N = M) (hp : T = P) : SpaceTime N T → SpaceTime M P :=
  cast (congrArg₂ SpaceTime hm hp)

theorem BlockRadius.aligned (h : BlockRadius k r d a σ g η C)
    [NeZero M] [NeZero P] (hm : N*2^k = M) (hp : T*2^k = P)
    (hb : 2*b ≤ σ^2) (hc : 2*c ≤ σ^2) (ht : t ≠ 0)
    {V : SpaceTime M P → ℝ} (hV : Continuous V) (hv : ∀ U, 0 ≤ V U) :
    let W := spaceValue N T k r d b c t (V ∘ align hm hp)
    Measurable W ∧
      ((freeLaw (2^k) (fun U => ENNReal.ofReal ((Trial.support M P b).indicator V U))).map
        (fun u => Grid.sample N T (Binary.raw^[k] (Grid.lift (insertFree u))))).restrict
          (Trial.support N T c) = (productHaar N T).withDensity W := by
  subst M P
  exact h.spacetime hb hc ht hV hv

end Flat

namespace Trial
open Flat
variable {N T i j : ℕ} [NeZero N] [NeZero T]
  {r d a σ g η C b c μ : ℝ} {t : ℝ≥0}

def fiberDensity (N T : ℕ) [NeZero N] [NeZero T] (μ ρ : ℝ) {i j : ℕ} (hj : j ≤ i)
    (r d b c : ℝ) (t : ℝ≥0) (v : Jets) :=
  spaceValue (N*2^j) (T*2^j) (i-j) r d b c t
    ((fun U : States N T i => Real.exp (logDensity μ ρ i U v)) ∘
      align (side_factor N hj) (side_factor T hj))

theorem disintegrate (N T : ℕ) [NeZero N] [NeZero T] (hm : 0 < μ) (ρ : ℝ) (hj : j ≤ i)
    (h : BlockRadius (i-j) r d a σ g η C)
    (hb : 2*b ≤ σ^2) (hc : 2*c ≤ σ^2) (ht : t ≠ 0) (v : Jets) :
    Measurable (fiberDensity N T μ ρ hj r d b c t v) ∧
      Tile.forward N T i j c (raw N T μ ρ i b v) =
        (base N T j).withDensity (fiberDensity N T μ ρ hj r d b c t v) := by
  rw [trial_forward N T hm]
  exact h.aligned (side_factor N hj) (side_factor T hj) hb hc ht
    (logDensity_continuous hm ρ i v).rexp (fun _ => (Real.exp_pos _).le)

theorem fiber_off (ρ : ℝ) (hj : j ≤ i) (v : Jets) {U : States N T j}
    (hu : U ∉ support _ _ c) : fiberDensity N T μ ρ hj r d b c t v U = 0 :=
  spaceValue_off _ hu

theorem uniform_disintegration (k : ℕ) :
    ∃ r d σ : ℝ, 0 < r ∧ 0 < d ∧ 0 < σ ∧
      ∀ N T : ℕ, ∀ [NeZero N] [NeZero T], ∀ i j, ∀ hj : j ≤ i, i-j = k →
        ∀ μ : ℝ, 0 < μ → ∀ ρ b c : ℝ, 2*b ≤ σ^2 → 2*c ≤ σ^2 →
        ∀ t : ℝ≥0, t ≠ 0 → ∀ v : Jets,
          Measurable (fiberDensity N T μ ρ hj r d b c t v) ∧
          Tile.forward N T i j c (raw N T μ ρ i b v) =
            (base N T j).withDensity (fiberDensity N T μ ρ hj r d b c t v) := by
  obtain ⟨r,d,a,σ,g,η,C,h⟩ := block_radius k
  refine ⟨r,d,σ,h.size.box.pos.trans_le h.size.outer,h.size.box.pos,h.size.curvature,?_⟩
  intro N T _ _ i j hj he μ hm ρ b c hb hc t ht v
  subst k
  exact disintegrate N T hm ρ hj h hb hc ht v

end Trial
end KS
