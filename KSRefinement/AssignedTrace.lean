import KSRefinement.AssignedSteps
import KSRefinement.LocalizedTrace

/-!
# The trace comparison from background tensors

The microscopic Taylor bound and the grouped Taylor bound can have
different constants. Their maximum works in the grouped trace proof.
-/
noncomputable section
namespace KS
open Tile Trial Flat Block Grid Filter
open scoped Classical
set_option synthInstance.maxSize 1024


def Trial.Segment.enlarge {μ t D H F a : ℝ} {U : Axial.Links} {v : Jets} {z : Cover.Site}
    {l : ℕ} (s : Segment μ t D U v z l F a) (ht : 0 < t) (hd : D ≤ H) :
    Segment μ t H U v z l F a where
  R := s.R
  ν := s.ν
  f := s.f
  radius := s.radius
  local_radius := s.local_radius
  localize := s.localize.trans (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le)
  smooth := s.smooth
  value := s.value
  coefficients := s.coefficients
  derivative u hu := (s.derivative u hu).trans
    (mul_le_mul_of_nonneg_right hd (pow_nonneg (Trial.displacement_nonneg ht) _))

def Tile.SeedData.enlarge {N T i : ℕ} [NeZero N] [NeZero T] {p : PhysicalParameters N}
    {μ c C δ D H : ℝ} {v : ℕ → Jets}
    (h : SeedData p T i μ v c C δ D) (hd : D ≤ H) : SeedData p T i μ v c C δ H where
  P := h.P
  constant := h.constant
  profile := h.profile
  rooted U hu := by
    obtain ⟨F,he,hs⟩ := h.rooted U hu
    refine ⟨F,he,fun z l hl => ?_⟩
    obtain ⟨s⟩ := hs z l hl
    exact ⟨s.enlarge (div_pos (mul_pos p.coupling_pos p.length_pos) (Real.exp_pos _)) hd⟩

namespace PhysicalParameters
variable {N T : ℕ} [NeZero N] [NeZero T] (p : PhysicalParameters N)
  {S : Schedule} {F : Interaction S} {c B q K D : ℝ} {γ : List Wilson.Rectangle}

theorem assigned_trace {i₀ : ℕ} {C δ H : ℝ}
    (hf : F.Regular)
    (hs : ∀ m, ColorInvariant S.μ (F.atRatio m))
    (hk : SufficientGroup S.c S.k)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hH : 0 ≤ H)
    (seed : ∀ n ≥ i₀, ∀ w, w = c ∨ w = preliminaryWidth (charts F hf) c →
      Nonempty (SeedData p T n S.μ F.atRatio w C δ H))
    (hy : ∀ k, 0 < k → k ≤ S.k → (charts F hf k).Matches)
    (hw : p.model.Success T γ F (p.G*p.L) c (preliminaryWidth (charts F hf) c) B q K D)
    (hc : 0 < c) (hB : 0 ≤ B) (hq : 0 < q)
    (basis : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ := by
  obtain ⟨n,E,_,h⟩ := assigned_steps N hf hs hy (mul_pos p.coupling_pos p.length_pos) hc
  refine p.localized_trace (i₀ := max i₀ n) (H := max H E) hf hs hk hC hδ
    (hH.trans (le_max_left ..)) ?_ ?_ ?_ hw hc hB hq basis
  · intro j hj w hw'
    obtain ⟨hseed⟩ := seed j ((le_max_left ..).trans hj) w hw'
    exact ⟨hseed.enlarge (le_max_left ..)⟩
  · intro i j hj hij hi
    exact h j ((le_max_right ..).trans hj) i hij hi.le T 0 (.inl rfl) _ (le_max_right ..)
  intro j hj m
  exact h j ((le_max_right ..).trans hj) _ (Nat.lt_add_of_pos_right S.steps) le_rfl T m
    (.inr (Nat.add_sub_cancel_left _ _)) _ (le_max_right ..)

end PhysicalParameters
end KS
