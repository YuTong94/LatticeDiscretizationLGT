import KSRefinement.TreeSpin
import KSRefinement.RayDerivative

/-!
# Taylor coefficients after choosing the site contributions

The comparison with the stored tensors only needs finitely supported
directions vanishing on the tree. The bounded logarithm space gives a
single radius and remainder bound for every physical truncation.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Axial Trial Block Grid Finset Filter Topology
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m l : ℕ}
  {Q : ShellChart A k} {Y : Q.Assignment} {s C R t D : ℝ}

structure BackgroundBounds (Y : Q.Assignment) (s C : ℝ) : Prop where
  pos : 0 < s
  nonneg : 0 ≤ C
  smooth : ∀ m l, l ∈ range 6 → ∀ x : LogField, ‖x‖ ≤ s →
    ContDiffAt ℝ (↑(cap l) + 1) (Y.backgroundRoot m l) x
  bound : ∀ m l, l ∈ range 6 → ∀ x : LogField, ‖x‖ ≤ s →
    ‖iteratedFDeriv ℝ (cap l + 1) (Y.backgroundRoot m l) x‖ ≤ C

def Assignment.Identifies (Y : Q.Assignment) (m : ℕ) (w : Jets) : Prop :=
  ∀ d : Iteration.Degree 5, ∀ x : LogField, LocalField x →
    (d.k.factorial:ℝ)⁻¹ * iteratedFDeriv ℝ d.k (Y.backgroundRoot m d.ell) 0 (fun _ => x) =
      Rooted.form S.positive 0 Cover.radius d.k (w d) (fun _ => x)

namespace BackgroundBounds
variable (h : BackgroundBounds Y s C)
include h

theorem along {x : LogField} (m : ℕ) (hl : l ∈ range 6) (hx : ‖x‖ ≤ s)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ContDiffAt ℝ (↑(cap l) + 1) (Y.backgroundRoot m l) (u • x) ∧
    |iteratedDerivWithin (cap l+1) (Y.coverRay m l (angles x)) (Set.Icc 0 1) u| ≤
      C * ‖x‖^(13-2*l) := by
  have hm : ‖u • x‖ ≤ s := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans hx
  have hs := h.smooth m l hl _ hm
  have he : cap l + 1 = 13-2*l := by unfold cap; rw [mem_range] at hl; omega
  refine ⟨hs,?_⟩
  rw [Y.background_ray,radial_derivative x hu (by push_cast; exact hs),← Real.norm_eq_abs,← he]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simp only [prod_const,card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (h.bound m l hl _ hm) (by positivity)

theorem segment_smooth {x : LogField} (m : ℕ) (hl : l ∈ range 6) (hx : ‖x‖ ≤ s) :
    ContDiffOn ℝ (↑(cap l) + 1) (Y.coverRay m l (angles x)) (Set.Icc 0 1) := by
  rw [Y.background_ray]
  intro u hu
  exact ((h.along m hl hx hu).1.comp u (contDiffAt_id.smul contDiffAt_const)).contDiffWithinAt

theorem segment_coefficient (H : CoverControl Y) (hc : ColorInvariant S.μ (A.atRatio m))
    {w : Jets} (hi : Y.Identifies m w) (hl : l ∈ range 6)
    (hr : 0 ≤ R) (z : Cover.Site) (U : Links) (p : ℕ) (hp : p ∈ range (cap l + 1)) (hn : p ≠ 0) :
    segmentJet (Y.coverRay m l (angles (cutField R z U))) p =
      nearTerm S.μ R U w z l p := by
  have hs := h.smooth m l hl 0 (by simpa using h.pos.le)
  rw [mem_range] at hp
  have hle : (p : WithTop ℕ∞) ≤ ↑(cap l) + 1 := by exact_mod_cast hp.le
  rw [Y.background_ray,radial_coefficient _ (hs.of_le hle),nearTerm,entryAt]
  split
  next hgood =>
    rw [near_form S.positive hr]
    exact hi ⟨l,p,hgood.1,hgood.2⟩ _ (cut_local R z U)
  next hbad =>
    rw [mem_range] at hl
    unfold cap at hp
    have he : p = 1 := by omega
    subst p
    rw [iteratedFDeriv_one_apply,H.first_zero hc l (hs.differentiableAt
      (le_add_self)),ContinuousLinearMap.zero_apply,mul_zero]

end BackgroundBounds
end KS.Tile.ShellChart
