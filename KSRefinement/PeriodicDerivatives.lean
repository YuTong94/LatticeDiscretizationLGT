import KSRefinement.ParameterSource

/-!
# Background derivative bounds for all six stationary coefficients

The five positive orders use the physical loop formula. Order zero
uses the stationary redistribution. Only the convergence of the
normalized derivatives to the proposed output tensors is required
for matching the stationary assignment.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)


open Finset

theorem positive_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧ ∀ m j i x, ‖x‖ < s →
      AtBound n (Q.stationaryAssignment.approximant m (j+1) i) x (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.origin_derivatives hA n
  obtain ⟨b,hb,v,hv,hq⟩ := Q.gram_root_derivatives n
  obtain ⟨c,hc,w,hw,hr⟩ := Q.source_derivatives hA n
  have hd := (hu.add hv).add hw
  refine ⟨min (min a b) (min c (Q.P.σ/2/12)),lt_min (lt_min ha hb)
    (lt_min hc Q.small_cube),_,hd,fun m j i x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (lt_min_iff.mp hx).1
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp (lt_min_iff.mp hx).2
  let G (y : LogField) := if j = 0 then gramRoot k (cubeInput i y) 0 else 0
  have hG : AtBound n G x (v i) := by
    unfold G
    split
    · exact (hq i x h₂).2 0
    exact AtBound.const (by rw [norm_zero]; exact hv.nonneg _)
  have he := ((hp m j i x h₁ 0).add hG).add (hr m j i x h₃ 0)
  have ht : |((2:ℝ)^k)⁻¹ ^ j| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  refine ((he.smul (((2:ℝ)^k)⁻¹ ^ j)).mono
    (mul_le_of_le_one_left (hd.nonneg i) ht)).congr ?_
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds h₄)] with y hy
  change Q.stationaryAssignment.outputRoot m (cubeInput i y) 0 (j+1) = _
  rw [stationaryAssignment,compensated_succ,Q.output_succ (Q.cube_near (x := y) i (le_of_lt hy))]
  rfl

theorem periodic_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
      PeriodicBounds Q.stationaryAssignment n s u := by
  obtain ⟨a,ha,u,hu,h₀⟩ := Q.classical_derivatives hA n
  obtain ⟨b,hb,v,hv,h₁⟩ := Q.positive_derivatives hA n
  refine ⟨min a b,lt_min ha hb,_,hu.max hv,fun m l _ i x hx => ?_⟩
  cases l with
  | zero => exact (h₀ m i x (lt_min_iff.mp hx).1).mono (le_max_left ..)
  | succ j => exact (h₁ m j i x (lt_min_iff.mp hx).2).mono (le_max_right ..)

theorem background_estimate (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s C, BackgroundBounds Q.stationaryAssignment s C := by
  obtain ⟨H⟩ := Q.stationary_control hA ha
  obtain ⟨_,hs,_,hu,h⟩ := Q.periodic_derivatives hA 14
  exact H.background_bounds hs hu h

def PeriodicIdentities : Prop :=
  ∀ m, m = 0 ∨ k = S.k →
    Q.stationaryAssignment.PeriodicMatching m (A.atRatio (m+k))

theorem stationary_iff (hA : A.Regular) (ha : Q.R.Adequate) :
    Q.StationaryTensors ↔ Q.PeriodicIdentities := by
  obtain ⟨H⟩ := Q.stationary_control hA ha
  obtain ⟨_,hs,_,hu,h⟩ := Q.periodic_derivatives hA 14
  refine ⟨?_,Q.stationary_tensors hA ha hs hu h⟩
  rintro ⟨_,_,_,h₁⟩ m hm
  exact (H.periodic_iff hs hu h).mpr (h₁ m hm)

theorem matches_of_periodic (hA : A.Regular) (ha : Q.R.Adequate)
    (hm : Q.PeriodicIdentities) : Q.Matches :=
  Q.matches_of_stationary hA ha ((Q.stationary_iff hA ha).mpr hm)

end KS.Tile.ShellChart
