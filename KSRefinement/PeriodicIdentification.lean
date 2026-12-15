import KSRefinement.BackgroundLimit

/-!
# Testing the retained tensor identities on finite cubic tori

The limiting derivative is uniquely determined by the periodic
derivatives. Only finite support directions in the axial gauge occur
in the test. There is no interchange of a formal expansion and an
unverified limit.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Axial Trial Block Grid Finset Filter Topology
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m l : ℕ}
  {Q : ShellChart A k} {Y : Q.Assignment} {s C R t D : ℝ}

open Decay Smooth Real
variable {v : Jets} {u : ℕ → ℝ}

def Assignment.PeriodicMatching (Y : Q.Assignment) (m : ℕ) (v : Jets) : Prop :=
  ∀ d : Iteration.Degree 5, ∀ x : LogField, LocalField x →
    Tendsto (fun i => (d.k.factorial:ℝ)⁻¹ *
      iteratedFDeriv ℝ d.k (Y.approximant m d.ell i) 0 (fun _ => x)) atTop
      (𝓝 (Rooted.form S.positive 0 Cover.radius d.k (v d) (fun _ => x)))

namespace CoverControl
variable (H : CoverControl Y)
include H

theorem derivative_limit (hs : 0 < s) (hu : Subexponential u) (hb : PeriodicBounds Y 14 s u)
    (m : ℕ) (hl : l ∈ range 6) (p : ℕ) (hp : p ≤ 13) :
    Tendsto (fun i => iteratedFDeriv ℝ p (Y.approximant m l i) 0) atTop
      (𝓝 (iteratedFDeriv ℝ p (Y.backgroundRoot m l) 0)) := by
  obtain ⟨r,hr,a,h⟩ := H.convergence (n := 13) hs hu hb
  have h₀ := (h m l hl 0 (by simpa using hr.le)).2
  have ht : Tendsto (fun i : ℕ => a.size * exp (-a.rate*i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr a.pos))).const_mul a.size
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht
  have hd := ((hb m l hl i 0 (by simpa using hs)).lower (show p ≤ 14 by omega)).smooth
  have he := iteratedFDeriv_add_apply' ((h₀ i).lower hp).smooth hd
  simp only [sub_add_cancel] at he
  rw [norm_sub_rev,he,add_sub_cancel_right]
  exact (h₀ i).estimate _ hp

theorem periodic_iff (hs : 0 < s) (hu : Subexponential u) (hb : PeriodicBounds Y 14 s u) :
    Y.PeriodicMatching m v ↔ Y.Identifies m v := by
  have ht (d : Iteration.Degree 5) (x : LogField) :
      Tendsto (fun i => (d.k.factorial:ℝ)⁻¹ *
        iteratedFDeriv ℝ d.k (Y.approximant m d.ell i) 0 (fun _ => x)) atTop
        (𝓝 ((d.k.factorial:ℝ)⁻¹ * iteratedFDeriv ℝ d.k (Y.backgroundRoot m d.ell) 0
          (fun _ => x))) := by
    have := d.budget
    have := d.minDeg
    have hd := H.derivative_limit hs hu hb m (l := d.ell) (mem_range.mpr (by omega)) d.k
      (by omega)
    exact (hd.eval_const (fun _ => x)).const_mul _
  constructor
  · exact fun h d x hx => tendsto_nhds_unique (ht d x) (h d x hx)
  intro h d x hx
  rw [← h d x hx]
  exact ht d x

end CoverControl

theorem stationary_tensors (Q : ShellChart A k) (hA : A.Regular) (ha : Q.R.Adequate)
    (hs : 0 < s) (hu : Subexponential u) (hb : PeriodicBounds Q.stationaryAssignment 14 s u)
    (hm : ∀ m, m = 0 ∨ k = S.k →
      Q.stationaryAssignment.PeriodicMatching m (A.atRatio (m+k))) :
    Q.StationaryTensors := by
  obtain ⟨H⟩ := Q.stationary_control hA ha
  obtain ⟨r,C,hh⟩ := H.background_bounds hs hu hb
  exact ⟨r,C,hh,fun m h => (H.periodic_iff hs hu hb).mp (hm m h)⟩

end KS.Tile.ShellChart
