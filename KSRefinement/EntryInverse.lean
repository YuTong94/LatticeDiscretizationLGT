import KSRefinement.EntryBound

/-!
# Subexponential bounds for the derivatives of a matrix inverse

The starting estimate is a uniform bound for the entries of the inverse
at the point of differentiation. The determinant is used only to prove
smoothness and the first derivative identity.
-/
noncomputable section
namespace KS.Smooth
open Finset Decay Filter Topology
open scoped Matrix
variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [DecidableEq I]
  {x : E} {M : E → Matrix I I ℝ} {C D d : ℝ} {n : ℕ}

def inverseCost (d C D : ℝ) : ℕ → ℝ
  | 0 => D
  | n+1 =>
    let F := inverseCost d C D n
    max D (productCost n d (productCost n d F C) F)

theorem inverseCost_nonneg (hd : 0 ≤ d) (hc : 0 ≤ C) (hh : 0 ≤ D) (n : ℕ) :
    0 ≤ inverseCost d C D n := by
  induction n with
  | zero => exact hh
  | succ n ih =>
    exact le_max_of_le_right (productCost_nonneg n hd (productCost_nonneg n hd ih hc) ih)

theorem Subexponential.inverseCost {u v w : ℕ → ℝ}
    (hu : Subexponential u) (hv : Subexponential v) (hw : Subexponential w) (n : ℕ) :
    Subexponential (fun i => Smooth.inverseCost (u i) (v i) (w i) n) := by
  induction n with
  | zero => exact hw
  | succ n ih => exact hw.max (hu.productCost (hu.productCost ih hv n) ih n)

theorem EntryBound.inverse (h : EntryBound n M x C)
    (hi : (M x).det ≠ 0) (hd : 0 ≤ D) (hb : ∀ i j, ‖(M x)⁻¹ i j‖ ≤ D) :
    EntryBound n (fun y => (M y)⁻¹) x (inverseCost (Fintype.card I) C D n) := by
  induction n with
  | zero =>
    refine ⟨hd,fun i j => AtBound.zero ?_ (hb i j)⟩
    simpa using inv_smooth_entry (fun i j => (h.entry i j).smooth) hi i j
  | succ n ih =>
    have hg := ih (h.lower (Nat.le_succ n))
    refine ⟨inverseCost_nonneg (by positivity) h.nonneg hd _,fun i j =>
      AtBound.succ (inv_smooth_entry (fun a b => (h.entry a b).smooth) hi i j) (hb i j)
        (productCost_nonneg n (by positivity)
          (productCost_nonneg n (by positivity) hg.nonneg h.nonneg) hg.nonneg) fun u hu => ?_⟩
    have hh := ((hg.mul (h.dir hu)).mul hg).neg
    suffices he : matDir (fun y => (M y)⁻¹) u =ᶠ[𝓝 x]
        (fun y => -((M y)⁻¹ * matDir M u y * (M y)⁻¹)) from (hh.congr he).entry i j
    have hs := h.lower (show 1 ≤ n+1 by omega)
    have he : ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ (↑(1 : ℕ)) (fun z => M z i j) y :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        (hs.entry i j).smooth.eventually (by simp)
    filter_upwards [he,(det_smooth (fun i j => (hs.entry i j).smooth)).continuousAt.eventually_ne hi]
      with y hy he'
    exact matDir_inv hy he' u

theorem EntryBound.inverse_rows {Z : Type} [PseudoMetricSpace Z] {p : I → Z} {η : ℝ}
    (h : EntryBound n M x C) (hi : (M x).det ≠ 0)
    (he : 0 ≤ η) (hd : 0 ≤ D) (hb : ExpRows p p η D (M x)⁻¹) :
    EntryBound n (fun y => (M y)⁻¹) x (inverseCost (Fintype.card I) C D n) := by
  refine h.inverse hi hd fun i j => ?_
  rw [Real.norm_eq_abs]
  exact (single_le_sum (f := fun j => |(M x)⁻¹ i j|) (fun _ _ => abs_nonneg _)
    (mem_univ j)).trans (hb.plain he i)

end KS.Smooth
