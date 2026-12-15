import KSRefinement.PeriodicDerivatives

/-!
# Finite support of cubic Taylor approximations

A period of side i+1 reads only logarithm coordinates at sites of
radius at most i. This support statement applies to every argument
of every mixed derivative, including repeated arguments.
-/
noncomputable section
namespace KS
open Axial Cover Rooted Grid Flat Smooth Filter Topology
open scoped Classical

namespace Axial

def basisField (e : Component) : LogField := lp.single ⊤ e 1

theorem basisField_norm (e : Component) : ‖basisField e‖ = 1 := by
  rw [basisField,lp.norm_single (by simp),norm_one]

def freeBasis (e : Component) : LogField := if onTree e.1 then 0 else basisField e

theorem freeBasis_le (e : Component) : ‖freeBasis e‖ ≤ 1 := by
  unfold freeBasis
  split
  · simp
  exact (basisField_norm e).le

def eraseLog (e : Component) : LogField →L[ℝ] LogField :=
  ContinuousLinearMap.id ℝ _ - (Rooted.proj e).smulRight (basisField e)

theorem eraseLog_apply (e : Component) (x : LogField) :
    eraseLog e x = x - x e • basisField e := rfl

theorem eraseLog_self (e : Component) : eraseLog e (freeBasis e) = 0 := by
  unfold freeBasis
  split
  · exact map_zero _
  rw [eraseLog_apply]
  simp [basisField,lp.single_apply_self]

theorem eraseLog_other (e f : Component) (hne : f ≠ e) (x : LogField) :
    eraseLog e x f = x f := by
  rw [eraseLog_apply]
  simp [basisField,Pi.single_apply,hne]

end Axial

namespace Tile.ShellChart
open Block Finset
variable {S : Schedule} {A : Interaction S} {k : ℕ} {Q : ShellChart A k}
  {Y : Q.Assignment} {m l i n : ℕ} {e : Component}

theorem signed_radius (i : ℕ) (x : Point (i+1) (i+1)) :
    size (signedSite x) ≤ i := by
  have h (a : ZMod (i+1)) : a.valMinAbs.natAbs ≤ i :=
    (ZMod.natAbs_valMinAbs_le a).trans (by omega)
  exact point_le (h _) (h _) (h _)

theorem erase_periodic (he : i < Cover.radius e) (x : LogField) :
    cubeInput i (eraseLog e x) = cubeInput i x := by
  unfold cubeInput Box.periodic
  congr 1
  funext z a
  apply congrArg Cube.rotate
  funext j
  apply eraseLog_other
  intro h
  have hl : Cover.radius ((signedSite (z-0),a),j) ≤ i := signed_radius _ _
  exact (not_le.mpr he) (h ▸ hl)

theorem Assignment.support (hs : ContDiffAt ℝ n (Y.approximant m l i) 0)
    (z : Fin n → Component) (hz : i < Rooted.radius Cover.radius z) :
    iteratedFDeriv ℝ n (Y.approximant m l i) 0 (freeBasis ∘ z) = 0 := by
  obtain ⟨j,hj⟩ : ∃ j, i < Cover.radius (z j) := by
    by_contra! h
    exact not_le.mpr hz (Finset.sup_le_iff.mpr fun j _ => h j)
  let L := eraseLog (z j)
  have he : Y.approximant m l i ∘ L = Y.approximant m l i := by
    funext x
    exact congrArg (fun U => Y.outputRoot m U 0 l) (erase_periodic hj x)
  have hd := iterated_linear_at L (x := 0)
    (f := Y.approximant m l i) (by rw [map_zero]; exact hs) (freeBasis ∘ z)
  rw [he,map_zero] at hd
  rw [hd]
  exact ContinuousMultilinearMap.map_coord_zero _ j (eraseLog_self _)


open Real Decay

/-- Each tuple of derivatives can be read by point probes. If its farthest
coordinate is at radius R > 0, the torus of side R contributes zero. -/
theorem CoverControl.leg_decay (H : CoverControl Y) {s : ℝ} {u : ℕ → ℝ}
    (hs : 0 < s) (hu : Subexponential u) (hb : PeriodicBounds Y 14 s u) :
    ∃ b : KernelCost, ∀ m l, l ∈ range 6 → ∀ n ≤ 13, ∀ z : Fin n → Component,
      |iteratedFDeriv ℝ n (Y.backgroundRoot m l) 0 (freeBasis ∘ z)| ≤
        b.size * exp (-b.rate * Rooted.radius Cover.radius z) := by
  obtain ⟨r,hr,a,h⟩ := H.convergence (n := 13) hs hu hb
  have h₁ := mul_nonneg a.nonneg (exp_pos a.rate).le
  have h₂ := add_nonneg a.nonneg (hu.nonneg 0)
  refine ⟨⟨a.rate,a.size * exp a.rate + (a.size+u 0),a.pos,add_nonneg h₁ h₂⟩,?_⟩
  intro m l hl n hn z
  have hz : ∀ j, ‖(freeBasis ∘ z) j‖ ≤ 1 := fun j => freeBasis_le _
  obtain ⟨hf,h₀⟩ := h m l hl 0 (by simpa using hr.le)
  rw [← Real.norm_eq_abs]
  cases heq : Rooted.radius Cover.radius z with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,exp_zero,mul_one]
    exact (hf.apply hn hz).trans (le_add_of_nonneg_left h₁)
  | succ i =>
    have hg := (hb m l hl i 0 (by simpa using hs)).lower (show n ≤ 14 by omega)
    have hp := (h₀ i).lower hn
    have he := iteratedFDeriv_add_apply' hp.smooth hg.smooth
    simp only [sub_add_cancel] at he
    rw [he,ContinuousMultilinearMap.add_apply,Y.support hg.smooth z (by omega),add_zero]
    refine (hp.apply le_rfl hz).trans ?_
    change _ ≤ (a.size * exp a.rate + (a.size+u 0)) * exp (-a.rate * ((i+1:ℕ):ℝ))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₂)
      (exp_pos _).le)
    rw [mul_assoc,← exp_add,Nat.cast_succ]
    exact le_of_eq (by ring_nf)

end Tile.ShellChart
end KS
