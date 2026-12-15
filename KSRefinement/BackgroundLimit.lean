import KSRefinement.StationaryCover
import KSRefinement.InteriorLimit

/-!
# Background jets on the covering lattice from finite cubic periods

For the Taylor remainder the finite-torus problem can lose powers of
the volume. Exponential comparison of the coefficients themselves is
enough to recover common derivative bounds for the limiting functions.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Axial Trial Block Grid Finset Filter Topology
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m l : ℕ}
  {Q : ShellChart A k} {Y : Q.Assignment} {s C R t D : ℝ}

open Decay Smooth Box Real
variable {n : ℕ} {u : ℕ → ℝ}

def Assignment.approximant (Y : Q.Assignment) (m l i : ℕ) (x : LogField) :=
  Y.periodicRoot m l (angles x) i

def PeriodicBounds (Y : Q.Assignment) (n : ℕ) (s : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ m l, l ∈ range 6 → ∀ i x, ‖x‖ < s → AtBound n (Y.approximant m l i) x (u i)

namespace CoverControl
variable (H : CoverControl Y)

theorem successive (m : ℕ) (hl : l ∈ range 6) (i : ℕ) (x : LogField)
    (hx : ‖x‖ ≤ H.radius/12) :
    ‖Y.approximant m l (i+1) x - Y.approximant m l i x‖ ≤
      H.cost.size * exp (-(H.cost.rate/2)*i) := by
  have hz : Box.Fits (i+1+1) (i+1+1) ((i:ℝ)/2) := by
    constructor <;> push_cast <;> linarith
  have hy : Box.Fits (i+1) (i+1) ((i:ℝ)/2) := by
    constructor <;> push_cast <;> linarith
  have hv := angles_small hx
  rw [Real.norm_eq_abs,show -(H.cost.rate/2)*(i:ℝ) = -H.cost.rate*(i/2:ℝ) by ring]
  exact H.compare _ _ _ _ m _ _ (hv.regular 0) (hv.regular 0) 0 0 _ (by positivity) hz hy
    (periodic_match hz hy 0 0 (fun _ _ => rfl)) l hl

include H in
theorem convergence (hs : 0 < s) (hu : Subexponential u)
    (hb : PeriodicBounds Y (n+1) s u) :
    ∃ r : ℝ, 0 < r ∧ ∃ a : KernelCost, ∀ m l, l ∈ range 6 → ∀ x, ‖x‖ ≤ r →
      AtBound n (Y.backgroundRoot m l) x (a.size+u 0) ∧
      ∀ i : ℕ, AtBound n (fun y => Y.backgroundRoot m l y - Y.approximant m l i y) x
        (a.size * exp (-a.rate*i)) := by
  let R := min s (H.radius/12)
  have hr : 0 < R := lt_min hs (div_pos H.small (by norm_num))
  let c : KernelCost := ⟨H.cost.rate/2,H.cost.size,half_pos H.cost.pos,H.cost.nonneg⟩
  obtain ⟨a,h⟩ := interior_limit (E := LogField) n c (half_lt_self hr) hu
  refine ⟨R/2/2,half_pos (half_pos hr),a,?_⟩
  intro m l hl x hx
  refine h (Y.approximant m l) (Y.backgroundRoot m l)
    (fun i y hy => hb m l hl i y (hy.trans_le (min_le_left ..)))
    (fun i y hy => H.successive m hl i y (hy.le.trans (min_le_right ..))) ?_ x
    (hx.trans_lt (half_lt_self (half_pos hr)))
  intro y hy
  exact H.limit (angles_small (hy.le.trans (min_le_right ..))) m hl

include H in
theorem background_bounds (hs : 0 < s) (hu : Subexponential u) (hb : PeriodicBounds Y 14 s u) :
    ∃ r C : ℝ, BackgroundBounds Y r C := by
  obtain ⟨r,hr,a,h⟩ := H.convergence (n := 13) hs hu hb
  refine ⟨r,a.size+u 0,hr,add_nonneg a.nonneg (hu.nonneg _),?_,?_⟩
  · intro m l hl x hx
    have hk : cap l + 1 ≤ 13 := by unfold cap; omega
    simpa only [Nat.cast_add,Nat.cast_one] using ((h m l hl x hx).1.lower hk).smooth
  intro m l hl x hx
  exact (h m l hl x hx).1.estimate _ (by unfold cap; omega)

end CoverControl
end KS.Tile.ShellChart
