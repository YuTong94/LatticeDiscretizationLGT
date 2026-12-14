import KSRefinement.WordParameter
import KSRefinement.TwistedIdentity
import KSRefinement.SmoothConstraint

/-!
# Constraint variations and their dependence on the background

The direction can itself depend continuously on the coarse field.
This includes the parallel-transported section.
-/
noncomputable section
namespace KS
open Axial Wilson Cover Cube Filter Topology

namespace Cube

theorem reference_continuous (s : ℕ) : Continuous (reference s) := by
  apply continuous_pi
  intro e
  unfold reference
  split
  · exact continuous_apply _
  exact continuous_const

end Cube

namespace Smooth

variable {P : Type} [TopologicalSpace P] {B : P → Links} {X Y : P → Coordinates} {p : P}

theorem chart_family (hb : Continuous B) (hx : Continuous X) (hy : Continuous Y) (s : ℕ) :
    Family (fun y t => realize s (B y) (X y + t • Y y)) p := by
  intro e
  have ha : Param (fun y t => X y e + t • Y y e) p :=
    Param.affine ((continuous_apply e).comp hx).continuousAt
      ((continuous_apply e).comp hy).continuousAt
  have hr : PathLink (fun y t => rotate (X y e + t • Y y e)) p :=
    ha.comp (show ContDiffAt ℝ 1 (fun x => (rotate x : Q)) _ from Flat.rotate_smooth 1 _)
  exact hr.mul (PathLink.const (((continuous_apply e).comp ((reference_continuous s).comp hb)).continuousAt))

theorem constraint_family (hb : Continuous B) (hx : Continuous X) (hy : Continuous Y)
    (hr : Axial.Regular 0 (B p)) (hz : X p = 0) (k : ℕ) (e : Edge) (i : Fin 3) :
    Param (fun y t => constraint k (B y) (X y + t • Y y) e i) p := by
  have he : Axial.Regular 0 (realize (2^k) (B p) (X p + (0:ℝ) • Y p)) := by
    rw [hz,zero_smul,zero_add,realize_zero]
    exact ref_regular (by positivity) hr le_rfl
  have hw := (chart_family (p := p) hb hx hy (2^k)).group k
    (fun j hj => Binary.total_group k he le_rfl (by simp) j hj.le)
  have hd : PathLink (fun y _ => B y e) p :=
    PathLink.const ((continuous_apply e).comp hb).continuousAt
  exact ((hw e).mul hd.inv).angle i

end Smooth

namespace Flat

def variation (k : ℕ) (B : Links) (X Y : Coordinates) (e : Edge) (i : Fin 3) :=
  deriv (fun t : ℝ => constraint k B (X + t • Y) e i) 0

theorem variation_section {B : Links} (hb : Axial.Regular 0 B) (k : ℕ)
    (Y : Coordinates) (e : Edge) (i : Fin 3) :
    variation k B 0 (twisted k B Y) e i = Y e i := by
  simp only [variation,zero_add]
  exact (hasDerivAt_pi.mp (twisted_rate hb k Y e) i).deriv

theorem variation_move (k : ℕ) (v : Site) (B : Links) (X Y : Coordinates) :
    variation k (Binary.translate v B) (moveBy ((2^k:ℕ) • v) X) (moveBy ((2^k:ℕ) • v) Y) =
      moveBy v (variation k B X Y) := by
  funext e i
  have he (t : ℝ) : moveBy ((2^k:ℕ) • v) X + t • moveBy ((2^k:ℕ) • v) Y =
      moveBy ((2^k:ℕ) • v) (X + t • Y) := rfl
  simp only [variation,he,constraint_move]
  rfl

end Flat
end KS
