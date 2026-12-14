import KSRefinement.TreeInputs
import KSRefinement.BlockCutoffs
import KSRefinement.RootAssignment

/-!
# The fixed geometry and the Gaussian trajectory of the coefficient induction

At each cutoff the quadratic tensor is supplied by the integrated
energy of the lifted microscopic slab, in independent tree coordinates.
Its comparison and the comparison of all linearized substitution
operators hold at the very same spatial exponent.
-/

noncomputable section
namespace KS.Block
open Iteration Rooted
open Cover (Component)
open SlabTime (Short)

structure Geometry (ι : Type) where
  c : ℝ
  s : ℕ
  d : ι × Bool → ℕ
  μ : ℝ
  short : Short c
  grouping : 2 ≤ s
  positive : 0 < μ
  reserve : μ < SlabTime.exponent c / 2

namespace Geometry
variable {ι : Type} (G : Geometry ι)

theorem scale : 0 < G.s := zero_lt_two.trans_le G.grouping

theorem decay : G.μ < SlabTime.exponent G.c :=
  G.reserve.trans (half_lt_self (SlabTime.exponent_pos G.short.1))

theorem strip : G.μ < Slab.decayRate G.c / 2 :=
  G.reserve.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)

def H := (comparing G.short.1 G.grouping G.d).coordinates G.positive G.strip

theorem compared : G.H.Compared :=
  (comparing G.short.1 G.grouping G.d).coordinates_compared _ _
    (close G.short.1 G.grouping G.d)

theorem diagonal_products (d : Degree 5) : ProductEstimate (G.s:ℝ) d (G.H.D d) :=
  G.H.products d

theorem diagonal_change (d : Degree 5) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i m (v : Space Component d),
      ‖G.H.D d (i,false) m v - G.H.D d (i,true) m v‖ ≤ K * (rate G.s)^m * ‖v‖ :=
  G.H.comparison G.compared d

def changeDegree {k : ℕ} (hk : k = 2) (v : Coeff Component 2) : Coeff Component k :=
  hk.symm ▸ v

theorem change_norm {k : ℕ} (hk : k = 2) (v : Coeff Component 2) :
    ‖changeDegree hk v‖ = ‖v‖ := by subst k; rfl

theorem change_sub {k : ℕ} (hk : k = 2) (v w : Coeff Component 2) :
    changeDegree hk v - changeDegree hk w = changeDegree hk (v-w) := by subst k; rfl

def gaussian (d : Degree 5) (hd : d.Gaussian) (a : ι × Bool) (m : ℕ) : Space Component d :=
  changeDegree hd.2 (SlabTime.sequence G.short G.scale G.positive G.decay G.d a m)

theorem gaussian_bound (d : Degree 5) (hd : d.Gaussian) :
    UniformRate 1 (G.gaussian d hd) := by
  obtain ⟨A,ha,hh⟩ := SlabTime.uniform G.short G.scale G.positive G.decay G.d
  exact ⟨A,ha,fun a m => (change_norm hd.2 _).trans_le (hh a m)⟩

theorem gaussian_change (d : Degree 5) (hd : d.Gaussian) :
    UniformRate (rate G.s) (fun a m =>
      G.gaussian d hd (a,false) m - G.gaussian d hd (a,true) m) := by
  obtain ⟨A,ha,hh⟩ := SlabTime.uniform_difference G.short G.scale G.positive G.decay G.reserve G.d
  refine ⟨A,ha,fun a m => ?_⟩
  simpa only [gaussian,change_sub,change_norm] using hh a m

end Geometry

/-- A common exponent can be fixed before the grouping ratio and
the two microscopic cutoffs are chosen. -/
def geometry {ι : Type} {s : ℕ} {c : ℝ} (hc : Short c) (hs : 2 ≤ s)
    (d : ι × Bool → ℕ) : Geometry ι where
  c := c
  s := s
  d := d
  μ := SlabTime.exponent c / 4
  short := hc
  grouping := hs
  positive := div_pos (SlabTime.exponent_pos hc.1) (by norm_num)
  reserve := by linarith only [SlabTime.exponent_pos hc.1]

end KS.Block
