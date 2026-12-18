import KSRefinement.CanonicalArray

/-!
# Compatibility of the diagonal transport with a change of weight

The linear Gaussian lift of a growing test field does not use the
exponential weight. Evaluation on arbitrary probes proves compatibility
for each child, with no loss from the summation over child roots.
-/
noncomputable section
namespace KS.Rooted.LiftBound
open Cover Axial
open scoped Classical
variable {μ ν a b C D : ℝ} {P : Component → Component → ℝ} {n : ℕ}
  {v w : Coeff Component n}

theorem same (h : LiftBound Cover.radius μ a C P) (g : LiftBound Cover.radius ν b D P)
    (hn : 0 < n) (hv : SameTensor Cover.radius μ ν v w) :
    SameTensor Cover.radius μ ν ((h.rows hn).op v) ((g.rows hn).op w) := by
  apply SameTensor.of_forms h.decay g.decay
  ext x
  rw [h.substitute (p := 2) le_rfl,g.substitute (p := 2) le_rfl,hv.forms h.decay g.decay]
  rfl

theorem field_tree (h : LiftBound Cover.radius μ a C P)
    (ht : ∀ i j : Component, onTree j.1 → P i j = 0)
    {e : Component} (he : onTree e.1) :
    h.field (p := 2) le_rfl (basisField e) = 0 := by
  apply lp.ext
  funext i
  have hz : (fun j => P i j * basisField e j) = fun _ => 0 := by
    funext j
    by_cases hj : j = e
    · rw [hj,ht i e he,zero_mul]
    rw [basisField,lp.single_apply_ne _ _ _ hj,mul_zero]
  change component 2 Cover.radius P (basisField e) i = 0
  rw [component,hz,tsum_zero,mul_zero]

theorem canonical (h : LiftBound Cover.radius μ a C P) (hn : 0 < n)
    (ht : ∀ i j : Component, onTree j.1 → P i j = 0) (hv : Symmetric v) :
    Canonical ((h.rows hn).op v) := by
  constructor
  · intro σ z
    apply mul_right_cancel₀ (inv_ne_zero (weight_pos μ (Rooted.radius Cover.radius) z).ne')
    have he : weight μ (Rooted.radius Cover.radius) (z ∘ σ) =
        weight μ (Rooted.radius Cover.radius) z := by rw [weight,weight,radius_perm]
    rw [← he,← probe h.decay,he,← probe h.decay,h.substitute (p := 2) le_rfl,
      h.substitute (p := 2) le_rfl]
    exact hv.form_symm h.decay 2 Cover.radius σ (fun i => h.field le_rfl (basisField (z i)))
  intro z i hi
  apply mul_right_cancel₀ (inv_ne_zero (weight_pos μ (Rooted.radius Cover.radius) z).ne')
  rw [zero_mul,← probe h.decay,h.substitute (p := 2) le_rfl]
  exact ContinuousMultilinearMap.map_coord_zero _ i (h.field_tree ht hi)

end KS.Rooted.LiftBound

namespace KS.Block.Schedule
open Iteration Axial Rooted Cover
open scoped Classical
variable (S : Schedule) {ν : ℝ}

def withWeight (hv : 0 < ν) (hl : ν ≤ S.μ) : Schedule :=
  { S with μ := ν, positive := hv, reserve := hl.trans_lt S.reserve }

theorem same_diagonal (hv : 0 < ν) (hl : ν ≤ S.μ) (d : Degree 5)
    (a : Endpoint) (m : ℕ) {v w : Space Component d}
    (h : SameTensor Cover.radius S.μ ν v w) :
    SameTensor Cover.radius S.μ ν (S.G.H.D d a m v)
      ((S.withWeight hv hl).G.H.D d a m w) := by
  rw [Hierarchy.D_apply,Hierarchy.D_apply]
  refine SameTensor.smul (SameTensor.sum _ fun i _ => ?_) _
  exact LiftBound.same (S.G.H.estimate a m 0 (fun _ => i))
    ((S.withWeight hv hl).G.H.estimate a m 0 (fun _ => i))
    (zero_lt_two.trans_le d.minDeg) h

theorem canonical_diagonal (d : Degree 5) (a : Endpoint) (m : ℕ) {v : Space Component d}
    (h : Symmetric v) : Canonical (S.G.H.D d a m v) := by
  rw [Hierarchy.D_apply]
  refine Canonical.smul (Canonical.sum _ fun c _ => ?_) _
  refine LiftBound.canonical (S.G.H.estimate a m 0 (fun _ => c))
    (zero_lt_two.trans_le d.minDeg) ?_ h
  intro i j hj
  exact ite_eq_left hj

theorem reweight_diagonal (hv : 0 < ν) (hl : ν ≤ S.μ) (d : Degree 5)
    (a : Endpoint) (m : ℕ) (v : Space Component d) :
    reweight Cover.radius hl d.k (S.G.H.D d a m v) =
      (S.withWeight hv hl).G.H.D d a m (reweight Cover.radius hl d.k v) :=
  reweight_eq (S.same_diagonal hv hl d a m (reweight_same _ hl v)) hl

end KS.Block.Schedule
