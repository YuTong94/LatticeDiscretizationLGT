import KSRefinement.SymmetricArray
import KSRefinement.RayTaylor

/-!
# Identification of the diagonal in (15)

Along each bounded test field take the actual change in the two output
functions, split into contributions from the children in (13) or (14).
The field estimates characterize its degree-k Taylor tensor uniquely.
-/

noncomputable section
namespace KS.Rooted
open Envelope Iteration Finset

variable {ι Child L : Type} [Fintype Child] {r : L → ℕ} {μ s C : ℝ} {p J k : ℕ}

/-- A symmetric tensor representing one degree of the output along
each ray. Other coefficients may be present, including a constant. -/
def IsCoefficient (hμ : 0 < μ) (r : L → ℕ) (f : Ambient L → ℝ → ℝ) (v : Coeff L k) : Prop :=
  Symmetric v ∧ ∀ z, ∃ a, Expansion k (f z) a ∧ a k = (form hμ 0 r k v).diag z

namespace Hierarchy

variable (H : Hierarchy ι Child L r μ s C) (d : Degree J) (hp : 2 ≤ p)
    (a : ι) (m : ℕ)

def linearized (c : Child) (z : Ambient L) :=
  (H.estimate a m 0 (fun _ => c)).field hp z

/-- Evaluation on possibly different inputs. -/
theorem D_form (v : Coeff L d.k) (z : Fin d.k → Ambient L) :
    form H.decay 0 r d.k (H.D d a m v) z =
      s^((1:ℝ)-d.ell) * ∑ c, form H.decay p r d.k v
        (fun i => H.linearized hp a m c (z i)) := by
  rw [D_apply,map_smul,map_sum,ContinuousMultilinearMap.smul_apply,smul_eq_mul,
    ContinuousMultilinearMap.sum_apply]
  congr 1
  exact sum_congr rfl fun c _ =>
    (H.estimate a m 0 (fun _ => c)).substitute hp _ v z

theorem D_symm {v : Coeff L d.k} (hv : Symmetric v) :
    (form H.decay 0 r d.k (H.D d a m v)).Symm := by
  intro σ z
  rw [H.D_form d (show 2 ≤ 2 from le_rfl),H.D_form d (show 2 ≤ 2 from le_rfl)]
  congr 1
  exact sum_congr rfl fun c _ => (hv.form_symm H.decay 2 r) σ
    (fun i => H.linearized (p := 2) le_rfl a m c (z i))

def grouped (F : Child → Ambient L → ℝ → ℝ) (z : Ambient L) (t : ℝ) :=
  s^((1:ℝ)-d.ell) * ∑ c, F c z t

/-- The field comparison at one root implies a tensor identity.
Here G is evaluated with the degree-k and higher inputs removed. -/
theorem diagonal_identity {v w u : Coeff L d.k} (hv : Symmetric v)
    {F G : Child → Ambient L → ℝ → ℝ}
    (hw : IsCoefficient H.decay r (grouped (s := s) d F) w)
    (hu : IsCoefficient H.decay r (grouped (s := s) d G) u)
    (hc : ∀ z c, Remainder d.k (fun t => F c z t - G c z t -
      t^d.k * (form H.decay p r d.k v).diag (H.linearized hp a m c z))) :
    w = H.D d a m v + u := by
  apply sub_eq_iff_eq_add.mp
  refine symmetric_ext H.decay r ((hw.1.sub hu.1).form_symm H.decay 0 r)
    (H.D_symm d a m hv) ?_
  intro z
  obtain ⟨A,hA,hw'⟩ := hw.2 z
  obtain ⟨B,hB,hu'⟩ := hu.2 z
  have he := aggregate (s^((1:ℝ)-d.ell)) (F := fun c => F c z) (G := fun c => G c z)
    (D := fun c => (form H.decay p r d.k v).diag (H.linearized hp a m c z)) (hc z)
  have ht := coefficients hA hB he d.k le_rfl
  rw [if_pos rfl,hw',hu'] at ht
  rw [map_sub,Form.diag,ContinuousMultilinearMap.sub_apply,Form.diag,H.D_form d hp]
  exact sub_eq_iff_eq_add'.mpr ht

end Hierarchy
end KS.Rooted
