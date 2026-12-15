import KSRefinement.TreeAmbient

/-!
# The missing degree one

Conjugation by the identity and three half turns has zero sum in the
adjoint representation. Invariance near zero therefore forces the
first derivative on the whole bounded field space to vanish.
-/
noncomputable section
namespace KS
open Cube Wilson Hamiltonian

namespace Axial

def halfSpin (i : Fin 3) : SU2 := ⟨axisQ i,by
  simpa [circle] using circle_unit i Real.pi⟩

theorem no_fixed_color (a : Color) :
    a + transport (halfSpin 0) a + transport (halfSpin 1) a +
      transport (halfSpin 2) a = 0 := by
  apply embed_injective
  simp only [map_add,map_zero,embed_transport,adj,← unitary.coe_inv]
  have hh := congrArg (fun q : Quaternion ℝ => q.re) (embed_skew a)
  simp only [Quaternion.star_re,Quaternion.neg_re] at hh
  have hr : (embed a).re = 0 := by linarith only [hh]
  change embed a + axisQ 0 * embed a * star (axisQ 0) +
      axisQ 1 * embed a * star (axisQ 1) + axisQ 2 * embed a * star (axisQ 2) = (0 : Quaternion ℝ)
  ext <;> simp [axisQ,hr,Quaternion.mul_re,Quaternion.mul_imI,Quaternion.mul_imJ,
    Quaternion.mul_imK] <;> ring_nf <;> rfl

def spinField (a : SU2) (x : LogField) : LogField :=
  ⟨fun e => transport a (angles x e.1) e.2,memℓp_infty ⟨6*‖x‖,by
    rintro _ ⟨e,rfl⟩
    exact (norm_le_pi_norm _ e.2).trans ((transport_norm _ _).trans
      (mul_le_mul_of_nonneg_left (angles_small (x := x) le_rfl e.1) (by norm_num)))⟩⟩

theorem spinField_smul (a : SU2) (x : LogField) (t : ℝ) :
    angles (t • spinField a x) = fun e => transport a (angles (t • x) e) := by
  funext e
  exact (map_smul (transportL a) t (angles x e)).symm

theorem no_fixed_field (x : LogField) :
    x + spinField (halfSpin 0) x + spinField (halfSpin 1) x + spinField (halfSpin 2) x = 0 := by
  apply lp.ext
  funext e
  exact congrFun (no_fixed_color (angles x e.1)) e.2

end Axial

namespace Tile.ShellChart
open Axial Trial Block Filter Topology
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m l : ℕ}
  {Q : ShellChart A k} {Y : Q.Assignment} {s C : ℝ}

def Assignment.backgroundRoot (Y : Q.Assignment) (m l : ℕ) (x : LogField) : ℝ :=
  Y.coverRoot m l (angles x)

theorem Assignment.background_ray (Y : Q.Assignment) (m l : ℕ) (x : LogField) :
    Y.coverRay m l (angles x) = fun u => Y.backgroundRoot m l (u • x) := rfl

theorem CoverControl.first_zero (H : CoverControl Y)
    (hc : ColorInvariant S.μ (A.atRatio m)) (l : ℕ)
    (hf : DifferentiableAt ℝ (Y.backgroundRoot m l) 0) :
    fderiv ℝ (Y.backgroundRoot m l) 0 = 0 := by
  let f := Y.backgroundRoot m l
  have h (x : LogField) : deriv (fun u : ℝ => f (u • x)) 0 = fderiv ℝ f 0 x := by
    have hg : HasFDerivAt f (fderiv ℝ f 0) ((0:ℝ) • x) := by
      rw [zero_smul]
      exact hf.hasFDerivAt
    simpa only [Function.comp_def,one_smul] using
      (hg.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).smul_const x)).deriv
  ext x
  have h₀ : ∀ᶠ t : ℝ in 𝓝 0, ‖t • x‖ ≤ H.radius/12 :=
    (continuousAt_id.smul continuousAt_const).norm.eventually
      (ge_mem_nhds (by simpa using div_pos H.small (by norm_num : (0:ℝ) < 12)))
  have hi (a : SU2) : fderiv ℝ f 0 (spinField a x) = fderiv ℝ f 0 x := by
    rw [← h,← h]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [h₀] with t ht
    change Y.coverRoot m l (angles (t • spinField a x)) = _
    rw [spinField_smul]
    exact H.color hc a (angles_small ht) l
  have he := congrArg (fderiv ℝ f 0) (no_fixed_field x)
  rw [map_add,map_add,map_add,hi,hi,hi,map_zero] at he
  change fderiv ℝ f 0 x = 0
  linarith only [he]

end Tile.ShellChart

end KS
