import KSRefinement.InteriorSlope

/-!
# Jacobian comparisons by matched directional differences

Use the same perturbing vector on both lattices, restricted by the
partial permutation on the first. The interior discrepancy of the
arguments is then constant along the entire comparison segment.
-/
noncomputable section
namespace KS.Decay
open Smooth Real Finset Set Flat
open scoped Classical Matrix

variable {I J Z W : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [PseudoMetricSpace Z] [PseudoMetricSpace W]
  {p : I → Z} {q : J → W} {z : Z} {y : W} {R η C D E δ : ℝ}
  {f : (I → ℝ) → I → ℝ} {g : (J → ℝ) → J → ℝ}
  {A : (I → ℝ) → Matrix I I ℝ} {B : (J → ℝ) → Matrix J J ℝ}
  {x u : I → ℝ} {w : J → ℝ} {t : ℝ}

structure SlopeAt (f : (I → ℝ) → I → ℝ) (A : (I → ℝ) → Matrix I I ℝ)
    (x : I → ℝ) (D : ℝ) : Prop where
  first : HasFDerivAt f (Matrix.toLin' (A x)).toContinuousLinearMap x
  second : ∀ u : I → ℝ, ‖u‖ ≤ 1 → AtBound 1 (fun v => A v *ᵥ u) x D

theorem SlopeAt.of_bound (hf : AtBound 2 f x D) : SlopeAt f (jacobian f) x D := by
  refine ⟨jacobian_rate (hf.smooth.differentiableAt (by simp)),fun u hu => ?_⟩
  simpa only [jacobian_apply,fixedDir] using! (hf.fixedDir_le (n := 1) hu)

theorem SlopeAt.line (h : SlopeAt f A (x+t • u) D) :
    HasDerivAt (fun r : ℝ => f (x+r • u)) (A (x+t • u) *ᵥ u) t := by
  have hl : HasDerivAt (fun r : ℝ => x+r • u) u t := by
    simpa using ((hasDerivAt_id' t).smul_const u).const_add x
  exact h.first.comp_hasDerivAt t hl

theorem SlopeAt.velocity (h : SlopeAt f A (x+t • u) D) (hu : ‖u‖ ≤ 1) :
    ∃ a : I → ℝ, HasDerivAt (fun r : ℝ => A (x+r • u) *ᵥ u) a t ∧ ‖a‖ ≤ D := by
  have hl : HasDerivAt (fun r : ℝ => x+r • u) u t := by
    simpa using ((hasDerivAt_id' t).smul_const u).const_add x
  have he := h.second _ hu
  have h₁ := (he.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hl
  exact ⟨_,h₁,(he.fixedDir_le (n := 0) hu).value⟩

namespace BoxMap
variable (e : BoxMap p q z y R)

omit [DecidableEq I] in
theorem rate {G : ℝ → J → ℝ} {a : J → ℝ} (h : HasDerivAt G a t) :
    HasDerivAt (fun r => e.mat *ᵥ G r) (e.mat *ᵥ a) t :=
  (Matrix.toLin' e.mat).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem matched_sub (x : I → ℝ) (w v : J → ℝ) (t : ℝ) :
    (x+t • (e.mat *ᵥ v)) - e.mat *ᵥ (w+t • v) = x-e.mat *ᵥ w := by
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,add_sub_add_right_eq_sub]

theorem derivative (hη : 0 ≤ η) (hδ : 0 < δ) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hf : ∀ u : I → ℝ, ‖u‖ ≤ 1 → ∀ t ∈ Icc (0:ℝ) δ, SlopeAt f A (x+t • u) D)
    (hg : ∀ v : J → ℝ, ‖v‖ ≤ 1 → ∀ t ∈ Icc (0:ℝ) δ, SlopeAt g B (w+t • v) E)
    (hv : ∀ v : J → ℝ, ‖v‖ ≤ 1 → ∀ t ∈ Icc (0:ℝ) δ,
      InteriorError p z R η C (f (x+t • (e.mat *ᵥ v)) - e.mat *ᵥ g (w+t • v))) :
    Transfers p z R (η/2) (slopeCost δ C (D+E)) e.mat e.mat (A x) (B w) := by
  apply InteriorRows.of_apply
  intro v h
  let u := e.mat *ᵥ v
  have hu : ‖u‖ ≤ 1 := (e.mul_norm _).trans h
  let F := fun t : ℝ => f (x+t • u) - e.mat *ᵥ g (w+t • v)
  let G := fun t : ℝ => A (x+t • u) *ᵥ u - e.mat *ᵥ (B (w+t • v) *ᵥ v)
  have h₁ (t : ℝ) (ht : t ∈ Icc 0 δ) : HasDerivAt F (G t) t :=
    (hf u hu t ht).line.sub (e.rate (hg v h t ht).line)
  have h₂ (t : ℝ) (ht : t ∈ Icc 0 δ) :
      DifferentiableAt ℝ G t ∧ ‖deriv G t‖ ≤ D+E := by
    obtain ⟨a,ha,hA⟩ := (hf u hu t ht).velocity hu
    obtain ⟨b,hb,hB⟩ := (hg v h t ht).velocity h
    have hh : HasDerivAt G (a-e.mat *ᵥ b) t := ha.sub (e.rate hb)
    rw [hh.deriv]
    exact ⟨hh.differentiableAt,(norm_sub_le _ _).trans
      (add_le_add hA ((e.mul_norm _).trans hB))⟩
  have hh := InteriorError.slope hη hδ (add_nonneg hd he) h₁ h₂ (hv v h)
  simpa only [G,u,zero_smul,add_zero,defect,Matrix.sub_mulVec,
    Matrix.mulVec_mulVec] using hh

end BoxMap
end KS.Decay
