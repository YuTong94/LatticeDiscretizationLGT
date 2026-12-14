import KSRefinement.SmoothWords
import KSRefinement.HardRate

/-!
# Full differentiability of the finite logarithmic constraint
-/
noncomputable section
namespace KS.Flat
open Cover Axial Cube NormedSpace
open scoped Classical ContDiff Matrix

variable {N T k : ℕ} [NeZero N] [NeZero T] {B : Links}
  {x : Source N T k → ℝ} {δ : ℝ}

theorem array_smooth (e : Edge) (n : ℕ) : ContDiffAt ℝ n (fun y => array y e) x := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [array,inflate]
  split
  · exact contDiffAt_const
  exact (contDiff_apply ℝ ℝ _).contDiffAt

theorem rotate_smooth (n : ℕ) (u : Color) : SmoothLink n rotate u := by
  have he : ContDiffAt ℝ ω (exp ℝ) (embed u) := (exp_analytic _).contDiffAt
  simp only [SmoothLink,rotate_val]
  exact (he.of_le (by exact le_top)).comp u embed.contDiff.contDiffAt

theorem background_smooth (n : ℕ) :
    SmoothField n (background N T k B) x := by
  intro e
  have he := (show ContDiffAt ℝ n (fun a => (rotate a : Q)) (array x e) from
    rotate_smooth n _).comp x (array_smooth e n)
  exact SmoothLink.mul (u := fun y => rotate (array y e)) he (SmoothLink.const _)

theorem hard_smooth (n : ℕ) (h : Axial.Regular δ (background N T k B x))
    (hd : 0 ≤ δ) (hs : 48*(640^k*δ) < 1) : ContDiffAt ℝ n (hard N T k B) x := by
  have hb := (background_smooth n).regular k h hd hs
  apply contDiffAt_pi.mpr
  intro e
  let a := (Grid.site e.1.1,e.1.2)
  exact ((hb a).mul (SmoothLink.const (B a)⁻¹)).log e.2

theorem plaquettes_smooth (n : ℕ) : ContDiffAt ℝ n (plaquettes N T k B) x := by
  apply contDiffAt_pi.mpr
  intro e
  exact ((background_smooth n (B := B)).face (Grid.site e.1.1) e.1.2.1 e.1.2.2).log e.2

theorem hard_smooth_zero (N T k n : ℕ) [NeZero N] [NeZero T] :
    ContDiffAt ℝ n (hard N T k 1) 0 := by
  apply hard_smooth n (δ := 0) _ le_rfl (by simp)
  rw [base_one]
  intro v i j
  simp [face]

theorem derivative_value {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : DifferentiableAt ℝ f 0)
    {v : E} {w : F} (h : HasDerivAt (fun t : ℝ => f (t • v)) w 0) :
    fderiv ℝ f 0 v = w := by
  have hg := (hasDerivAt_id' (0:ℝ)).smul_const v
  rw [one_smul] at hg
  have he : HasFDerivAt f (fderiv ℝ f 0) ((0:ℝ) • v) := by rw [zero_smul]; exact hf.hasFDerivAt
  exact (he.comp_hasDerivAt 0 hg).unique h

theorem hard_derivative (v : Source N T k → ℝ) :
    fderiv ℝ (hard N T k 1) 0 v = constraintMatrix N T k *ᵥ v :=
  derivative_value ((hard_smooth_zero _ _ _ 1).differentiableAt (by exact le_rfl)) (hard_rate v)

theorem plaquette_derivative (v : Source N T k → ℝ) :
    fderiv ℝ (plaquettes N T k 1) 0 v = curlMatrix N T k *ᵥ v :=
  derivative_value ((plaquettes_smooth 1).differentiableAt (by exact le_rfl)) (plaquette_rate v)

end KS.Flat
