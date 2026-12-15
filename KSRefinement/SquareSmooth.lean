import KSRefinement.PairDecay
import KSRefinement.LevelSmooth

/-!
# The differential of squaring and smooth lifting through a local inverse
-/
noncomputable section
namespace KS.Decay
open Finset Filter Topology
open scoped Matrix

variable {X : Type} [Fintype X] [DecidableEq X]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def matrixSquare (z : X × X → ℝ) : X × X → ℝ :=
  entries (assemble z * assemble z)

omit [DecidableEq X] in
theorem matrixSquare_smooth (z : X × X → ℝ) (n : ℕ) :
    ContDiffAt ℝ n matrixSquare z := by
  apply contDiffAt_pi.mpr
  rintro ⟨i,j⟩
  simp only [matrixSquare,entries,Matrix.mul_apply,assemble,Matrix.of_apply]
  apply ContDiffAt.sum
  intro k _
  have hp (p : X × X) : ContDiffAt ℝ n (fun x : X × X → ℝ => x p) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X × X => ℝ) p).contDiff.contDiffAt
  exact (hp (i,k)).mul (hp (k,j))

theorem matrixSquare_derivative {S : Matrix X X ℝ} (hs : Sᵀ = S) :
    HasFDerivAt matrixSquare
      (Matrix.toLin' (sylvester S S)).toContinuousLinearMap (entries S) := by
  apply hasFDerivAt_pi'.mpr
  rintro ⟨i,j⟩
  let e := entries S
  have hd := HasFDerivAt.sum (u := univ) (fun k (_ : k ∈ univ) =>
    (hasFDerivAt_apply (𝕜 := ℝ) (i,k) e).mul (hasFDerivAt_apply (k,j) e))
  convert hd using 1
  ext w
  change (sylvester S S *ᵥ w) (i,j) = _
  rw [sylvester_apply]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
    sum_add_distrib,e,entries,Matrix.mulVec,dotProduct]
  exact congrArg (_ + ·) (sum_congr rfl fun k _ => by
    rw [show S j k = S k j from congrArg (fun M => M k j) hs])

theorem smooth_lift {g : (X → ℝ) → X → ℝ} {f : E → X → ℝ} {x : E}
    {A B : Matrix X X ℝ} (ha : A*B = 1) (hb : B*A = 1)
    (hc : ∀ n : ℕ, ContDiffAt ℝ n g (f x))
    (hd : HasFDerivAt g (Matrix.toLin' A).toContinuousLinearMap (f x))
    (hf : ContinuousAt f x) (hk : ∀ n : ℕ, ContDiffAt ℝ n (g ∘ f) x) :
    ∀ n : ℕ, ContDiffAt ℝ n f x := by
  let L : (X → ℝ) ≃L[ℝ] (X → ℝ) :=
    ContinuousLinearEquiv.equivOfInverse (Matrix.toLin' A).toContinuousLinearMap
      (Matrix.toLin' B).toContinuousLinearMap
      (by intro v; change B *ᵥ A *ᵥ v = v; rw [Matrix.mulVec_mulVec,hb,Matrix.one_mulVec])
      (by intro v; change A *ᵥ B *ᵥ v = v; rw [Matrix.mulVec_mulVec,ha,Matrix.one_mulVec])
  have hd' : HasFDerivAt g (L : (X → ℝ) →L[ℝ] (X → ℝ)) (f x) := hd
  intro n
  have hn : 1 ≤ (↑(n+1) : WithTop ℕ∞) := by simp
  have hh := (hc (n+1)).hasStrictFDerivAt' hd' hn
  let u := hh.localInverse g L (f x)
  have hu : ContDiffAt ℝ n u ((g ∘ f) x) :=
    ((hc (n+1)).to_localInverse hd' hn).of_le (by simp)
  exact (hu.comp x (hk n)).congr_of_eventuallyEq ((hf.eventually hh.eventually_left_inverse).mono
    (fun _ h => h.symm))

end KS.Decay
