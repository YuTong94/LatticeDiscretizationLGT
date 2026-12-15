import KSRefinement.WeightedTests

/-!
# Covariance of the two types of contractions

Only identities in a neighborhood of the origin are needed. This
allows the global cutoff to depend on the chosen coordinates.
-/
noncomputable section
namespace KS.Shell
open Decay Finset Filter Topology
open scoped Classical Matrix
variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I]
  {L n k : ℕ} {C D : ℝ} {v v' : ℕ → Row J → ℝ} {F G : Row J → ℝ}

open RegularTest Contraction

variable (R : Rotation J) {p : J → ℝ}

theorem rotate_partial (hg : Differentiable ℝ G) (h : F =ᶠ[𝓝 0] G ∘ R.op) (i : J) :
    partialD i F =ᶠ[𝓝 0]
      mix (fun j => R.mat j i) (fun j => partialD j G) ∘ R.op := by
  filter_upwards [show fderiv ℝ F =ᶠ[𝓝 0] fderiv ℝ (G ∘ R.op) from h.fderiv] with x hx
  rw [partialD,hx,fderiv_comp x (hg _) R.op.differentiableAt,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,Flat.fderiv_grad]
  rfl

omit [Fintype I] [DecidableEq J] in
theorem rotate_average (m : ℕ) (G : Row J → ℝ) :
    ray m (G ∘ R.op) = ray m G ∘ R.op := by
  funext x
  simp only [ray,Function.comp_apply,map_smul]

theorem rotate_expose (hg : RegularTest 2 G) (h : F =ᶠ[𝓝 0] G ∘ R.op) (i : J) :
    expose i F =ᶠ[𝓝 0]
      mix (fun j => R.mat j i) (fun j => expose j G) ∘ R.op := by
  have he := ray_congr (rotate_partial R hg.diff h i) 0
  rw [rotate_average,ray_mix _ (fun j => (hg.part j))] at he
  exact he

theorem rotate_pair (hg : RegularTest 2 G) (h : F =ᶠ[𝓝 0] G ∘ R.op)
    (hp : R.Preserves p) :
    (fun x => ∑ i, p i * partialD i (expose i F) x) =ᶠ[𝓝 0]
    (fun x => ∑ i, p i * partialD i (expose i G) (R.op x)) := by
  have ht (j : J) : RegularTest 1 (expose j G) := (hg.part j).average 0
  have hh (i : J) := rotate_partial R (mix_test (fun j => R.mat j i) ht).diff
    (rotate_expose R hg h i) i
  filter_upwards [eventually_all.mpr hh] with x hx
  refine Eq.trans (sum_congr rfl fun i _ => congrArg (p i * ·) (hx i)) ?_
  simp only [mix_part _ ht,Function.comp_apply,mix]
  exact R.contract hp (fun j k => partialD j (expose k G) (R.op x))

theorem rotate_attach {V W : Row J → ℝ} (hg : RegularTest 2 G)
    (hw : Differentiable ℝ W) (h : F =ᶠ[𝓝 0] G ∘ R.op)
    (h' : V =ᶠ[𝓝 0] W ∘ R.op) (hp : R.Preserves p) :
    (fun x => ∑ i, p i * (expose i F x * partialD i V x)) =ᶠ[𝓝 0]
    (fun x => ∑ i, p i * (expose i G (R.op x) * partialD i W (R.op x))) := by
  filter_upwards [eventually_all.mpr (rotate_expose R hg h),
    eventually_all.mpr (rotate_partial R hw h')] with x hx hx'
  refine Eq.trans ?_ (R.contract hp (fun j k => expose j G (R.op x) * partialD k W (R.op x)))
  refine sum_congr rfl fun i _ => ?_
  rw [hx i,hx' i]
  simp only [Function.comp_apply,mix]
  refine congrArg (p i * ·) ?_
  rw [sum_mul_sum]
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

theorem rotate_act (hg : RegularTest 2 G) (h : F =ᶠ[𝓝 0] G ∘ R.op)
    (hd : ∀ j ∈ range L, Differentiable ℝ (v' j))
    (hv : ∀ j ∈ range L, v j =ᶠ[𝓝 0] v' j ∘ R.op)
    (hp : R.Preserves p) (o : Option (Fin L)) :
    mix p (fun i => Contraction.act v (i,o) F) =ᶠ[𝓝 0]
      mix p (fun i => Contraction.act v' (i,o) G) ∘ R.op := by
  cases o with
  | none => exact rotate_pair R hg h hp
  | some j =>
    exact rotate_attach R hg (hd j (mem_range.mpr j.isLt)) h (hv j (mem_range.mpr j.isLt)) hp

end KS.Shell
