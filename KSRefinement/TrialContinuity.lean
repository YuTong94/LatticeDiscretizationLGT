import KSRefinement.TrialTrace

/-!
# Continuous evaluation on the full periodic link space

The radial cutoff is applied to each rooted logarithm. Thus the
positive trial weight exists before any regular event is imposed.
-/

noncomputable section
namespace KS.Axial
open Wilson Cover Rooted

theorem walk_continuous (n : ℤ) (f : ℤ → Links → SU2) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun U => walk n (fun i => f i U)) := by
  refine Int.inductionOn' n 0 ?_ ?_ ?_
  · simp only [walk_zero]; exact continuous_const
  · intro i _ ih
    simp only [walk_succ]
    exact ih.mul (hf i)
  intro i _ ih
  simp only [walk_pred]
  exact ih.mul (hf (i-1)).inv

theorem path_continuous (z x : Site) : Continuous (fun U => path z U x) :=
  ((walk_continuous (x 0) _ (fun i => continuous_apply (z + point i 0 0,0))).mul
    (walk_continuous (x 1) _ (fun i => continuous_apply (z + point (x 0) i 0,1)))).mul
      (walk_continuous (x 2) _ (fun i => continuous_apply (z + point (x 0) (x 1) i,2)))

theorem loop_continuous (z : Site) (e : Edge) : Continuous (fun U => loop z U e) :=
  ((path_continuous z e.1).mul (continuous_apply (shift z e))).mul
    (path_continuous z (step e.1 e.2)).inv

theorem color_continuous (z : Site) (e : Component) : Continuous (color z e) :=
  (component_smooth e.2 0).continuous.comp
    (continuous_subtype_val.comp (loop_continuous z e.1))

theorem density_continuous {μ : ℝ} (hm : 0 < μ) {k : ℕ} (v : Coeff Component k) (z : Site) :
    Continuous (density μ v z) := by
  obtain ⟨b,hb,h⟩ := majorant hm v []
  refine continuous_tsum (f := fun x U => summand μ v z [] U x) ?_ hb fun x U => h z U x
  intro x
  exact continuous_const.mul (continuous_finset_prod Finset.univ (fun i _ => color_continuous z (x i)))

end KS.Axial
namespace KS.Trial
open Axial Cover Block Iteration

variable {N T : ℕ} [NeZero N] [NeZero T] {μ : ℝ}

local instance : Fintype (Degree 5) := Fintype.ofFinite _

theorem root_continuous (hm : 0 < μ) (t : ℝ) (v : Jets) (z : Site) :
    Continuous (fun U => root μ t U v z) :=
  continuous_finset_sum _ (fun d _ => continuous_const.mul (density_continuous hm (v d) z))

theorem action_continuous (hm : 0 < μ) (t : ℝ) (v : Jets) :
    Continuous (fun U : SpaceTime N T => action μ t U v) :=
  continuous_finset_sum _ (fun z _ =>
    (root_continuous hm t v (Grid.site z)).comp Grid.continuous_lift)

theorem logDensity_continuous (hm : 0 < μ) (ρ : ℝ) (i : ℕ) (v : Jets) :
    Continuous (fun U : States N T i => logDensity μ ρ i U v) :=
  (action_continuous hm _ v).neg

end KS.Trial
