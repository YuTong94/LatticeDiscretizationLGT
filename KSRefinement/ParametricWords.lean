import KSRefinement.MixedParameters

/-!
# Normalized words for higher parameter derivatives

The parameter can contain the background, the base point and all
the differentiating directions on the infinite cover.
-/
noncomputable section
namespace KS.Smooth
open Axial Cover Wilson Filter Topology Finset

variable {P E : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

namespace Parametric
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : P} {f : P → E → F}

theorem add {g : P → E → F} (hf : Parametric n f p) (hg : Parametric n g p) :
    Parametric n (fun y t => f y t + g y t) p :=
  (hf.pair hg).comp (contDiff_fst.add contDiff_snd).contDiffAt

theorem sum {I : Type} (s : Finset I) (u : I → P → E → F) (h : ∀ i, Parametric n (u i) p) :
    Parametric n (fun y t => ∑ i ∈ s, u i y t) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const continuousAt_const
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

end Parametric

def WordLink (n : ℕ) (u : P → E → SU2) (p : P) :=
  Parametric n (fun y t => (u y t : Q)) p

def WordFamily (n : ℕ) (U : P → E → Links) (p : P) :=
  ∀ e, WordLink n (fun y t => U y t e) p

variable {u v : P → E → SU2} {U : P → E → Links} {p : P}

theorem WordLink.const {w : P → SU2} (h : ContinuousAt w p) : WordLink n (fun y (_ : E) => w y) p :=
  Parametric.const (continuous_subtype_val.continuousAt.comp h)

theorem WordLink.mul (hu : WordLink n u p) (hv : WordLink n v p) :
    WordLink n (fun y t => u y t * v y t) p :=
  (Parametric.pair hu hv).comp contDiff_mul.contDiffAt

theorem WordLink.inv (hu : WordLink n u p) : WordLink n (fun y t => (u y t)⁻¹) p :=
  Parametric.comp hu inverse.contDiff.contDiffAt

theorem WordLink.angle (hu : WordLink n u p) (i : Fin 3) :
    Parametric n (fun y t => component i (u y t)) p :=
  Parametric.comp hu (component_smooth _ n).contDiffAt

theorem WordFamily.walk (h : WordFamily n U p) (f : ℤ → Edge) (m : ℤ) :
    WordLink n (fun y t => Axial.walk m (fun i => U y t (f i))) p := by
  refine Int.inductionOn' m 0 ?_ ?_ ?_
  · exact WordLink.const continuousAt_const
  · intro i _ ih
    simp only [walk_succ]
    exact ih.mul (h _)
  intro i _ ih
  simp only [walk_pred]
  exact ih.mul (h _).inv

theorem WordFamily.path (h : WordFamily n U p) (z x : Site) :
    WordLink n (fun y t => Axial.path z (U y t) x) p :=
  ((h.walk (fun i => (z + point i 0 0,0)) (x 0)).mul
    (h.walk (fun i => (z + point (x 0) i 0,1)) (x 1))).mul
    (h.walk (fun i => (z + point (x 0) (x 1) i,2)) (x 2))

theorem WordFamily.words (h : WordFamily n U p) (e : Edge) (b : Block.Offset) :
    WordLink n (fun y t => Binary.words (U y t) e b) p :=
  (((h.path _ _).mul (h _)).mul (h _)).mul (h.path _ _).inv

theorem WordLink.raw {W : P → E → Block.Words}
    (h : ∀ b, WordLink n (fun y t => W y t b) p) (hne : Block.total (W p 0) ≠ 0) :
    WordLink n (fun y t => Block.raw (W y t)) p := by
  have he : Parametric n (fun y t => Block.total (W y t)) p :=
    Parametric.sum Finset.univ (fun b y t => Block.weight b • (W y t b : Q))
      (fun b => Parametric.comp (h b) ((contDiff_id.const_smul (Block.weight b)).contDiffAt))
  have hd : ContDiffAt ℝ n (fun q : Q => ‖q‖⁻¹ • q) (Block.total (W p 0)) :=
    ((contDiffAt_id.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul contDiffAt_id
  refine (he.comp hd).congr ?_
  filter_upwards [he.smooth, he.base.eventually_ne hne] with y hy hn
  filter_upwards [hy.continuousAt.eventually_ne hn] with t ht
  exact Block.normalize_val _ ht

theorem WordFamily.raw (h : WordFamily n U p) (hne : ∀ e, Block.total (Binary.words (U p 0) e) ≠ 0) :
    WordFamily n (fun y t => Binary.raw (U y t)) p := fun e =>
  WordLink.raw (W := fun y t => Binary.words (U y t) e) (h.words e) (hne e)

theorem WordFamily.group (h : WordFamily n U p) (k : ℕ)
    (hne : ∀ j, j < k → ∀ e, Block.total (Binary.words (Binary.raw^[j] (U p 0)) e) ≠ 0) :
    WordFamily n (fun y t => Binary.raw^[k] (U y t)) p := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (ih (fun j hj => hne j (by omega))).raw (hne k (by omega))

end KS.Smooth
