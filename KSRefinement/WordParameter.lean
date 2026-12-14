import KSRefinement.ParameterRate

/-!
# Partial derivatives of normalized block words

Continuity is in the topology of pointwise convergence of all the
links, with no bounds on periods or on the number of free variables.
-/
noncomputable section
namespace KS.Smooth
open Axial Cover Wilson Filter Topology

variable {P : Type} [TopologicalSpace P]

def PathLink (u : P → ℝ → SU2) (p : P) :=
  Param (fun y t => (u y t : Q)) p

def Family (U : P → ℝ → Links) (p : P) :=
  ∀ e, PathLink (fun y t => U y t e) p

variable {u v : P → ℝ → SU2} {U : P → ℝ → Links} {p : P}

theorem PathLink.const {w : P → SU2} (h : ContinuousAt w p) : PathLink (fun y _ => w y) p :=
  Param.const (continuous_subtype_val.continuousAt.comp h)

theorem PathLink.mul (hu : PathLink u p) (hv : PathLink v p) :
    PathLink (fun y t => u y t * v y t) p :=
  (Param.pair hu hv).comp contDiff_mul.contDiffAt

theorem PathLink.inv (hu : PathLink u p) : PathLink (fun y t => (u y t)⁻¹) p :=
  Param.comp hu inverse.contDiff.contDiffAt

theorem PathLink.angle (hu : PathLink u p) (i : Fin 3) :
    Param (fun y t => component i (u y t)) p :=
  Param.comp hu (component_smooth _ 1).contDiffAt

theorem Family.walk (h : Family U p) (f : ℤ → Edge) (m : ℤ) :
    PathLink (fun y t => Axial.walk m (fun i => U y t (f i))) p := by
  refine Int.inductionOn' m 0 ?_ ?_ ?_
  · exact PathLink.const continuousAt_const
  · intro i _ ih
    simp only [walk_succ]
    exact ih.mul (h _)
  intro i _ ih
  simp only [walk_pred]
  exact ih.mul (h _).inv

theorem Family.path (h : Family U p) (z x : Site) :
    PathLink (fun y t => Axial.path z (U y t) x) p :=
  ((h.walk (fun i => (z + point i 0 0,0)) (x 0)).mul
    (h.walk (fun i => (z + point (x 0) i 0,1)) (x 1))).mul
    (h.walk (fun i => (z + point (x 0) (x 1) i,2)) (x 2))

theorem Family.words (h : Family U p) (e : Edge) (b : Block.Offset) :
    PathLink (fun y t => Binary.words (U y t) e b) p :=
  (((h.path _ _).mul (h _)).mul (h _)).mul (h.path _ _).inv

theorem PathLink.raw {W : P → ℝ → Block.Words}
    (h : ∀ b, PathLink (fun y t => W y t b) p) (hne : Block.total (W p 0) ≠ 0) :
    PathLink (fun y t => Block.raw (W y t)) p := by
  have he : Param (fun y t => Block.total (W y t)) p :=
    Param.sum Finset.univ (fun b y t => Block.weight b • (W y t b : Q))
      (fun b => Param.comp (h b) ((contDiff_id.const_smul (Block.weight b)).contDiffAt))
  have hd : ContDiffAt ℝ 1 (fun q : Q => ‖q‖⁻¹ • q) (Block.total (W p 0)) :=
    ((contDiffAt_id.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul contDiffAt_id
  refine (he.comp hd).congr ?_
  filter_upwards [he.diff, he.base.eventually_ne hne] with y hy hn
  filter_upwards [hy.continuousAt.eventually_ne hn] with t ht
  exact Block.normalize_val _ ht

theorem Family.raw (h : Family U p) (hne : ∀ e, Block.total (Binary.words (U p 0) e) ≠ 0) :
    Family (fun y t => Binary.raw (U y t)) p := fun e =>
  PathLink.raw (W := fun y t => Binary.words (U y t) e) (h.words e) (hne e)

theorem Family.group (h : Family U p) (k : ℕ)
    (hne : ∀ j, j < k → ∀ e, Block.total (Binary.words (Binary.raw^[j] (U p 0)) e) ≠ 0) :
    Family (fun y t => Binary.raw^[k] (U y t)) p := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (ih (fun j hj => hne j (by omega))).raw (hne k (by omega))

end KS.Smooth
