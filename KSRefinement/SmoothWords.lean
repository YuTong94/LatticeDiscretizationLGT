import KSRefinement.RegularWords

/-!
# Smoothness of the normalized group map at small plaquettes

Smoothness is tested in the ambient quaternion space. It applies to
any normed real parameter space and to the exact fallback definition.
-/
noncomputable section
namespace KS.Axial
open Wilson Cover Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def SmoothLink (n : ℕ) (u : E → SU2) (x : E) :=
  ContDiffAt ℝ n (fun y => (u y : Q)) x

def SmoothField (n : ℕ) (U : E → Links) (x : E) :=
  ∀ e, SmoothLink n (fun y => U y e) x

variable {n : ℕ} {x : E} {u v : E → SU2} {U : E → Links}

theorem SmoothLink.const (p : SU2) : SmoothLink n (fun _ => p) x :=
  contDiffAt_const

theorem SmoothLink.mul (hu : SmoothLink n u x) (hv : SmoothLink n v x) :
    SmoothLink n (fun y => u y * v y) x :=
  ContDiffAt.mul hu hv

theorem SmoothLink.inv (hu : SmoothLink n u x) :
    SmoothLink n (fun y => (u y)⁻¹) x := by
  have hh := inverse.contDiff.contDiffAt.comp x (show ContDiffAt ℝ n
    (fun y => (u y : Q)) x from hu)
  exact hh

theorem SmoothLink.log (hu : SmoothLink n u x) (i : Fin 3) :
    ContDiffAt ℝ n (fun y => component i (u y)) x := by
  have hh := (component_smooth i n).contDiffAt.comp x (show ContDiffAt ℝ n
    (fun y => (u y : Q)) x from hu)
  exact hh

theorem SmoothField.walk (h : SmoothField n U x) (f : ℤ → Edge) (m : ℤ) :
    SmoothLink n (fun y => Axial.walk m (fun i => U y (f i))) x := by
  refine Int.inductionOn' m 0 ?_ ?_ ?_
  · exact SmoothLink.const 1
  · intro i _ ih
    simp only [walk_succ]
    exact ih.mul (h _)
  intro i _ ih
  simp only [walk_pred]
  exact ih.mul (h _).inv

theorem SmoothField.path (h : SmoothField n U x) (z a : Site) :
    SmoothLink n (fun y => Axial.path z (U y) a) x :=
  ((h.walk (fun i => (z + point i 0 0,0)) (a 0)).mul
    (h.walk (fun i => (z + point (a 0) i 0,1)) (a 1))).mul
    (h.walk (fun i => (z + point (a 0) (a 1) i,2)) (a 2))

theorem SmoothField.face (h : SmoothField n U x) (v : Site) (i j : Fin 3) :
    SmoothLink n (fun y => Axial.face (U y) v i j) x :=
  (((h (v,i)).mul (h (step v i,j))).mul (h (step v j,i)).inv).mul (h (v,j)).inv

theorem SmoothField.words (h : SmoothField n U x) (e : Edge) (b : Block.Offset) :
    SmoothLink n (fun y => Binary.words (U y) e b) x :=
  (((h.path _ _).mul (h _)).mul (h _)).mul (h.path _ _).inv

theorem SmoothLink.normalize {w : E → Block.Words}
    (hw : ∀ b, SmoothLink n (fun y => w y b) x) (hne : Block.total (w x) ≠ 0) :
    SmoothLink n (fun y => Block.raw (w y)) x := by
  have ht : ContDiffAt ℝ n (fun y => Block.total (w y)) x :=
    ContDiffAt.sum (f := fun b y => Block.weight b • (w y b : Q))
      fun b _ => ContDiffAt.const_smul _ (hw b)
  have hn := (ht.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)
  apply (hn.smul ht).congr_of_eventuallyEq
  filter_upwards [ht.continuousAt.eventually_ne hne] with y hy
  exact Block.normalize_val _ hy

theorem SmoothField.raw (h : SmoothField n U x)
    (hne : ∀ e, Block.total (Binary.words (U x) e) ≠ 0) :
    SmoothField n (fun y => Binary.raw (U y)) x := fun e =>
  SmoothLink.normalize (w := fun y => Binary.words (U y) e) (h.words e) (hne e)

theorem SmoothField.group (h : SmoothField n U x) (k : ℕ)
    (hne : ∀ j, j < k → ∀ e, Block.total (Binary.words (Binary.raw^[j] (U x)) e) ≠ 0) :
    SmoothField n (fun y => Binary.raw^[k] (U y)) x := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (ih (fun j hj => hne j (by omega))).raw (hne k (by omega))

theorem SmoothField.regular {δ : ℝ} (h : SmoothField n U x) (k : ℕ)
    (hr : Regular δ (U x)) (hd : 0 ≤ δ) (hs : 48*(640^k*δ) < 1) :
    SmoothField n (fun y => Binary.raw^[k] (U y)) x :=
  h.group k fun j hj => Binary.total_group k hr hd hs j hj.le

end KS.Axial
