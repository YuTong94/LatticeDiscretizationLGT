import KSRefinement.LinearGaugeBounds
import KSRefinement.GaugeTriple
import KSRefinement.TaylorSubstitution
import KSRefinement.RestoredPerturbation

/-!
# The first and second coefficients after a change of frame

An additional bilinear term acts on the two endpoint gauges and
the linearized link. The same gauge is used in the exact map.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)

open Smooth Box Real Cover
variable {i : ℕ} {p q : ChartData N T k}
open Torus

abbrev Output (N T k : ℕ) := Target (N*2^k) (T*2^k)
abbrev OutputBond (N T k : ℕ) := Bond (N*2^k) (T*2^k)

def colorAt {J : Type} [Fintype J] (e : J) : (J × Fin 3 → ℝ) →L[ℝ] Color :=
  ContinuousLinearMap.pi fun d => ContinuousLinearMap.proj (e,d)

theorem colorAt_bound {J : Type} [Fintype J] (e : J) (u : J × Fin 3 → ℝ) :
    ‖colorAt e u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun d => norm_le_pi_norm u (e,d)

def joinBilinear {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype J] (B : J → E →L[ℝ] E →L[ℝ] Color) :
    E →L[ℝ] E →L[ℝ] (J × Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ContinuousLinearMap.pi fun e =>
        (ContinuousLinearMap.proj e.2).comp (B e.1 x)
      map_add' := by intro x y; ext z e; change B e.1 (x+y) z e.2 = _; rw [map_add]; rfl
      map_smul' := by intro t x; ext z e; change B e.1 (t • x) z e.2 = _; rw [map_smul]; rfl }

def edgeTriple (b : Site → Color) (u : Target N T → ℝ) (e : Bond N T) : GaugeTriple :=
  (b (site e.1),colorAt e u,b (step (site e.1) e.2))

def gaugeInput (S : Schedule) (N T k m : ℕ) [NeZero N] [NeZero T] (x : Site) :
    ChartData N T k →L[ℝ] Color :=
  (linearGauge_map (N := N) (T := T) S.short.1 (by positivity : 0 < (2:ℕ)^m) k x).choose.comp
    (ContinuousLinearMap.fst ℝ _ _)

theorem gaugeInput_apply (m : ℕ) (x : Site) (p : ChartData N T k) :
    gaugeInput S N T k m x p = linearGauge (2^m) k S.c p.1 x :=
  (linearGauge_map S.short.1 (by positivity : 0 < (2:ℕ)^m) k x).choose_spec p.1

def fullFirst (N T m : ℕ) [NeZero N] [NeZero T] :
    ChartData N T k →L[ℝ] (Output N T k → ℝ) :=
  (fullAngles N T k).comp (Q.firstAngle N T m (commonCube N T))

def fullSecond (N T m : ℕ) [NeZero N] [NeZero T] :
    ChartData N T k →L[ℝ] ChartData N T k →L[ℝ] (Output N T k → ℝ) :=
  (ContinuousLinearMap.compL ℝ _ _ _ (fullAngles N T k)).comp
    (Q.secondAngle N T m (commonCube N T))

def firstTriple (N T m : ℕ) [NeZero N] [NeZero T] (e : OutputBond N T k) :
    ChartData N T k →L[ℝ] GaugeTriple :=
  (gaugeInput S N T k m (site e.1)).prod
    (((colorAt e).comp (Q.fullFirst N T m)).prod (gaugeInput S N T k m (step (site e.1) e.2)))

theorem firstTriple_apply (m : ℕ) (e : OutputBond N T k) (p : ChartData N T k) :
    Q.firstTriple N T m e p =
      edgeTriple (linearGauge (2^m) k S.c p.1) (Q.fullFirst N T m p) e := by
  simp only [firstTriple,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
    gaugeInput_apply,edgeTriple]

def adjustedFirst (N T m : ℕ) [NeZero N] [NeZero T] :
    ChartData N T k →L[ℝ] (Output N T k → ℝ) :=
  ContinuousLinearMap.pi fun e => (ContinuousLinearMap.proj e.2).comp
    ((fderiv ℝ adjust 0).comp (Q.firstTriple N T m e.1))

def adjustedSecond (N T m : ℕ) [NeZero N] [NeZero T] :
    ChartData N T k →L[ℝ] ChartData N T k →L[ℝ] (Output N T k → ℝ) :=
  Q.fullSecond N T m + joinBilinear fun e : OutputBond N T k =>
    adjustSecond.bilinearComp (Q.firstTriple N T m e) (Q.firstTriple N T m e)

def adjusted (m : ℕ) (p : ChartData N T k) (e : Output N T k) :=
  adjust (edgeTriple (linearGauge (2^m) k S.c p.1)
    (fullAngles N T k (Q.finiteAngles m p)) e.1) e.2

theorem adjustedFirst_apply (m : ℕ) (p : ChartData N T k) (e : Output N T k) :
    Q.adjustedFirst N T m p e =
      fderiv ℝ adjust 0 (Q.firstTriple N T m e.1 p) e.2 := rfl

theorem adjustedSecond_apply (m : ℕ) (p q : ChartData N T k) (e : Output N T k) :
    Q.adjustedSecond N T m p q e = Q.fullSecond N T m p q e +
      adjustSecond (Q.firstTriple N T m e.1 p) (Q.firstTriple N T m e.1 q) e.2 := rfl

end KS.Tile.ShellChart
