import KSRefinement.ExceptionalCell
import KSRefinement.TileSchedule

/-!
# The mixed-scale estimate (R3) on the periodic KS grids

All of the geometric data for the two chessboards are constructed here.
Both use the same original, unrestricted measure. The second application
is at the earlier level on a subset of one tiling.
-/

noncomputable section
namespace KS.Tile
open Chessboard Trial MeasureTheory Torus

variable {N T n k : ℕ} [NeZero N] [NeZero T] {μ : Measure (States N T n)}

namespace Layout
variable {A B : Layout N T} {a b : Fin 8} {u : Cover.Site} {t : Fin (8*B.m)}

def grouping (hμ : Plane.Positive μ) (hi : A.i ≤ B.i) (hn : B.i ≤ n)
    (hw : A.Contains B a b u t) (d f : ℝ) :
    Grouping μ (A.event n d a) (B.event n f b) t where
  exceptional := A.cellIndex.symm 0
  image := ⟨fun z => A.special B a b u t (A.cellIndex z),
    (special_injective hi hw).comp A.cellIndex.injective⟩
  image_eq := by simp [A.special_zero]
  group z := A.ordinary a u (A.cellIndex z)
  covers := A.ordinary_covers a u
  factors := Torus.pair hμ A.even_cells (A.cell_width (hi.trans hn)) (A.cell_height (hi.trans hn))
    A.cellIndex (A.ordinary_pattern (hi.trans hn) d a u) (special_pattern hi hn hw f)

theorem groups (hμ : Plane.Positive μ) (hi : A.i ≤ B.i) (hn : B.i ≤ n)
    (a b : Fin 8) (t : Fin (8*B.m)) (d f : ℝ) :
    Nonempty (Grouping μ (A.event n d a) (B.event n f b) t) := by
  obtain ⟨u,hu⟩ := A.contains_shift B a b t
  exact ⟨grouping hμ hi hn hu d f⟩

theorem R3 [IsProbabilityMeasure μ] (hμ : Plane.Positive μ) (hi : A.i ≤ B.i) (hn : B.i ≤ n)
    (a b : Fin 8) (t : Fin (8*B.m)) (d f : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : μ.real (allTiles (A.event n d a)) ≤ p^(8*A.m))
    (hb : μ.real (allTiles (B.event n f b)) ≤ q^(8*B.m)) :
    μ.real (allTiles (A.event n d a) ∩ B.event n f b t) ≤ p^(8*A.m-8)*q := by
  obtain ⟨G⟩ := groups hμ hi hn a b t d f
  exact G.mixed A.positive (Nat.mul_pos (by decide) B.positive)
    (B.single_board hn hμ f b) hp hq ha hb

end Layout
namespace Route

theorem reflections (R : Route N T n k) (d : ℕ → ℝ) (hμ : Plane.Positive μ) :
    R.Reflections μ d := by
  constructor
  · exact fun j hj a => (R.L j).single_board (R.upper hj) hμ (d j) a
  intro j hj a i hi b t
  have he := (R.span (i := i) (by omega) hj).1
  exact Layout.groups hμ he (R.upper (by omega)) a b t (d j) (d i)

variable {R : Route N T n k} {d : ℕ → ℝ} {B : Budget} {P : Parameters}

theorem unrestricted_R4 [IsProbabilityMeasure μ] (hμ : Plane.Positive μ) (hm : R.Moments μ d B)
    (hc : (T:ℝ) ≤ P.A * 8^3 * N) (hq : P.c ≤ B.gain) (hs : Sufficient B P R.final) :
    μ.real (R.passes d (R.J+1))ᶜ ≤ rare P.c R.final :=
  R4 hm (R.reflections d hμ) hc hq hs

def boardLaw [IsFiniteMeasure μ] (hμ : Plane.Positive μ) (hm : R.Moments μ d B)
    (hc : (T:ℝ) ≤ P.A * 8^3 * N) (hq : P.c ≤ B.gain) (hs : Sufficient B P R.final) :
    BoardLaw μ P R.final :=
  law hm (R.reflections d hμ) hc hq hs

end Route
end KS.Tile
