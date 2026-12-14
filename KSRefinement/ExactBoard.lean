import KSRefinement.KSReflection
import KSRefinement.MixedBoard

/-!
# Mixed chessboards for the physical KS measures

Reflection positivity and the board geometry have been discharged.
Only moment estimates, the cutoff choice and the numerical scale
bounds enter the first-failure estimate.
-/

noncomputable section
namespace KS.Model
open Tile Trial Chessboard MeasureTheory

variable {N T n k : ℕ} [NeZero N] [NeZero T] (M : Model N)

theorem R3 {A B : Layout N T} (hi : A.i ≤ B.i) (hn : B.i ≤ n)
    (a b : Fin 8) (t : Fin (8*B.m)) (d f : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : ((M.lattice T).laws n).μ.real (allTiles (A.event n d a)) ≤ p^(8*A.m))
    (hb : ((M.lattice T).laws n).μ.real (allTiles (B.event n f b)) ≤ q^(8*B.m)) :
    ((M.lattice T).laws n).μ.real (allTiles (A.event n d a) ∩ B.event n f b t) ≤
      p^(8*A.m-8)*q := by
  letI := ((M.lattice T).laws n).prob
  exact Layout.R3 (M.reflection_positive T (by have := B.high; omega)) hi hn a b t d f hp hq ha hb

theorem reflections (R : Route N T n k) (d : ℕ → ℝ) :
    R.Reflections ((M.lattice T).laws n).μ d :=
  R.reflections d (M.reflection_positive T (by have := (R.L 0).high; rw [R.start] at this; omega))

variable {R : Route N T n k} {d : ℕ → ℝ} {B : Budget} {P : Parameters}

theorem R4 (hm : R.Moments ((M.lattice T).laws n).μ d B)
    (hc : (T:ℝ) ≤ P.A * 8^3 * N) (hq : P.c ≤ B.gain) (hs : Route.Sufficient B P R.final) :
    ((M.lattice T).laws n).μ.real (R.passes d (R.J+1))ᶜ ≤ rare P.c R.final := by
  letI := ((M.lattice T).laws n).prob
  exact Route.R4 hm (M.reflections R d) hc hq hs

def boardLaw (hm : R.Moments ((M.lattice T).laws n).μ d B)
    (hc : (T:ℝ) ≤ P.A * 8^3 * N) (hq : P.c ≤ B.gain) (hs : Route.Sufficient B P R.final) :
    BoardLaw ((M.lattice T).laws n).μ P R.final := by
  letI := ((M.lattice T).laws n).prob
  exact Route.law hm (M.reflections R d) hc hq hs

theorem common_failure {i : ℕ} (hi : i ≤ n) (hi' : 5 ≤ i)
    (hm : (Route.canonical N T hi hi' P.hk).Moments ((M.lattice T).laws n).μ d B)
    (hc : (T:ℝ) ≤ P.A * 8^3 * N) (hq : P.c ≤ B.gain) (hs : Route.Sufficient B P (level N i)) :
    ((M.lattice T).laws n).μ.real
      ((Route.canonical N T hi hi' P.hk).passes d (Route.depth n i P.hk+1))ᶜ ≤ rare P.c (level N i) := by
  letI := ((M.lattice T).laws n).prob
  exact Route.common_failure hi hi' hm (M.reflections _ _) hc hq hs

end KS.Model
