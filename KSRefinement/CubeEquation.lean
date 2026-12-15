import KSRefinement.CubeNormal
import KSRefinement.ParameterLevel

/-!
# The rectified constraint on a fixed product ball

A small uniform ball in the incoming logarithms and the slice variable
maps into any prescribed free-coordinate ball. On this neighborhood
the selected solution satisfies the equation for the coarea chart,
even if it was defined using a different solve radius.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)


open Decay
variable {i : ℕ} {p : LogField × CubeSlice i k}

abbrev CubeData (i k : ℕ) := LogField × CubeSlice i k

def cubeSolve (i : ℕ) (p : CubeData i k) := Q.solution (cubeInput i p.1) p.2

def cubeL (i k : ℕ) (p : CubeData i k) := cubeBase i k p.1

def cubeR (i k : ℕ) (p : CubeData i k) := cubeSection i k p.1

def cubeF (i k : ℕ) (p : CubeData i k) :=
  hard (i+1) (i+1) k (cubeLinks i p.1)

def equation (i k : ℕ) := levelEquation (cubeL i k) (cubeR i k) (cubeF i k) Prod.snd

theorem equation_zero (hu : Q.near (cubeInput i p.1)) (hp : ‖p.2‖ ≤ 2*Q.d.a)
    (hs : ‖Q.cubeSolve i p‖ < Q.R.r) : equation i k (p,Q.cubeSolve i p) = 0 := by
  have hc := Q.chart_lift hu
  have ht := (Q.center_control hu 0).1.solve p.2 hp
  have he : cubeLinks i p.1 = coarseField (readB (cubeInput i p.1)) := by
    rw [readB,coarseField,(Torus.chart _ _).pack_read]
    rfl
  apply sub_eq_zero.mpr
  apply (rectify_iff (cubeL i k p) (cubeR i k p) (f := cubeF i k p) hc.chart.right _ _).mpr
  refine ⟨(hc.exact _ hs.le).mpr ?_,?_⟩
  · change Binary.raw^[k] (background _ _ _ (cubeLinks i p.1) (Q.cubeSolve i p)) =
      cubeLinks i p.1
    rw [he]
    exact ht.exact
  change hardKernel _ _ _ (cubeLinks i p.1) *ᵥ Q.cubeSolve i p =
    hardKernel _ _ _ (cubeLinks i p.1) *ᵥ p.2
  rw [he]
  exact ht.kernel

theorem solve_small {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ ∀ i, ∀ p : CubeData i k, ‖p‖ < s → ‖Q.cubeSolve i p‖ < r := by
  obtain ⟨a,ha,h⟩ := small_multiple (2*Q.d.C*(1+originCost k)) hr
  let δ := min a (min Q.d.c Q.d.a)
  have hd : 0 < δ := lt_min ha (lt_min Q.d.tolerance Q.d.radius)
  refine ⟨δ/12,by positivity,fun i p hp => ?_⟩
  have hv : ‖p.2‖ ≤ δ := ((norm_snd_le p).trans hp.le).trans (by linarith)
  have hx := Q.center_valid (U := cubeInput i p.1) 0 hd.le
    ((min_le_right ..).trans (min_le_left ..))
    ((angles_small ((norm_fst_le p).trans hp.le)).regular 0)
  have hy : ‖p.2‖ ≤ 2*Q.d.a := by
    have hl : δ ≤ Q.d.a := (min_le_right ..).trans (min_le_right ..)
    linarith
  refine (hx.1.solve p.2 hy).size.trans_lt (lt_of_le_of_lt ?_ (h δ hd.le (min_le_left ..)))
  calc
    _ ≤ 2*Q.d.C*(δ+originCost k*δ) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hv _) (mul_nonneg zero_le_two Q.d.bound.le)
    _ = _ := by ring

theorem solve_chart {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ i, ∀ p : CubeData i k, ‖p‖ < s →
    LevelChart (finePos (i+1) (i+1) k) (cubeL i k p) (cubeR i k p) (cubeF i k p)
      Q.R.r Q.R.η ∧ ‖Q.cubeSolve i p‖ < Q.R.r ∧ equation i k (p,Q.cubeSolve i p) = 0 ∧
    ‖(p,Q.cubeSolve i p)‖ < r := by
  have hR := Q.R.valid.size.box.pos.trans_le Q.R.valid.size.outer
  obtain ⟨a,ha,h⟩ := Q.solve_small (lt_min hR hr)
  let s := min (min a r) (min 1 (min (Q.P.σ/2/12) (2*Q.d.a)))
  have hs : 0 < s := lt_min (lt_min ha hr)
    (lt_min zero_lt_one (lt_min Q.small_cube (mul_pos zero_lt_two Q.d.radius)))
  refine ⟨s,hs,(min_le_right ..).trans (min_le_left ..),fun i p hp => ?_⟩
  obtain ⟨ha',hr'⟩ := lt_min_iff.mp (lt_min_iff.mp hp).1
  obtain ⟨hm,hb⟩ := lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hp).2).2
  have hu := Q.cube_near i ((norm_fst_le p).trans hm.le)
  obtain ⟨hi,hz⟩ := lt_min_iff.mp (h i p ha')
  exact ⟨(Q.chart_lift hu).chart,hi,Q.equation_zero hu ((norm_snd_le p).trans hb.le) hi,
    by rw [Prod.norm_def]; exact max_lt hr' hz⟩

end KS.Tile.ShellChart
