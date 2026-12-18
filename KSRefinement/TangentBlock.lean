import KSRefinement.ClassicalRay

/-!
# The Gaussian tangent on a single block

The block sums the leading terms over its actual fine children.
The prefactor is the change in scale for the given loop order.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

open Rooted Iteration
open Cover (Component Site)
variable {W : Schedule} {B : Interaction W} (P : ShellChart B k) {i : ℕ}

variable {d : Degree 5} {v : Space Component d} {μ ν : ℝ} {a b : Jets}
local instance : Fintype (Degree 5) := Fintype.ofFinite _

def tangentBlock (c : ℝ) (k m i : ℕ) (hμ : 0 < μ) (d : Degree 5)
    (v : Space Component d) (x : LogField) :=
  ((2:ℝ)^k)^((1:ℝ)-d.ell) * collectAt (coarseRoot (i+1) (i+1) k)
    (fun z => tangentDensity hμ v (site z) (tangentMinimum c k m i x)) 0

def cubeTest (m i : ℕ) (d : Degree 5) (x : LogField) :=
  (d.k.factorial:ℝ)⁻¹ * iteratedFDeriv ℝ d.k
    (Q.stationaryAssignment.approximant m d.ell i) 0 (fun _ => x)

theorem cube_test_smooth (hA : A.Regular) (m i : ℕ) (d : Degree 5) :
    ContDiffAt ℝ d.k (Q.stationaryAssignment.approximant m d.ell i) 0 := by
  obtain ⟨s,hs,u,_,h⟩ := Q.periodic_derivatives hA d.k
  exact (h m d.ell (mem_range.mpr (Nat.lt_succ_of_le d.loop_le))
    i 0 (by rw [norm_zero]; exact hs)).smooth

theorem cube_test_limit (hA : A.Regular) (ha : Q.R.Adequate) (m : ℕ) (d : Degree 5)
    (x : LogField) :
    Tendsto (fun i => Q.cubeTest m i d x) atTop
      (𝓝 (Q.stationaryAssignment.taylorForm m d (fun _ => x))) := by
  obtain ⟨H⟩ := Q.stationary_control hA ha
  obtain ⟨_,hs,_,hu,hb⟩ := Q.periodic_derivatives hA 14
  have hd := H.derivative_limit hs hu hb m (l := d.ell)
    (mem_range.mpr (Nat.lt_succ_of_le d.loop_le)) d.k (by have := d.budget; omega)
  exact (hd.eval_const (fun _ => x)).const_mul (d.k.factorial:ℝ)⁻¹

theorem collect_sub {I X : Type} [Fintype I] [DecidableEq X] (p : I → X)
    (g h : I → ℝ) (x : X) : collectAt p g x - collectAt p h x =
      collectAt p (fun z => g z - h z) x := by
  rw [collectAt,collectAt,collectAt,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

theorem collect_limit {I X : Type} [Fintype I] [DecidableEq X] (p : I → X)
    (x : X) (c : ℝ) {F : ℝ → I → ℝ} {G : I → ℝ}
    (h : ∀ z, Tendsto (fun t => F t z / t^n) (𝓝[≠] 0) (𝓝 (G z))) :
    Tendsto (fun t : ℝ => c * collectAt p (F t) x / t^n) (𝓝[≠] 0)
      (𝓝 (c * collectAt p G x)) := by
  have he (z : I) : Tendsto (fun t : ℝ => (if p z = x then F t z else 0) / t^n)
      (𝓝[≠] 0) (𝓝 (if p z = x then G z else 0)) := by
    by_cases hz : p z = x
    · simpa only [ite_eq_left hz] using h z
    simp only [ite_eq_right hz,zero_div]
    exact tendsto_const_nhds
  refine ((tendsto_finsetSum univ (fun z _ => he z)).const_mul c).congr'
    (Eventually.of_forall fun t => ?_)
  simp only [collectAt,mul_div_assoc,Finset.sum_div]

theorem gaussian_test (hA : A.Regular) (m i : ℕ) (x : LogField) :
    Q.cubeTest m i principal x =
      tangentBlock S.c k m i S.positive principal (A.atRatio m principal) x := by
  apply leading_ray (Q.cube_test_smooth hA m i principal)
  have hl := collect_limit (coarseRoot (i+1) (i+1) k) 0 ((2:ℝ)^k)
    (F := fun t z => Q.correctedSite m i z (t • x))
    (G := fun z => tangentDensity S.positive (A.atRatio m principal)
      (site z) (tangentMinimum S.c k m i x)) (n := 2) (Q.gaussian_site_limit hA m i x)
  rw [tangentBlock,show principal.ell = 0 from rfl,Nat.cast_zero,sub_zero,Real.rpow_one]
  refine hl.congr' ?_
  filter_upwards [(ray_zero x).eventually (Q.corrected_sum m i)] with t ht
  rw [ht]
  rfl

theorem classical_test (hA : A.Regular) (hB : B.Regular)
    (hG : SameClassical W.quadraticOnly S.quadraticOnly m)
    (h : LayerChange S.μ W.μ (A.atRatio m) (B.atRatio m) d v)
    (hd : d.ell = 0) (hk : 3 ≤ d.k) (i : ℕ) (x : LogField) :
    P.cubeTest m i d x - Q.cubeTest m i d x = tangentBlock S.c k m i W.positive d v x := by
  apply leading_difference (P.cube_test_smooth hB m i d) (Q.cube_test_smooth hA m i d)
  have hl := collect_limit (coarseRoot (i+1) (i+1) k) 0 ((2:ℝ)^k)
    (F := fun t z => P.correctedSite m i z (t • x) - Q.correctedSite m i z (t • x))
    (G := fun z => tangentDensity W.positive v (site z) (tangentMinimum S.c k m i x))
    (n := d.k) (Q.classical_site_limit P hA hB hG h hd hk i x)
  rw [tangentBlock,hd,Nat.cast_zero,sub_zero,Real.rpow_one]
  refine hl.congr' ?_
  filter_upwards [(ray_zero x).eventually (Q.corrected_sum m i),
    (ray_zero x).eventually (P.corrected_sum m i)] with t ht ht'
  rw [ht,ht',← mul_sub,collect_sub]

end KS.Tile.ShellChart
