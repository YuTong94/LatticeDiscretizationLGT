import KSRefinement.FluctuationGerm

/-!
# Finite-period response for every retained degree

The two proofs use different cancellations. In the classical layer the
center can move and its first variation is subtracted site by site.
In a positive layer the centers agree exactly, and the fluctuation
depends only on the earlier layers.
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

theorem positive_test (hA : A.Regular) (hB : B.Regular)
    (he : EarlierLayers A B m (n+1))
    (h : LayerChange S.μ W.μ (A.atRatio m) (B.atRatio m) d v)
    (hd : d.ell = n+1) (i : ℕ) (x : LogField) :
    P.cubeTest m i d x - Q.cubeTest m i d x = tangentBlock S.c k m i W.positive d v x := by
  apply leading_difference (P.cube_test_smooth hB m i d) (Q.cube_test_smooth hA m i d)
  have hc : SameClassical A B m := fun e he' => he e (by omega)
  let U := fun t : ℝ => Q.fieldAtMin m (cubeInput i (t • x))
  have hl := collect_limit (coarseRoot (i+1) (i+1) k) 0 (((2:ℝ)^k)⁻¹ ^ n)
    (F := fun t z => layer W.μ (B.atRatio m) d.ell (site z) (U t) -
      layer S.μ (A.atRatio m) d.ell (site z) (U t))
    (G := fun z => tangentDensity W.positive v (site z) (tangentMinimum S.c k m i x))
    (n := d.k) (fun z => Q.layer_limit hA m i x (site z) S.positive W.positive h)
  rw [tangentBlock,show 1-(d.ell:ℝ) = -(n:ℝ) by rw [hd]; push_cast; ring,
    Real.rpow_neg (by positivity),Real.rpow_natCast,← inv_pow]
  refine hl.congr' ?_
  filter_upwards [(ray_zero x).eventually (Q.same_slice P hA hB hc i)] with t ht
  rw [hd]
  exact congrArg (· / t^d.k) (ht.positive_difference he 0).symm

theorem cube_response (hA : A.Regular) {hp : 0 < μ} {hl : μ ≤ S.μ}
    {F : Interaction (S.withWeight hp hl)} (G : ShellChart F k) (hF : F.Regular)
    (hd : ¬d.Gaussian)
    (h : ∀ e, e.Earlier d → SameTensor Cover.radius S.μ μ (A.atRatio m e) (F.atRatio m e))
    (he : F.atRatio m d = reweight Cover.radius hl d.k (A.atRatio m d) + v)
    (i : ℕ) (x : LogField) :
    G.cubeTest m i d x - Q.cubeTest m i d x = tangentBlock S.c k m i hp d v x := by
  have hv := change_reweight hp hl h he
  cases h₀ : d.ell with
  | zero =>
    have hk : 3 ≤ d.k := by
      have := d.minDeg
      have hn : d.k ≠ 2 := fun he' => hd ⟨h₀,he'⟩
      omega
    have hg : SameClassical (S.withWeight hp hl).quadraticOnly S.quadraticOnly m :=
      fun e he' => (reference_same hp hl m e he').symm
    exact Q.classical_test G hA hF hg hv h₀ hk i x
  | succ n =>
    have hg : EarlierLayers A F m (n+1) := fun e he' => h e (.inl (by omega))
    exact Q.positive_test G hA hF hg hv h₀ i x

theorem tangent_zero (c : ℝ) (k m i : ℕ) (hp : 0 < μ) (d : Degree 5) (x : LogField) :
    tangentBlock c k m i hp d 0 x = 0 := by
  simp only [tangentBlock,collectAt,tangentDensity,map_zero,ContinuousMultilinearMap.zero_apply,
    ite_self,sum_const_zero,mul_zero]

end KS.Tile.ShellChart
