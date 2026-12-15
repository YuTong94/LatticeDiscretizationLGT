import KSRefinement.CubeResponse

/-!
# Reducing the two local laws to Gaussian block sums

Both limits involve only the prescribed Gaussian lift on cubic periods,
the linear tree coordinates and given coefficient arrays. They make
no reference to a nonlinear trajectory, minimizer or fluctuation law.
-/
noncomputable section
namespace KS.Block
open Iteration Rooted Trial Axial Tile Tile.ShellChart Filter Topology
open Cover (Component)
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {c μ : ℝ} {k r m i : ℕ} {d : Degree 5}

def GaussianTangent (c : ℝ) (r : ℕ) : Prop :=
  ∀ {S : Schedule}, S.c = c → S.k = r → ∀ k, 0 < k → k ≤ S.k →
    ∀ m, m = 0 ∨ k = S.k → ∀ x, LocalField x →
    Tendsto (fun i => tangentBlock S.c k m i S.positive principal (S.quadratic m) x) atTop
      (𝓝 (form S.positive 0 Cover.radius 2 (S.quadratic (m+k)) (fun _ => x)))

def TransportTangent (c : ℝ) (r : ℕ) : Prop :=
  ∀ {S : Schedule}, S.c = c → S.k = r → ∀ m (d : Degree 5), ¬d.Gaussian →
    ∀ (v : Space Component d) x, LocalField x →
    Tendsto (fun i => tangentBlock S.c S.k m i S.positive d v x) atTop
      (𝓝 (form S.positive 0 Cover.radius d.k (S.transport d m v) (fun _ => x)))

theorem GaussianTangent.law (h : GaussianTangent c r) : GaussianLaw c r := by
  intro S hc hr A hA k hk hk' m hm x hx
  let Q := charts A hA k
  have ht := Q.cube_test_limit hA (charts_adequate A hA k) m principal x
  simp only [Q.gaussian_test hA,principal_value] at ht
  rw [principal_value]
  exact tendsto_nhds_unique ht (h hc hr k hk hk' m hm x hx)

theorem TransportTangent.law (h : TransportTangent c r) : ResponseLaw c r := by
  intro S hc hr A hA μ hp hl B hB k m _ _ _ d hd hf v he hv x hx
  let Q := charts A hA k
  let P := charts B hB k
  have ht := (P.cube_test_limit hB (charts_adequate B hB k) m d x).sub
    (Q.cube_test_limit hA (charts_adequate A hA k) m d x)
  simp only [Q.cube_response hA P hB hd hf he] at ht
  rw [add_comm,← sub_eq_iff_eq_add]
  apply tendsto_nhds_unique ht
  rcases hv with hv|hv
  · rw [hv]
    exact h (S := S.withWeight hp hl) hc hr m d hd v x hx
  subst v
  simp only [tangent_zero,map_zero,ContinuousMultilinearMap.zero_apply]
  exact tendsto_const_nhds

theorem InitialJets.construct_of_tangents {v : Jets} (h : InitialJets S v)
    (hg : GaussianTangent S.c S.k) (ht : TransportTangent S.c S.k) :
    ∃ μ, ∃ hp : 0 < μ, ∃ hl : μ ≤ S.μ,
    ∃ F : Interaction (S.withWeight hp hl), ∃ hF : F.Regular,
      MatchedOrbit hF ∧ ∀ e, SameTensor Cover.radius S.μ μ (v e) (F.atRatio 0 e) :=
  h.construct hg.law ht.law

end KS.Block
