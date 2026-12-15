import KSRefinement.LayerResponse

/-!
# Classical response along a ray of coarse background logarithms

The direct term is evaluated on the old minimizer. On the same
neighborhood one can switch the implicit solutions for the two charts.
The correction removes the remaining term through the required order.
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

theorem ray_zero (x : LogField) :
    Tendsto (fun t : ℝ => t • x) (𝓝[≠] 0) (𝓝 0) := by
  simpa only [zero_smul] using ((show Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0)
    from nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := x)))

theorem gaussian_site_limit (hA : A.Regular) (m i : ℕ) (x : LogField) (z : CubeSite i k) :
    Tendsto (fun t : ℝ => Q.correctedSite m i z (t • x) / t^2)
      (𝓝[≠] 0) (𝓝 (tangentDensity S.positive (A.atRatio m principal)
        (site z) (tangentMinimum S.c k m i x))) := by
  have he := Q.layer_limit hA m i x (site z) S.positive S.positive
    (principal_change S.positive (A.atRatio m))
  simp only [show principal.ell = 0 from rfl,show principal.k = 2 from rfl,
    layer_classical,scaled_empty S.positive,sub_zero] at he
  have hh := ((Q.correction_order hA m i z).ray (n := 2) x).add he
  rw [zero_add] at hh
  refine hh.congr' (Eventually.of_forall fun t => ?_)
  rw [← add_div]
  change (_ - Q.cubeSite m i z (Q.centerPair m i (t • x)) +
    Q.cubeSite m i z (Q.centerPair m i (t • x))) / _ = _
  rw [sub_add_cancel]

theorem classical_site_limit (hA : A.Regular) (hB : B.Regular)
    (hG : SameClassical W.quadraticOnly S.quadraticOnly m)
    (h : LayerChange S.μ W.μ (A.atRatio m) (B.atRatio m) d v)
    (hd : d.ell = 0) (hk : 3 ≤ d.k) (i : ℕ) (x : LogField) (z : CubeSite i k) :
    Tendsto (fun t : ℝ => (P.correctedSite m i z (t • x) - Q.correctedSite m i z (t • x)) / t^d.k)
      (𝓝[≠] 0) (𝓝 (tangentDensity W.positive v (site z) (tangentMinimum S.c k m i x))) := by
  have hg : AgreeBelow B A m (d.k-1+1) := by
    intro e he hk'
    exact (h.1 e (he.trans hd.symm) (by omega)).symm
  have hr := P.corrected_difference Q hB hA hG (n := d.k-1) (by omega) hg i z
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d.k)] at hr
  have he := Q.layer_limit hA m i x (site z) S.positive W.positive h
  simp only [hd,layer_classical] at he
  have hh := (hr.ray x).add he
  rw [zero_add] at hh
  refine hh.congr' ?_
  have hf := Q.field_germ P i
  filter_upwards [((Q.center_order hA m i).tendsto.comp (ray_zero x)).eventually hf] with t ht
  let y := Q.centerPair m i (t • x)
  have hy : Q.fieldAtMin m (cubeInput i (t • x)) = P.plantedField i y := ht
  have hh' : scaledRoot W.μ 0 (B.atRatio m) (site z)
      (Q.fieldAtMin m (cubeInput i (t • x))) = P.cubeSite m i z y := by rw [hy]; rfl
  rw [← add_div,hh']
  change (_ - (P.cubeSite m i z y - Q.cubeSite m i z y) +
    (P.cubeSite m i z y - Q.cubeSite m i z y)) / _ = _
  rw [sub_add_cancel]

end KS.Tile.ShellChart
