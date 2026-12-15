import KSRefinement.CubeVariation

/-!
# A periodic derivative bound for the complete corrected classical value

Only the two families of planted densities and the auxiliary normal
energy in joint background and slice variables remain as inputs.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

variable {B : Interaction S} (G : ShellChart B k) {v w b : ℕ → ℝ}

theorem compensated_bound (hB : B.Regular) (hb : G.R.Adequate) (hs : 0 < s)
    (hu : Subexponential u) (hv : Subexponential v)
    (hw : Subexponential w) (hd : Subexponential b)
    (hf : Q.SiteBoundsOnCubes n s u) (hg : G.SiteBoundsOnCubes (n+1) s v)
    (hx : Q.CenterBoundsOnCubes n s w) (hy : G.CenterBoundsOnCubes n s b) :
    ∃ D : ℕ → ℝ, Subexponential D ∧ ∀ m i x, ‖x‖ < s →
      AtBound n ((Q.compensated G hB hb).approximant m 0 i) x (D i) := by
  obtain ⟨C,hc,h⟩ := Q.cube_site_at_center hs hu hw hf hx
  obtain ⟨D,hD,h'⟩ := Q.cube_variation G hs hv hd hw hg hy hx
  have he := (Subexponential.const (abs_nonneg ((2:ℝ)^k))).mul
    ((sites_majorant k).mul (hc.add hD))
  refine ⟨_,he,?_⟩
  intro m i x h₀
  let F (z : CubeSite i k) (y : LogField) :=
    if coarseRoot (i+1) (i+1) k z = 0 then
      Q.siteEnergy m (cubeInput i y) z (Q.cubeCenter m i y) -
        G.siteSlope m (cubeInput i y) (Q.centerGap G m (cubeInput i y)) z
    else 0
  have ha (z : CubeSite i k) : AtBound n (F z) x (C i + D i) := by
    unfold F
    split
    · exact (h m i z x h₀).sub (h' m i z x h₀)
    exact AtBound.const (by rw [norm_zero]; exact add_nonneg (hc.nonneg _) (hD.nonneg _))
  apply ((sum_sites ha).smul ((2:ℝ)^k)).congr
  refine Eventually.of_forall fun y => ?_
  exact Q.compensated_zero G hB hb m (cubeInput i y) 0

def JointClassicalBounds (n : ℕ) (s : ℝ) : Prop :=
  s ≤ Q.P.σ/2/12 ∧ ∃ (u v : ℕ → ℝ), Subexponential u ∧ Subexponential v ∧
    Q.SiteBoundsOnCubes n s u ∧ ∀ m i x, ‖x‖ < s →
      AtBound n (cubeNormal i k) (x,Q.cubeCenter m i x) (v i)

theorem classical_on_cubes (hs : 0 < s) (hq : Q.JointClassicalBounds (n+2) s)
    (hg : (reference S k).JointClassicalBounds (n+2) s) :
    ∃ D : ℕ → ℝ, Subexponential D ∧ ∀ m i x, ‖x‖ < s →
      AtBound (n+1) (Q.stationaryAssignment.approximant m 0 i) x (D i) := by
  obtain ⟨hq,u,v,hu,hv,hf,h₁⟩ := hq
  obtain ⟨hg,a,b,ha,hb,hg',h₂⟩ := hg
  obtain ⟨w,hw,hx⟩ := Q.center_of_sites hs hq hu hv hf h₁
  obtain ⟨d,hd,hy⟩ := (reference S k).center_of_sites hs hg ha hb hg' h₂
  exact Q.compensated_bound (reference S k) S.quadratic_regular (reference_adequate S k)
    hs hu ha hw hd (fun m i z x h => (hf m i z x h).lower (Nat.le_succ _)) hg' hx hy

end KS.Tile.ShellChart
