import KSRefinement.CubeSolve
import KSRefinement.CubeClassical

/-!
# Joint derivatives of the planted action and the full constrained energy

We first estimate the solution and the action on a product ball around
zero, with no moving evaluation point. Then we shrink the logarithm
radius so that all the stationary points lie in that ball.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)


def plantRoot (i : ℕ) (t : ℝ) (v : Jets) (z : CubeSite i k) (p : CubeData i k) :=
  scaledRoot S.μ t v (site z) (planted k (readB (cubeInput i p.1)) Q.d p.2)

theorem plant_bound (n : ℕ) (hM : 0 ≤ C) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i, ∀ {t : ℝ} {v : Jets}, |t| ≤ 1 → (∀ d, ‖v d‖ ≤ C) →
    ∀ z p, ‖p‖ < s → AtBound n (Q.plantRoot i t v z) p (u i) := by
  obtain ⟨r,hr,h⟩ := joint_root k S.positive
  obtain ⟨D,hd,hf⟩ := h n C hM
  obtain ⟨a,ha,hw⟩ := Q.solve_small hr
  obtain ⟨b,hb,u,hu,he⟩ := Q.solve_bound n
  refine ⟨min (min r a) (min b 1),by positivity,_,
    (Subexponential.const hd).compose ((Subexponential.const zero_le_one).max hu) n,?_⟩
  intro i t v ht hv z p hp
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hp
  obtain ⟨hr',ha'⟩ := lt_min_iff.mp h₁
  obtain ⟨hb',h₀⟩ := lt_min_iff.mp h₂
  have hc : ‖(p.1,Q.cubeSolve i p)‖ < r := by
    rw [Prod.norm_def]
    exact max_lt ((norm_fst_le p).trans_lt hr') (hw i p ha')
  have hg := (AtBound.unitBall h₀.le n).fst.prod (he i p hb')
  refine (AtBound.comp (f := fun y => (y.1,Q.cubeSolve i y)) (x := p)
    (hf i ht hv z _ hc) hg).congr (Eventually.of_forall fun y => ?_)
  simp only [plantRoot,planted,Function.comp_apply,jointRoot,cubeSolve,solution,
    cubeLinks,readB,coarseField,(Torus.chart _ _).pack_read]

theorem planted_sites (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
      ∀ m i z p, ‖p‖ < s → AtBound n (Q.cubeSite m i z) p (u i) := by
  obtain ⟨_,hm,h⟩ := A.initial hA
  obtain ⟨s,hs,u,hu,hp⟩ := Q.plant_bound n hm.le
  exact ⟨s,hs,u,hu,fun m i z p hv => hp i (t := 0) (by simp) (h m) z p hv⟩

theorem cube_energy (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
      ∀ m i p, ‖p‖ < s → AtBound n (Q.cubeEnergy m i) p (u i) := by
  obtain ⟨s,hs,u,hu,hp⟩ := Q.planted_sites hA n
  obtain ⟨r,hr,v,hv,hq⟩ := Q.penalty_bound n
  refine ⟨min s r,lt_min hs hr,_,((sites_majorant k).mul hu).add hv,fun m i p h => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  exact (sum_sites (f := Q.cubeSite m i) (fun z => hp m i z p h₁)).add (hq i p h₂)

theorem small_center_graph {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ s ≤ Q.P.σ/2/12 ∧ ∀ m i x, ‖x‖ < s →
      ‖(x,Q.cubeCenter m i x)‖ < r := by
  obtain ⟨a,ha,h⟩ := Q.center_small hr
  have hb : 0 < a/12 := by positivity
  refine ⟨min (Q.P.σ/2/12) (min r (a/12)),lt_min Q.small_cube (lt_min hr hb),
    min_le_left ..,fun m i x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (lt_min_iff.mp hx).2
  rw [Prod.norm_def]
  exact max_lt h₁ (h _ _ m (cubeInput i x) ((angles_small h₂.le).regular 0))

theorem joint_classical (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ Q.JointClassicalBounds n s := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.planted_sites hA n
  obtain ⟨b,hb,v,hv,hq⟩ := Q.penalty_bound n
  obtain ⟨s,hs,hr,h⟩ := Q.small_center_graph (lt_min ha hb)
  exact ⟨s,hs,hr,u,v,hu,hv,
    fun m i z x hx => hp m i z _ (lt_min_iff.mp (h m i x hx)).1,
    fun m i x hx => hq i _ (lt_min_iff.mp (h m i x hx)).2⟩

theorem JointClassicalBounds.restrict {Q : ShellChart A k} {r : ℝ}
    (h : Q.JointClassicalBounds n s) (hr : r ≤ s) : Q.JointClassicalBounds n r := by
  obtain ⟨hs,u,v,hu,hv,hp,hq⟩ := h
  exact ⟨hr.trans hs,u,v,hu,hv,
    fun m i z x hx => hp m i z x (hx.trans_le hr),
    fun m i x hx => hq m i x (hx.trans_le hr)⟩

theorem center_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧ Q.CenterBoundsOnCubes n s u := by
  obtain ⟨s,hs,hr,u,v,hu,hv,hp,hq⟩ := Q.joint_classical hA (n+2)
  obtain ⟨w,hw,h⟩ := Q.center_of_sites hs hr hu hv hp hq
  exact ⟨s,hs,w,hw,fun m i x hx => (h m i x hx).lower (Nat.le_succ n)⟩

theorem classical_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s → AtBound n (Q.stationaryAssignment.approximant m 0 i) x (u i) := by
  obtain ⟨a,ha,hq⟩ := Q.joint_classical hA (n+2)
  obtain ⟨b,hb,hg⟩ := (reference S k).joint_classical S.quadratic_regular (n+2)
  obtain ⟨w,hw,h⟩ := Q.classical_on_cubes (lt_min ha hb)
    (hq.restrict (min_le_left ..)) (hg.restrict (min_le_right ..))
  exact ⟨min a b,lt_min ha hb,w,hw,fun m i x hx => (h m i x hx).lower (Nat.le_succ n)⟩

end KS.Tile.ShellChart
