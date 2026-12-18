import KSRefinement.CubeHardLog
import KSRefinement.CubeMorseLog

/-!
# Joint estimates for all the individual terms of the shell tilt
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)


open Decay Cube Metric
abbrev CubeTilt (i k : ℕ) := TiltRoot (i+1) (i+1) k

def cubeTerm (m j i : ℕ) (a : CubeTilt i k) (p : CubeData i k) :=
  Q.term m (cubeInput i p.1) j a p.2

theorem axis_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m j i a x, ‖x‖ < s → AtBound n (Q.cubeTerm m j i (.inl a)) (x,0) (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.shifted_log_derivatives hA n
  obtain ⟨b,hb,v,hv,hq⟩ := Q.free_correction hA n
  refine ⟨min a b,lt_min ha hb,_,hu.add hv,fun m j i r x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  by_cases hj : j = 0
  · refine ((hp m i r x h₁).add (hq m i r x h₂)).congr (Eventually.of_forall fun y => ?_)
    simp only [cubeTerm,axis_term,ite_eq_left hj]
    rfl
  have hz : ‖(0:ℝ)‖ ≤ u i + v i := by rw [norm_zero]; exact (hu.add hv).nonneg _
  refine (AtBound.const hz).congr (Eventually.of_forall fun y => ?_)
  simp only [cubeTerm,axis_term,ite_eq_right hj]

theorem bond_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m j i a x, ‖x‖ < s →
    AtBound n (Q.cubeTerm m j i (.inr (.inl a))) (x,0) (u i) := by
  have hs (x : Color) (hx : x ∈ closedBall 0 Q.P.cap) : ContDiffAt ℝ n (logHaar Q.R.d) x :=
    Q.R.valid.size.box.log_smooth ((mem_closedBall_zero_iff.mp hx).trans_lt
      (Q.P.cap_inside.trans_le (min_le_left ..))) n
  obtain ⟨C,hc,h⟩ := AtBound.of_compact (isCompact_closedBall _ _) n hs
  obtain ⟨a,ha,v,hv,hp⟩ := Q.free_graph hA n zero_lt_one
  have hu := (Subexponential.const hc).compose hv n
  refine ⟨min a (Q.P.σ/2/12),lt_min ha Q.small_cube,_,hu,fun m j i r x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  by_cases hj : j = 0
  · subst j
    have hh := (pick_le r _).trans (Q.cap_bound (Q.cube_near i h₂.le) m 0)
    have hg := (hp m i x h₁).2.snd.contraction (pickColor r) (pick_le r)
    exact AtBound.comp (f := fun y => pickColor r (Q.cubeFree m i y)) (x := (x,0))
      (h _ (mem_closedBall_zero_iff.mpr hh)) hg
  have hz : ‖(0:ℝ)‖ ≤ AtBound.compCost n C (v i) := by rw [norm_zero]; exact hu.nonneg _
  refine (AtBound.const hz).congr (Eventually.of_forall fun y => ?_)
  simp only [cubeTerm,bond_term,ite_eq_right hj]

theorem inherited_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m j i a x, ‖x‖ < s →
    AtBound n (Q.cubeTerm m j i (.inr (.inr a))) (x,0) (u i) := by
  obtain ⟨M,hm,h⟩ := A.initial hA
  obtain ⟨a,ha,u,hu,hp⟩ := Q.plant_bound n hm.le
  obtain ⟨s,hs,v,hv,hq⟩ := Q.argument_graph hA n ha
  refine ⟨s,hs,_,hu.compose hv n,fun m j i r x hx => ?_⟩
  obtain ⟨hz,hf⟩ := hq m i x hx
  have he (d) := (loopJet_bound (A.atRatio m) (j+1) d).trans (h m d)
  exact AtBound.comp (f := fun y => (y.1,Q.cubeArgument m i y)) (x := (x,0))
    (hp i (t := 1) (by simp) he r _ hz) hf

theorem term_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m j i a x, ‖x‖ < s → AtBound n (Q.cubeTerm m j i a) (x,0) (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.axis_derivatives hA n
  obtain ⟨b,hb,v,hv,hq⟩ := Q.bond_derivatives hA n
  obtain ⟨c,hc,w,hw,hr⟩ := Q.inherited_derivatives hA n
  refine ⟨min a (min b c),by positivity,_,hu.max (hv.max hw),fun m j i r x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  rcases r with r|r|r
  · exact (hp m j i r x h₁).mono (le_max_left ..)
  · exact (hq m j i r x h₃).mono ((le_max_left ..).trans (le_max_right ..))
  exact (hr m j i r x h₄).mono ((le_max_right ..).trans (le_max_right ..))

end KS.Tile.ShellChart
