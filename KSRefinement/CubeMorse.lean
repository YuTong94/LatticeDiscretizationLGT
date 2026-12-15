import KSRefinement.CubePlanted
import KSRefinement.EntryAverage
import KSRefinement.EntryRoot
import KSRefinement.EntryLog

/-!
# Joint derivatives of the actual forward Morse map on cubic tori
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)


open Decay
variable {i : ℕ} {x : LogField}

def cubeAverage (m i : ℕ) := centeredAverage (Q.cubeEnergy m i) (Q.cubeCenter m i)

def cubeRoot (m i : ℕ) (p : CubeData i k) := Q.root m (cubeInput i p.1) p.2

def cubeForward (m i : ℕ) (p : CubeData i k) := Q.forward m (cubeInput i p.1) p.2

def cubeJacobian (m i : ℕ) (p : CubeData i k) :=
  jacobian (Q.forward m (cubeInput i p.1)) p.2

theorem average_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s → EntryBound n (Q.cubeAverage m i) (x,0) (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.cube_energy hA (n+3)
  obtain ⟨b,hb,_,hx⟩ := Q.small_center_graph ha
  obtain ⟨c,hc,v,hv,hq⟩ := Q.center_derivatives hA (n+1)
  refine ⟨min b (min c 1),by positivity,_,hu.centeredCost hv n,fun m i x h => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨h₃,h₀⟩ := lt_min_iff.mp h₂
  exact centered_bound (hP := hp m i _ (hx m i x h₁)) (hc := hq m i x h₃) h₀.le

theorem root_neighborhood (i : ℕ) (hx : ‖x‖ < Q.P.σ/2/12) :
    ∀ᶠ y : CubeData i k in 𝓝 (x,0), Q.near (cubeInput i y.1) ∧ ‖y.2‖ < Q.d.a := by
  have h₀ : ‖(0 : CubeSlice i k)‖ < Q.d.a := by rw [norm_zero]; exact Q.d.radius
  filter_upwards [continuousAt_fst.norm.eventually (gt_mem_nhds hx),
    continuousAt_snd.norm.eventually (gt_mem_nhds h₀)] with y h₁ h₂
  exact ⟨Q.cube_near i (le_of_lt h₁),h₂⟩

theorem root_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s → EntryBound n (Q.cubeRoot m i) (x,0) (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.average_derivatives hA (n+1)
  refine ⟨min a (min (Q.P.σ/2/12) 1),lt_min ha (lt_min Q.small_cube zero_lt_one),_,
    (source_majorant k).rootSolveCost hu Q.d.root_pos.le Q.d.paired.le (n+1),?_⟩
  intro m i x hx
  letI := fineMetric (i+1) (i+1) k
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  obtain ⟨h₃,h₀⟩ := lt_min_iff.mp h₂
  have hz : ‖(x,(0 : CubeSlice i k))‖ ≤ 1 := norm_prod_le_iff.mpr ⟨h₀.le,by simp⟩
  have hn := Q.root_neighborhood i h₃
  have hc := (Q.center_control (Q.cube_near i h₃.le) m).2.control
  have h := (hp m i x h₁).squareRoot (S := Q.cubeRoot m i) hc hz
    (hn.mono fun y hy => (Q.center_control hy.1 m).2.roots y.2 hy.2.le)
    (hn.mono fun y hy => (Q.center_control hy.1 m).2.square y.2 hy.2.le)
  exact h.lower (Nat.le_succ n)

theorem forward_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s → AtBound n (Q.cubeForward m i) (x,0) (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.root_derivatives hA n
  refine ⟨min a 1,lt_min ha zero_lt_one,_,
    (source_majorant k).productCost hu (Subexponential.const zero_le_one) n,?_⟩
  intro m i x hx
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  have hz : ‖(x,(0 : CubeSlice i k))‖ ≤ 1 := norm_prod_le_iff.mpr ⟨h₂.le,by simp⟩
  exact (hp m i x h₁).mulVec (AtBound.unitBall hz n).snd

theorem jacobian_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s → EntryBound n (Q.cubeJacobian m i) (x,0) (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.forward_derivatives hA (n+1)
  exact ⟨a,ha,u,hu,fun m i x hx => ⟨hu.nonneg i,fun j l =>
    ((hp m i x hx).vertical (Flat.unit_norm l).le).proj j⟩⟩

end KS.Tile.ShellChart
