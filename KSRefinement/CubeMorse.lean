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

theorem shifted_ball {a : ℝ} (ha : 0 < a) :
    ∃ s : ℝ, 0 < s ∧ s ≤ Q.P.σ/2/12 ∧ ∀ i m x, ‖x‖ < s →
      ∀ v : CubeSlice i k, ‖v‖ < a/2 → ‖(x,Q.cubeCenter m i x + v)‖ < a := by
  obtain ⟨s,hs,hh,hy⟩ := Q.small_center_graph (half_pos ha)
  refine ⟨s,hs,hh,fun i m x hx v hv => ?_⟩
  have he := hy m i x hx
  have h₁ := (norm_fst_le _).trans_lt he
  have h₂ := (norm_snd_le _).trans_lt he
  rw [Prod.norm_def]
  exact max_lt (h₁.trans (half_lt_self ha)) ((norm_add_le ..).trans_lt
    ((add_lt_add h₂ hv).trans_eq (add_halves a)))

theorem displaced_average (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i p, ‖p‖ < s → EntryBound n (Q.cubeAverage m i) p (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.cube_energy hA (n+3)
  obtain ⟨b,hb,_,hx⟩ := Q.shifted_ball ha
  obtain ⟨c,hc,v,hv,hq⟩ := Q.center_derivatives hA (n+1)
  refine ⟨min (min b (a/2)) (min c 1),by positivity,_,hu.centeredCost hv n,fun m i p h => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (lt_min_iff.mp h).1
  obtain ⟨h₃,h₀⟩ := lt_min_iff.mp (lt_min_iff.mp h).2
  apply displaced_bound _ (hq m i p.1 ((norm_fst_le p).trans_lt h₃)) h₀.le
  intro t ht
  apply hp m i
  apply hx i m p.1 ((norm_fst_le p).trans_lt h₁)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt ((norm_snd_le p).trans_lt h₂)

theorem average_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s → EntryBound n (Q.cubeAverage m i) (x,0) (u i) := by
  obtain ⟨s,hs,u,hu,h⟩ := Q.displaced_average hA n
  exact ⟨s,hs,u,hu,fun m i x hx => h m i (x,0) (by
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact hx)⟩

theorem root_neighborhood (i : ℕ) (hx : ‖x‖ < Q.P.σ/2/12) :
    ∀ᶠ y : CubeData i k in 𝓝 (x,0), Q.near (cubeInput i y.1) ∧ ‖y.2‖ < Q.d.a := by
  have h₀ : ‖(0 : CubeSlice i k)‖ < Q.d.a := by rw [norm_zero]; exact Q.d.radius
  filter_upwards [continuousAt_fst.norm.eventually (gt_mem_nhds hx),
    continuousAt_snd.norm.eventually (gt_mem_nhds h₀)] with y h₁ h₂
  exact ⟨Q.cube_near i (le_of_lt h₁),h₂⟩

theorem displaced_roots (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i p, ‖p‖ < s → EntryBound n (Q.cubeRoot m i) p (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.displaced_average hA (n+1)
  refine ⟨min a (min (Q.P.σ/2/12) (min Q.d.a 1)),
    lt_min ha (lt_min Q.small_cube (lt_min Q.d.radius zero_lt_one)),_,
    (source_majorant k).rootSolveCost hu Q.d.root_pos.le Q.d.paired.le (n+1),?_⟩
  intro m i p hx
  letI := fineMetric (i+1) (i+1) k
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  obtain ⟨h₅,h₀⟩ := lt_min_iff.mp h₄
  have ht := (norm_fst_le p).trans_lt h₃
  have hn : ∀ᶠ y in 𝓝 p, Q.near (cubeInput i y.1) ∧ ‖y.2‖ < Q.d.a := by
    filter_upwards [continuousAt_fst.norm.eventually (gt_mem_nhds ht),
      continuousAt_snd.norm.eventually (gt_mem_nhds ((norm_snd_le p).trans_lt h₅))] with y hy hz
    exact ⟨Q.cube_near i (le_of_lt hy),hz⟩
  have hc := (Q.center_control (Q.cube_near i ht.le) m).2.control
  have h := (hp m i p h₁).squareRoot (S := Q.cubeRoot m i) hc h₀.le
    (hn.mono fun y hy => (Q.center_control hy.1 m).2.roots y.2 hy.2.le)
    (hn.mono fun y hy => (Q.center_control hy.1 m).2.square y.2 hy.2.le)
  exact h.lower (Nat.le_succ n)

theorem root_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s → EntryBound n (Q.cubeRoot m i) (x,0) (u i) := by
  obtain ⟨s,hs,u,hu,h⟩ := Q.displaced_roots hA n
  exact ⟨s,hs,u,hu,fun m i x hx => h m i (x,0) (by
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact hx)⟩

theorem displaced_forward (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i p, ‖p‖ < s → AtBound n (Q.cubeForward m i) p (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.displaced_roots hA n
  refine ⟨min a 1,lt_min ha zero_lt_one,_,
    (source_majorant k).productCost hu (Subexponential.const zero_le_one) n,?_⟩
  intro m i p hp'
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hp'
  exact (hp m i p h₁).mulVec (AtBound.unitBall h₂.le n).snd

theorem forward_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s → AtBound n (Q.cubeForward m i) (x,0) (u i) := by
  obtain ⟨s,hs,u,hu,h⟩ := Q.displaced_forward hA n
  exact ⟨s,hs,u,hu,fun m i x hx => h m i (x,0) (by
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact hx)⟩

theorem jacobian_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s → EntryBound n (Q.cubeJacobian m i) (x,0) (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.forward_derivatives hA (n+1)
  exact ⟨a,ha,u,hu,fun m i x hx => ⟨hu.nonneg i,fun j l =>
    ((hp m i x hx).vertical (Flat.unit_norm l).le).proj j⟩⟩

end KS.Tile.ShellChart
