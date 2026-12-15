import KSRefinement.CubeBackward

/-!
# Joint jets of the two coarea logarithms

Use the exact Gram matrix on the coarse period and the lifted
derivative on the free slice. The pencil inverse estimates come
from the coarea chart and the spectral gap at its base point.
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

def cubeLift (i k : ℕ) (p : CubeData i k) :=
  1 + liftMatrix (cubeL i k p) (cubeR i k p) (cubeF i k p) p.2

include Q in
theorem lift_derivatives (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i p, ‖p‖ < s → EntryBound n (cubeLift i k) p (u i) := by
  obtain ⟨a,ha,u,v,h⟩ := Q.splitting_bounds n
  obtain ⟨b,hb,hb'⟩ := joint_hard k
  obtain ⟨D,hd,hp⟩ := hb' (n+1)
  have h₁ := Subexponential.const zero_le_one
  have hl := h.base.compose h₁ n
  have hr := h.inverse.compose h₁ n
  have ht := target_majorant.productCost hr ((Subexponential.const hd).add hl) n
  refine ⟨min a (min b 1),by positivity,_,h₁.add ht,fun i p hx => ?_⟩
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp hx
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp h₃
  have hc := (norm_fst_le p).trans_lt h₂
  have hid := (AtBound.unitBall h₅.le n).fst
  have hL := EntryBound.comp (g := Prod.fst) (x := p) (h.left i p.1 hc) hid
  have hR := EntryBound.comp (g := Prod.fst) (x := p) (h.right i p.1 hc) hid
  have hJ : EntryBound n (jointMatrix i k) p D := ⟨hd,joint_matrix (hp i p h₄)⟩
  exact EntryBound.unit.add (hR.mul (hJ.sub hL))

include Q in
theorem correction_derivatives (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i p, ‖p‖ < s → EntryBound n (fun y => matrixLog (cubeLift i k y)) p (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.lift_derivatives (n+1)
  have hr := Q.R.valid.size.box.pos.trans_le Q.R.valid.size.outer
  refine ⟨min a (min (Q.P.σ/2/12) Q.R.r),lt_min ha (lt_min Q.small_cube hr),_,
    (source_majorant k).logCost hu (Subexponential.const zero_le_two) n,fun i p hx => ?_⟩
  letI := fineMetric (i+1) (i+1) k
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  have hh := Q.chart_lift (Q.cube_near i ((norm_fst_le p).trans h₃.le))
  exact (hp i p h₁).logarithm Q.R.positive.1.le zero_le_two
    (hh.rect_log ((norm_snd_le p).trans h₄.le))

theorem free_correction (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i j x, ‖x‖ < s → AtBound n (fun p : CubeData i k =>
      correctionEntry k (readB (cubeInput i p.1)) (Q.cubeFree m i p) j) (x,0) (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.correction_derivatives n
  obtain ⟨s,hs,v,hv,hq⟩ := Q.free_graph hA n ha
  refine ⟨s,hs,_,hu.compose hv n,fun m i j x hx => ?_⟩
  obtain ⟨hz,hf⟩ := hq m i x hx
  have hg := EntryBound.comp (g := fun p => (p.1,Q.cubeFree m i p)) (x := (x,0))
    (hp i _ hz) hf
  refine (hg.entry j j).congr (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [correctionEntry,readB,coarseField,(Torus.chart _ _).pack_read]
  rfl

include Q in
theorem gram_derivatives (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧ ∀ i x, ‖x‖ < s →
      PencilRegular (gramMatrix k (cubeInput i x)) ∧
      EntryBound n (fun y => matrixLog (gramMatrix k (cubeInput i y))) x (u i) := by
  obtain ⟨a,ha,u,v,h⟩ := Q.splitting_bounds (n+1)
  obtain ⟨b,θ,L,D,hb,hθ,_,hd,hl⟩ := gram_log_bounds k Q.R.positive.2.2
  have hg := (source_majorant k).productCost h.base h.base (n+1)
  refine ⟨min a (min (Q.P.σ/2/12) (b/12)),lt_min ha (lt_min Q.small_cube (by positivity)),_,
    target_majorant.logCost hg (Subexponential.const hd.le) n,fun i x hx => ?_⟩
  letI := targetMetric (i+1) (i+1)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  have hh := Q.chart_lift (Q.cube_near i h₃.le)
  have hf := hl _ _ _ ((angles_small h₄.le).regular 0) hh
  have hm := h.left i x h₁
  have he := (hm.mul hm.transpose).logarithm hθ.le hd.le hf
  simp_rw [gramMatrix_lift]
  exact ⟨hf.regular,he⟩

theorem collect_bound {E I X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [DecidableEq X] {f : E → I → ℝ} {y : E} (p : I → X)
    (h : ∀ i, AtBound n (fun z => f z i) y C) (x : X) :
    AtBound n (fun z => collectAt p (f z) x) y (Fintype.card I*C) := by
  refine AtBound.total (f := fun i z => if p i = x then f z i else 0) fun i => ?_
  dsimp only
  split
  · exact h i
  exact AtBound.const (by rw [norm_zero]; exact (h i).nonneg)

include Q in
theorem gram_root_derivatives (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧ ∀ i x, ‖x‖ < s →
      PencilRegular (gramMatrix k (cubeInput i x)) ∧
      ∀ z, AtBound n (fun y => gramRoot k (cubeInput i y) z) x (u i) := by
  obtain ⟨s,hs,u,hu,hp⟩ := Q.gram_derivatives n
  refine ⟨s,hs,_,target_majorant.mul
    ((Subexponential.const (abs_nonneg (1/2:ℝ))).mul hu),fun i x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := hp i x hx
  refine ⟨h₁,fun z => collect_bound (f := fun y j => matrixLog
    (gramMatrix k (cubeInput i y)) j j / 2) (fun j => j.1.1) (fun j => ?_) z⟩
  refine ((h₂.entry j j).smul (1/2)).congr (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  ring

end KS.Tile.ShellChart
