import KSRefinement.TrackAverage

/-!
# Smooth family of all initial segments

Work on the open subset where every shortened path lies in the
same domain. The bounds are independent of the number of links.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

open Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x : E}
  {A B C D : ℝ} {f g : E → Motion N} {a : E → ℝ}

variable {p : Data N} {v : ℝ → Motion N} {l : ℝ}

variable {e : Link N} {j : Fin 3}

def joinTracks {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Track E × Track F →L[ℝ] Track (E × F) :=
  LinearMap.mkContinuous ({
    toFun z := ⟨fun t => (z.1 t,z.2 t),z.1.continuous.prodMk z.2.continuous⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl } : Track E × Track F →ₗ[ℝ] Track (E × F)) 1 (fun z => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
        norm_prod_le_iff.mpr ⟨(z.1.norm_coe_le_norm t).trans (norm_fst_le _),
          (z.2.norm_coe_le_norm t).trans (norm_snd_le _)⟩)

theorem join_jet {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {v : E → Track F} {w : E → Track G}
    (hv : AtBound n v x A) (hw : AtBound n w x B) :
    AtBound n (fun y => joinTracks (v y,w y)) x (max A B) :=
  (hv.prod hw).contraction joinTracks fun z => (ContinuousMap.norm_le _
    (norm_nonneg _)).mpr fun t =>
      norm_prod_le_iff.mpr ⟨(z.1.norm_coe_le_norm t).trans (norm_fst_le _),
        (z.2.norm_coe_le_norm t).trans (norm_snd_le _)⟩

def display : Motion N →L[ℝ] Track (Frame N) :=
  LinearMap.mkContinuous ({
    toFun v := ⟨fun t => atTime t v,continuous_pi fun e => (v e).continuous⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl } : Motion N →ₗ[ℝ] Track (Frame N)) 1 (fun v => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (at_le v))

theorem display_le (P : Motion N) : ‖display P‖ ≤ ‖P‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (at_le P)

def elapsed (s : ℝ) : Track ℝ := J (flat s)
theorem elapsed_at (s : ℝ) (t : Time) : elapsed s t = t.val*s := J_flat _ _

def pull (p : Data N) : Track (Data N) :=
  joinTracks (flat p.1,joinTracks (display (move p),elapsed p.2.2))

def raySpeed (p : Data N) : Track (Data N) :=
  joinTracks (0,joinTracks (display (run p),flat p.2.2))

theorem pull_at (p : Data N) (t : Time) :
    pull p t = (p.1,atTime t (move p),t.val*p.2.2) := by
  rw [← elapsed_at]; rfl

theorem raySpeed_at (p : Data N) (t : Time) :
    raySpeed p t = (0,atTime t (run p),p.2.2) := rfl

def diagonal (p : Data N) : Data N := (p.1,p.1,0)

theorem pull_zero (p : Data N) : pull p 0 = diagonal p := by
  rw [pull_at,move,start,show (0:Time).val = 0 from rfl,zero_mul]; rfl

theorem pull_slope (p : Data N) : Slope (pull p) (raySpeed p) := by
  intro t ht
  have hm : HasDerivAt (extend (display (move p))) (extend (display (run p)) t) t := by
    rw [hasDerivAt_pi]
    exact fun e => position_slope p.1 (run p) e t ht
  exact (slope_flat p.1 t ht).prodMk (hm.prodMk (slope_J (flat p.2.2) t ht))

structure Safe (p : Data N) : Prop where
  domain : Within p
  speed : ‖run p‖ < 1/128

theorem safe_of_short (hx : ‖X‖ < 3/2) (hy : ‖Y-X‖ < 1/1024) (hs : |s| < 1/256) :
    Safe (X,Y,s) := by
  have hw : Window X Y s := ⟨hx,hy.trans (by norm_num),hs.trans (by norm_num)⟩
  exact ⟨hw,hw.solves.short hx hy hs⟩

namespace Safe

theorem eventually (h : Safe p) : ∀ᶠ y in 𝓝 p, Safe y := by
  filter_upwards [h.domain.eventually,(h.domain.run_jet 0).smooth.continuousAt.norm.eventually
    (gt_mem_nhds h.speed)] with y hy hv
  exact ⟨hy,hv⟩

theorem pull_one (h : Safe p) : pull p 1 = p := by
  have he : atTime 1 (move p) = p.2.1 := (Window.solves h.domain).ends
  rw [pull_at,he,show (1:Time).val = 1 from rfl,one_mul]

theorem run_pull (h : Safe p) (u : Time) : run (pull p u) = scaled u (run p) := by
  rw [pull_at]
  exact Window.speed_part h.domain h.speed u

theorem shorter (h : Safe p) (u : Time) : Safe (pull p u) := by
  refine ⟨?_,by rw [h.run_pull]; exact (scaled_le _ _).trans_lt h.speed⟩
  rw [pull_at]
  exact Window.restrict h.domain h.speed u

theorem diag (h : Safe p) : Safe (diagonal p) := by
  rw [← pull_zero]
  exact h.shorter 0

theorem compose (h : Safe p) (u t : Time) : pull (pull p u) t = pull p (u*t) := by
  rw [pull_at,pull_at,pull_at]
  have he : atTime t (move (p.1,atTime u (move p),u.val*p.2.2)) =
      atTime (u*t) (move p) := Window.composition h.domain h.speed u t
  rw [he,show (u*t).val = u.val*t.val from rfl,mul_assoc]
  exact congrArg (fun r => (p.1,atTime (u*t) (move p),r)) (mul_left_comm _ _ _)

theorem change (h : Safe p) (u t : Time) : raySpeed (pull p u) t = u.val • raySpeed p (u*t) := by
  rw [raySpeed_at,h.run_pull,scaled_time,raySpeed_at,pull_at]
  simp only [Prod.smul_mk,smul_zero,smul_eq_mul]

end Safe

def pullCost (n : ℕ) := max (max 2 1) (max (moveCost n) (max 2 1))
def raySpeedCost (n : ℕ) := max (0:ℝ) (max (runCost n) (max 2 1))

theorem Within.pull_jet (h : Within p) (n : ℕ) :
    AtBound n pull p (pullCost n) := by
  have hi := AtBound.identity h.bound n
  exact join_jet (hi.fst.contraction flat fun v => (flat_norm v).le)
    (join_jet ((h.move_jet n).contraction display display_le)
      ((hi.snd.snd.contraction flat fun v => (flat_norm v).le).contraction J J_le))

theorem Within.raySpeed_jet (h : Within p) (n : ℕ) :
    AtBound n raySpeed p (raySpeedCost n) := by
  have hi := AtBound.identity h.bound n
  exact join_jet (AtBound.const (norm_zero (E := Track (Frame N))).le)
    (join_jet ((h.run_jet n).contraction display display_le)
      (hi.snd.snd.contraction flat fun v => (flat_norm v).le))

end KS.Microscopic.Path
