import KSRefinement.AdjustedLinear

/-!
# The adjusted angles give an actual representative of the replay

On a uniform ball, the nonlinear change of frame uses only the
coarse input of the step. It is periodic for the fine periods.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)

open Smooth Box Real Cover
variable {i : ℕ} {p q : ChartData N T k}
open Torus
variable {a : KernelCost} {s C R G μ : ℝ}

theorem fromAngles_gap (v : Target N T → ℝ) (e : Edge) :
    gap (lift (fromAngles v) e) ≤ 3 * ‖v‖ := by
  rw [fromAngles,lift,oriented_pack]
  exact (rotate_gap _).trans (mul_le_mul_of_nonneg_left
    (colorAt_bound (project N T e.1,e.2) v) (by norm_num))

def correction (S : Schedule) (k m : ℕ) (v : Target N T → ℝ) : Frame :=
  fun z => rotate (linearGauge (2^m) k S.c v z)

theorem correction_period (S : Schedule) (k m : ℕ) (v : Target N T → ℝ) :
    Period (N*2^k) (T*2^k) (correction S k m v) :=
  fun _ _ he => congrArg rotate (linearGauge_period S.short.1 (by positivity) v he)

theorem adjustment_read (b : Site → Color) (y : Links)
    (hu : ∀ a, gap (y a) < Chart.width/4) (e : Target N T) :
    coarseAngles N T (Axial.gauge (fun z => rotate (b z)) y) e =
      adjust (edgeTriple b (coarseAngles N T y) e.1) e.2 := by
  have he : colorAt e.1 (coarseAngles N T y) = angle (y (site e.1.1,e.1.2)) := rfl
  simp only [edgeTriple,adjust,he,rotate_angle (hu _)]
  rfl

theorem adjusted_angles (m : ℕ) (p : ChartData N T k)
    (hu : ∀ e, gap (lift (Q.restoration m (fromAngles p.1) p.2) e) < Chart.width/4) :
    coarseAngles (N*2^k) (T*2^k) (Axial.gauge (correction S k m p.1)
      (lift (Q.restoration m (fromAngles p.1) p.2))) = Q.adjusted m p := by
  funext e
  rw [adjusted,← Q.restoration_angles]
  exact adjustment_read _ _ hu e

theorem adjusted_frame (hg : GaugeControl k S.c μ G) :
    ∃ r : ℝ, 0 < r ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ p : ChartData N T k,
      ‖p‖ ≤ r →
      lift (fromAngles (Q.adjusted m p)) =
        Axial.gauge (correction S k m p.1) (lift (Q.restoration m (fromAngles p.1) p.2)) ∧
      coarseAngles (N*2^k) (T*2^k) (lift (fromAngles (Q.adjusted m p))) = Q.adjusted m p := by
  have hw := Chart.width_pos
  obtain ⟨s,hs,h⟩ := Q.uniform_free_small (show 0 < Chart.width/48 by positivity)
  obtain ⟨t,ht,ht'⟩ := small_multiple (6*G+3) (show 0 < Chart.width/8 by positivity)
  refine ⟨min (s/12) t,by positivity,?_⟩
  intro N T _ _ m p hp
  obtain ⟨hs',ht''⟩ := le_min_iff.mp hp
  have hu (e) := (fromAngles_gap p.1 e).trans (mul_le_mul_of_nonneg_left (norm_fst_le p)
    (by norm_num : (0:ℝ) ≤ 3))
  have hf := h N T m (fromAngles p.1) ((chord_regular hu).weaken (by linarith))
    p.2 ((norm_snd_le p).trans (by linarith))
  let V := Q.restoration m (fromAngles p.1) p.2
  let g := correction S k m p.1
  let W := spacetimeGauge (Grid.restrict (N*2^k) (T*2^k) g) V
  have he : lift W = Axial.gauge g (lift V) := by
    unfold W g
    rw [lift_gauge,extend_restrict (correction_period S k m p.1)]
  have hv (e) : gap (lift V e) ≤ 3 * (Chart.width/48) + 3*‖p‖ := by
    unfold V
    rw [Q.restoration_background]
    exact (background_gap hu _ _).trans (by linarith)
  have hc (x) : gap (g x) ≤ 3 * (G * ‖p‖) :=
    (rotate_gap _).trans (mul_le_mul_of_nonneg_left
      ((hg.size _ _ _ (by positivity) _ x).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le p) hg.nonneg)) (by norm_num))
  have ht₀ : (6*G+3)*‖p‖ ≤ Chart.width/8 :=
    (ht' _ (norm_nonneg _) ht'').le
  have hW (e) : gap (lift W e) < Chart.width/4 := by
    rw [he,Axial.gauge]
    apply (gap_mul _ _).trans_lt
    rw [gap_inv]
    exact (add_le_add ((gap_mul _ _).trans (add_le_add (hc _) (hv _))) (hc _)).trans_lt
      (by linarith)
  have h₀ : coarseAngles (N*2^k) (T*2^k) (lift W) = Q.adjusted m p := by
    rw [he]
    apply Q.adjusted_angles
    intro e
    have hn : 0 ≤ G * ‖p‖ := mul_nonneg hg.nonneg (norm_nonneg _)
    exact (hv e).trans_lt (by linarith)
  have h₁ : fromAngles (Q.adjusted m p) = W := by rw [← h₀,fromAngles_read hW]
  rw [h₁]
  exact ⟨he,h₀⟩

end KS.Tile.ShellChart
