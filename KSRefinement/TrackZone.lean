import KSRefinement.TrackPropagation

/-!
# A uniform interior margin for spatial derivative comparisons

The subdomains are indexed by a velocity bound, so restricting a
trajectory does not use up the margin. This is important when
iterating the transport construction.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Filter Topology Set Real Finset Metric Function Decay Smooth
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N M : ℕ} [NeZero N] [NeZero M] {x z : Vertex N} {y w : Vertex M}
  {p : Data N} {q : Data M} {R r s t A B C D η θ β : ℝ} {n k : ℕ}
  {e l : Link N} {i : Fin 2} {j : Fin 3}
variable {a b : Plane}

def Room (r : ℝ) := 0 < r ∧ r < 1/128

structure Zone (r : ℝ) (p : Data N) : Prop where
  room : Room r
  within : Within p
  start : ‖p.1‖ ≤ 1+r
  time : |p.2.2| ≤ r
  motion : ‖run p‖ ≤ r

theorem Room.between (hr : Room r) (hs : r < s) (hs' : s < 1/128) : Room s :=
  ⟨hr.1.trans hs,hs'⟩

theorem Room.larger (hr : Room r) : ∃ s, r < s ∧ Room s := by
  obtain ⟨s,hh,h⟩ := exists_between hr.2
  exact ⟨s,hh,hr.between hh h⟩

theorem Core.zone (h : Core p) : Zone (1/1024) p := by
  refine ⟨⟨by norm_num,by norm_num⟩,h.safe.domain,h.left.trans (by norm_num),
    h.time.le.trans (by norm_num),?_⟩
  refine ((Window.solves h.safe.domain).speed_le h.safe.domain).trans ?_
  have ht := pow_le_pow_left₀ (abs_nonneg _) h.time.le 2
  rw [sq_abs] at ht
  linarith only [ht,h.chord]

namespace Zone

theorem safe (h : Zone r p) : Safe p :=
  ⟨h.within,h.motion.trans_lt h.room.2⟩

theorem chord (h : Zone r p) : ‖p.2.1-p.1‖ ≤ r := by
  have hh : average (run p) = p.2.1 - p.1 := (Window.solves h.within).average_eq
  rw [← hh]
  refine (pi_norm_le_iff_of_nonneg h.room.1.le).mpr fun e => ?_
  rw [average_eq]
  exact (mean_le _).trans ((norm_le_pi_norm (run p) e).trans h.motion)

theorem shorter (h : Zone r p) (u : Time) : Zone r (pull p u) := by
  refine ⟨h.room,(h.safe.shorter u).domain,by rw [pull_at]; exact h.start,?_,?_⟩
  · rw [pull_at]
    change |u.val*p.2.2| ≤ r
    rw [abs_mul,abs_of_nonneg u.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) u.property.2).trans h.time
  rw [h.safe.run_pull]
  exact (scaled_le _ _).trans h.motion

theorem enlarge (h : Zone r p) (hs : Room s) (hrs : r ≤ s) : Zone s p :=
  ⟨hs,h.within,h.start.trans (by linarith),h.time.trans hrs,h.motion.trans hrs⟩

theorem variation (h : Zone r p) (v : Data N) :
    ‖v.1‖ ≤ 1+r+‖v-p‖ ∧ |v.2.2| ≤ r+‖v-p‖ ∧
    ‖v.2.1 - v.1‖ ≤ r+2*‖v-p‖ := by
  have hx : ‖v.1 - p.1‖ ≤ ‖v-p‖ := norm_fst_le (v-p)
  have hy : ‖v.2.1 - p.2.1‖ ≤ ‖v-p‖ := (norm_fst_le (v-p).2).trans (norm_snd_le (v-p))
  have ht : ‖v.2.2 - p.2.2‖ ≤ ‖v-p‖ := (norm_snd_le (v-p).2).trans (norm_snd_le (v-p))
  refine ⟨by linarith only [norm_sub_norm_le v.1 p.1,hx,h.start],?_,?_⟩
  · rw [← Real.norm_eq_abs]
    have hh := h.time
    rw [← Real.norm_eq_abs] at hh
    linarith only [norm_sub_norm_le v.2.2 p.2.2,ht,hh]
  have he := norm_sub_le_norm_sub_add_norm_sub v.2.1 p.2.1 v.1
  have hz := norm_sub_le_norm_sub_add_norm_sub p.2.1 p.1 v.1
  rw [norm_sub_rev p.1 v.1] at hz
  linarith only [he,hz,h.chord,hx,hy]

theorem window (h : Zone r p) (hs : Room s) {v : Data N} (hv : ‖v-p‖ < (s-r)/3) :
    Within v := by
  obtain ⟨h₁,h₂,h₃⟩ := h.variation v
  exact ⟨by linarith only [h₁,hv,h.room.2,hs.2],by linarith only [h₃,hv,h.room.2,hs.2],
    by linarith only [h₂,hv,h.room.2,hs.2]⟩

theorem run_lipschitz (h : Zone r p) (hs : Room s) {v : Data N}
    (hv : ‖v-p‖ < (s-r)/3) : ‖run v - run p‖ ≤ runCost 1 * ‖v-p‖ := by
  have hm (z : Data N) (hz : z ∈ ball p ((s-r)/3)) := h.window hs (v := z)
    (by rwa [mem_ball,dist_eq_norm] at hz)
  exact (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => ((hm z hz).run_jet 1).smooth.differentiableAt (by norm_num))
    (fun z hz => ((hm z hz).run_jet (0+1)).derivative.value)
    (mem_ball_self ((norm_nonneg _).trans_lt hv)) (by rwa [mem_ball,dist_eq_norm])

end Zone

theorem margin (_hr : Room r) (hs : Room s) (hrs : r < s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) [NeZero N] (p v : Data N),
      Zone r p → ‖v-p‖ < δ → Zone s v := by
  have hpos := sub_pos.mpr hrs
  refine ⟨min ((s-r)/3) ((s-r)/(1+|runCost 1|)),by positivity,?_⟩
  intro N _ p v hp hv
  obtain ⟨hd,he⟩ := lt_min_iff.mp hv
  have hu := hp.run_lipschitz hs hd
  have hh := (lt_div_iff₀ (by positivity : 0 < 1 + |runCost 1|)).mp he
  have hw := (le_abs_self (runCost 1))
  have hw' := mul_le_mul_of_nonneg_right hw (norm_nonneg (v-p))
  obtain ⟨hx,ht,_⟩ := hp.variation v
  exact ⟨hs,hp.window hs hd,by linarith only [hx,hd,hrs],by linarith only [ht,hd,hrs],
    by linarith only [norm_sub_norm_le (run v) (run p),hp.motion,hu,hw',hh,norm_nonneg (v-p)]⟩
end KS.Microscopic.Path
