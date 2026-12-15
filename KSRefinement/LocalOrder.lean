import KSRefinement.LineGrowth

/-!
# Orders of vanishing at the zero field

These estimates are local in each fixed periodic problem. The constants
need no uniformity in the period since the result extracted from them
is an exact Taylor coefficient.
-/
noncomputable section
namespace KS.Smooth
open Filter Topology Set
variable {n j : ℕ} {a b A B C D R s t : ℝ}

variable {E F G : Type} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedAddCommGroup G]
  {f g : E → F} {h : F → G}

def Vanishes (n : ℕ) (f : E → F) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 (0:E), ‖f x‖ ≤ C*‖x‖^n

theorem near_zero (hs : 0 < s) : ∀ᶠ x in 𝓝 (0:E), ‖x‖ < s :=
  (continuousAt_id (x := (0:E))).norm.eventually (gt_mem_nhds (by simpa using hs))

namespace Vanishes

theorem ball (hf : Vanishes n f) :
    ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖ < s → ‖f x‖ ≤ C*‖x‖^n := by
  obtain ⟨C,hc,h⟩ := hf
  obtain ⟨s,hs,h'⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨s,hs,C,hc,fun x hx => h' (by simpa using hx)⟩

theorem congr (hf : Vanishes n f) (he : g =ᶠ[𝓝 0] f) : Vanishes n g := by
  obtain ⟨C,hc,h⟩ := hf
  exact ⟨C,hc,by filter_upwards [he,h] with x hx hx'; rwa [hx]⟩

theorem zero : Vanishes n (fun _ : E => (0:F)) :=
  ⟨0,le_rfl,Eventually.of_forall fun _ => by simp⟩

theorem identity : Vanishes 1 (fun x : E => x) :=
  ⟨1,zero_le_one,Eventually.of_forall fun _ => by simp⟩

theorem lower (hf : Vanishes n f) (hj : j ≤ n) : Vanishes j f := by
  obtain ⟨C,hc,h⟩ := hf
  refine ⟨C,hc,?_⟩
  filter_upwards [h,near_zero (E := E) zero_lt_one] with x hx hx'
  exact hx.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg _) hx'.le hj) hc)

theorem add (hf : Vanishes n f) (hg : Vanishes n g) : Vanishes n (fun x => f x + g x) := by
  obtain ⟨C,hc,h⟩ := hf
  obtain ⟨D,hd,h'⟩ := hg
  refine ⟨C+D,add_nonneg hc hd,?_⟩
  filter_upwards [h,h'] with x hx hx'
  rw [add_mul]
  exact (norm_add_le ..).trans (add_le_add hx hx')

theorem sub (hf : Vanishes n f) (hg : Vanishes n g) : Vanishes n (fun x => f x - g x) := by
  obtain ⟨C,hc,h⟩ := hf
  obtain ⟨D,hd,h'⟩ := hg
  refine ⟨C+D,add_nonneg hc hd,?_⟩
  filter_upwards [h,h'] with x hx hx'
  rw [add_mul]
  exact (norm_sub_le ..).trans (add_le_add hx hx')

theorem sum {ι : Type} {s : Finset ι} {u : ι → E → F}
    (hu : ∀ i ∈ s, Vanishes n (u i)) : Vanishes n (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n) (E := E) (F := F))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

theorem prod {v : E → G} (hf : Vanishes n f) (hv : Vanishes n v) :
    Vanishes n (fun x => (f x,v x)) := by
  obtain ⟨C,hc,h⟩ := hf
  obtain ⟨D,hd,h'⟩ := hv
  refine ⟨max C D,le_max_of_le_left hc,?_⟩
  filter_upwards [h,h'] with x hx hx'
  rw [Prod.norm_def]
  exact max_le (hx.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
    (hx'.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))

theorem tendsto (hf : Vanishes 1 f) : Tendsto f (𝓝 0) (𝓝 0) := by
  obtain ⟨C,_,h⟩ := hf
  simp only [pow_one] at h
  exact squeeze_zero_norm' h (by simpa using
    (tendsto_const_nhds (x := C)).mul (show Tendsto (fun x : E => x) (𝓝 0) (𝓝 0) from tendsto_id).norm)

theorem comp (hh : Vanishes n h) (hf : Vanishes 1 f) : Vanishes n (fun x => h (f x)) := by
  obtain ⟨D,hd,h'⟩ := hh
  have ht := hf.tendsto
  obtain ⟨C,hc,hf'⟩ := hf
  refine ⟨D*C^n,by positivity,?_⟩
  filter_upwards [ht.eventually h',hf'] with x hx hx'
  rw [pow_one] at hx'
  rw [mul_assoc,← mul_pow]
  exact hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' _) hd)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem of_bound (hr : 0 < R) (hb : ∀ x, ‖x‖ < R → AtBound 1 f x B) (hf : f 0 = 0) :
    Vanishes 1 f := by
  have hz : ‖(0:E)‖ < R := by simpa using hr
  refine ⟨B,(hb _ hz).nonneg,?_⟩
  filter_upwards [near_zero (E := E) hr] with x hx
  simpa [hf] using AtBound.ball_change hb hx hz

theorem derivative {f : E → ℝ} (hf : Vanishes (n+1) f)
    (hr : 0 < R) (hb : ∀ x, ‖x‖ < R → AtBound (n+1) f x B) :
    Vanishes n (fderiv ℝ f) := by
  obtain ⟨s,hs,C,hc,h⟩ := hf.ball
  have hr' := lt_min hr hs
  obtain ⟨D,hd,h'⟩ := polynomial_dir
    (fun x hx => hb x (lt_min_iff.mp hx).1)
    (hb 0 (by simpa using hr)).nonneg hc
    (fun x hx => h x (lt_min_iff.mp hx).2)
  refine ⟨D,hd,?_⟩
  filter_upwards [near_zero (E := E) (half_pos hr')] with x hx
  exact h' x hx


omit [NormedSpace ℝ E] in
theorem apply_map {L : E → F →L[ℝ] ℝ} (hl : Vanishes n L) (hf : Vanishes j f) :
    Vanishes (n+j) (fun x => L x (f x)) := by
  obtain ⟨C,hc,h⟩ := hl
  obtain ⟨D,hd,h'⟩ := hf
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [h,h'] with x hx hx'
  exact ((L x).le_opNorm _).trans ((mul_le_mul hx hx' (norm_nonneg _) (by positivity)).trans_eq
    (by rw [pow_add]; ring))

omit [NormedSpace ℝ F] in
theorem ray {u : E → ℝ} (h : Vanishes (n+1) u) (v : E) :
    Tendsto (fun t : ℝ => u (t • v) / t^n) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C,hc,h⟩ := h
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hv := ht.smul (tendsto_const_nhds (x := v))
  rw [zero_smul] at hv
  have hu := (tendsto_const_nhds (x := C*‖v‖^(n+1))).mul ht.norm
  rw [norm_zero,mul_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [hv.eventually h,self_mem_nhdsWithin] with t hx ht'
  have hn : t ≠ 0 := ht'
  rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hn) _)]
  rw [norm_smul,mul_pow] at hx
  exact hx.trans_eq (by ring)

omit [NormedSpace ℝ E] in
theorem shift {u : F → ℝ} (hr : 0 < R) (hb : ∀ z, ‖z‖ < R → AtBound 2 u z B)
    (hf : Vanishes 1 f) (hg : Vanishes 1 g) (he : Vanishes n (fun x => f x-g x)) :
    Vanishes n (fun x => fderiv ℝ u (f x) - fderiv ℝ u (g x)) := by
  obtain ⟨C,hc,h⟩ := he
  have hB := (hb _ (by simpa using hr : ‖(0:F)‖ < R)).nonneg
  refine ⟨B*C,by positivity,?_⟩
  filter_upwards [h,hf.tendsto.eventually (near_zero hr),hg.tendsto.eventually (near_zero hr)]
    with x hx hx' hx''
  rw [mul_assoc]
  exact (AtBound.ball_change (fun y hy => (hb y hy).derivative) hx' hx'').trans
    (mul_le_mul_of_nonneg_left hx hB)

omit [NormedSpace ℝ E] in
theorem linearized {u : F → ℝ} (hr : 0 < R) (hb : ∀ z, ‖z‖ < R → AtBound 2 u z B)
    (hf : Vanishes 1 f) (hg : Vanishes 1 g) (he : Vanishes n (fun x => f x-g x)) :
    Vanishes (n+n) (fun x => u (f x) - u (g x) - fderiv ℝ u (g x) (f x-g x)) := by
  obtain ⟨C,hc,h⟩ := he
  have hB := (hb _ (by simpa using hr : ‖(0:F)‖ < R)).nonneg
  refine ⟨B*C*C,by positivity,?_⟩
  have h1 := (hf.sub hg).tendsto.norm.add hg.tendsto.norm
  rw [norm_zero,add_zero] at h1
  filter_upwards [h,h1.eventually (gt_mem_nhds hr)] with x hx hx'
  let L := fderiv ℝ u (g x)
  let J := Metric.closedBall (g x) ‖f x-g x‖
  have hy (y) (hy' : y ∈ J) : ‖y-g x‖ ≤ ‖f x-g x‖ := by
    rwa [Metric.mem_closedBall,dist_eq_norm] at hy'
  have hR (y) (hy' : y ∈ J) : ‖y‖ < R :=
    (show ‖y‖ ≤ ‖y-g x‖ + ‖g x‖ by simpa using norm_add_le (y-g x) (g x)).trans_lt
      ((add_le_add (hy y hy') le_rfl).trans_lt hx')
  have hg' := hR _ (Metric.mem_closedBall_self (norm_nonneg _))
  have hd (y) (hy' : y ∈ J) :=
    ((hb y (hR y hy')).smooth.differentiableAt (by norm_num)).hasFDerivAt.sub L.hasFDerivAt
  have hm (y) (hy' : y ∈ J) : ‖fderiv ℝ (fun z => u z-L z) y‖ ≤ B*‖f x-g x‖ := by
    rw [(hd _ hy').fderiv]
    exact (AtBound.ball_change (fun z hz => (hb z hz).derivative) (hR y hy') hg').trans
      (mul_le_mul_of_nonneg_left (hy y hy') hB)
  have ht := (convex_closedBall (g x) ‖f x-g x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy' => (hd y hy').differentiableAt) hm (Metric.mem_closedBall_self (norm_nonneg _))
    (show f x ∈ J by rw [Metric.mem_closedBall,dist_eq_norm])
  rw [map_sub,show fderiv ℝ u (g x) = L from rfl,sub_sub_sub_comm]
  exact ht.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hx hB) hx (norm_nonneg _)
    (by positivity)).trans_eq (by rw [pow_add]; ring))

omit [NormedSpace ℝ E] in
theorem corrected {u : F → ℝ} {L : E → F →L[ℝ] ℝ}
    (hr : 0 < R) (hb : ∀ z, ‖z‖ < R → AtBound 2 u z B)
    (hf : Vanishes 1 f) (hg : Vanishes 1 g) (he : Vanishes n (fun x => f x-g x))
    (hj : j ≤ n) (hl : Vanishes j (fun x => fderiv ℝ u (g x) - L x)) :
    Vanishes (j+n) (fun x => u (f x) - u (g x) - L x (f x-g x)) := by
  apply (((linearized hr hb hf hg he).lower (Nat.add_le_add_right hj n)).add
    (hl.apply_map he)).congr
  filter_upwards with x
  simp only [ContinuousLinearMap.sub_apply]
  ring

end Vanishes
end KS.Smooth
