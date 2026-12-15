import KSRefinement.TrackHamilton

/-!
# Local superposition on continuous tracks

The function need only be smooth near the compact range at issue.
Taking derivatives with respect to the parameters does not require
smooth dependence on the time parameter of a track.
-/
noncomputable section
namespace KS.Microscopic.Path
open Filter Topology Set Metric Smooth
open scoped Classical
set_option synthInstance.maxSize 2048
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {n : ℕ} {A B : ℝ} {f : E → F} {q : Track E}

def Along (n : ℕ) (f : E → F) (q : Track E) := ∀ t, ContDiffAt ℝ n f (q t)

def lift (f : E → F) (q : Track E) : Track F :=
  if h : Continuous (fun t => f (q t)) then ⟨_,h⟩ else 0

theorem tube {X : Type} [TopologicalSpace X] {x : X} {S : Set (X × Time)}
    (h : ∀ t, S ∈ 𝓝 (x,t)) : ∀ᶠ y in 𝓝 x, ∀ t, (y,t) ∈ S := by
  have hs : ({x} : Set X) ×ˢ (univ : Set Time) ⊆ interior S := by
    rintro ⟨y,t⟩ ⟨hy,_⟩
    have he : y = x := hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h t)
  obtain ⟨u,v,hu,_,hx,ht,he⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hs
  filter_upwards [hu.mem_nhds (hx (mem_singleton x))] with y hy
  exact fun t => interior_subset (he (show (y,t) ∈ u ×ˢ v from ⟨hy,ht (mem_univ _)⟩))

namespace Along

theorem lower (h : Along n f q) {j : ℕ} (hj : j ≤ n) : Along j f q :=
  fun t => (h t).of_le (by exact_mod_cast hj)

theorem eventually (h : Along n f q) : ∀ᶠ p in 𝓝 q, Along n f p :=
  tube (S := {p : Track E × Time | ContDiffAt ℝ n f (p.1 p.2)}) fun t =>
    (continuous_eval.tendsto (q,t)).eventually ((h t).eventually (by simp))

theorem eval (h : Along n f q) (t : Time) : lift f q t = f (q t) := by
  have hc : Continuous (fun t => f (q t)) := continuous_iff_continuousAt.mpr fun t =>
    (h t).continuousAt.comp q.continuous.continuousAt
  rw [lift,dif_pos hc]
  rfl

theorem df (h : Along (n+1) f q) : Along n (fderiv ℝ f) q :=
  fun t => (h t).fderiv_right (by simp)

theorem near (h : Along n f q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ v in 𝓝 (0:E), ∀ t, ‖f (q t+v) - f (q t)‖ ≤ ε := by
  refine tube (S := {p : E × Time | ‖f (q p.2+p.1) - f (q p.2)‖ ≤ ε}) ?_
  intro t
  have hq : Continuous (fun p : E × Time => q p.2) := q.continuous.comp continuous_snd
  have hc : ContinuousAt (fun p : E × Time => f (q p.2+p.1)) (0,t) := by
    have h' : ContinuousAt f (q t+0) := by rw [add_zero]; exact (h t).continuousAt
    exact h'.comp (f := fun p : E × Time => q p.2+p.1) (hq.add continuous_fst).continuousAt
  have hk : ContinuousAt (fun p : E × Time => f (q p.2)) (0,t) :=
    (h t).continuousAt.comp (f := fun p : E × Time => q p.2) hq.continuousAt
  exact (hc.sub hk).norm (ge_mem_nhds (by simpa using he))

theorem differentiable_near (h : Along 1 f q) :
    ∀ᶠ v in 𝓝 (0:E), ∀ t, DifferentiableAt ℝ f (q t + v) := by
  refine tube (S := {p : E × Time | DifferentiableAt ℝ f (q p.2+p.1)}) ?_
  intro t
  have hc : Continuous (fun p : E × Time => q p.2+p.1) :=
    (q.continuous.comp continuous_snd).add continuous_fst
  apply (hc.tendsto (0,t)).eventually (p := fun z => DifferentiableAt ℝ f z)
  simp only [add_zero]
  filter_upwards [(h t).eventually (by simp)] with z hz
  exact hz.differentiableAt (by norm_num)

end Along

def applyLinear : Track (E →L[ℝ] F) →ₗ[ℝ] (Track E →ₗ[ℝ] Track F) :=
  LinearMap.mk₂ ℝ (fun (L : Track (E →L[ℝ] F)) (v : Track E) =>
    (⟨fun t => L t (v t),L.continuous.clm_apply v.continuous⟩ : Track F))
    (fun _ _ _ => ContinuousMap.ext fun _ => rfl)
    (fun _ _ _ => ContinuousMap.ext fun _ => rfl)
    (fun L v w => ContinuousMap.ext fun t => map_add (L t) (v t) (w t))
    (fun c L v => ContinuousMap.ext fun t => map_smul (L t) c (v t))

theorem applyLinear_le (L : Track (E →L[ℝ] F)) (v : Track E) :
    ‖applyLinear L v‖ ≤ ‖L‖ * ‖v‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg v))).mpr fun t => ?_
  exact ((L t).le_opNorm (v t)).trans (mul_le_mul (L.norm_coe_le_norm t)
    (v.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

def applyOne (L : Track (E →L[ℝ] F)) : Track E →L[ℝ] Track F :=
  (applyLinear L).mkContinuous ‖L‖ (applyLinear_le L)

theorem applyOne_linear : IsBoundedLinearMap ℝ (applyOne (E := E) (F := F)) := by
  refine ⟨⟨fun a b => ?_,fun a b => ?_⟩,1,zero_lt_one,fun L => ?_⟩
  · exact ContinuousLinearMap.ext fun v => ContinuousMap.ext fun t => rfl
  · exact ContinuousLinearMap.ext fun v => ContinuousMap.ext fun t => rfl
  rw [one_mul]
  exact (applyOne L).opNorm_le_bound (norm_nonneg L) (applyLinear_le L)

theorem applyOne_eq (L : Track (E →L[ℝ] F)) (v : Track E) (t : Time) :
    applyOne L v t = L t (v t) := rfl


namespace Along

theorem derivative (h : Along 1 f q) :
    HasFDerivAt (lift f) (applyOne (lift (fderiv ℝ f) q)) q := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff_ball.mp
    (h.differentiable_near.and (h.df.near he))
  have he' : ∀ᶠ v in 𝓝 (0 : Track E), Along 1 f (q+v) :=
    (continuous_const.add continuous_id : Continuous (fun v => q + v)).continuousAt.eventually
      (by simpa using h.eventually)
  filter_upwards [ball_mem_nhds (0:Track E) hδ,he'] with v hv hv'
  refine (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg _))).mpr fun t => ?_
  simp only [ContinuousMap.sub_apply,applyOne_eq,hv'.eval,h.eval,h.df.eval,ContinuousMap.add_apply]
  have hy (z : E) (hz : z ∈ ball (q t) δ) :=
    hh (z - q t) (mem_ball_zero_iff.mpr (by rwa [mem_ball,dist_eq_norm] at hz))
  have hd (z : E) (hz : z ∈ ball (q t) δ) : DifferentiableAt ℝ f z := by
    simpa using (hy z hz).1 t
  have hb (z : E) (hz : z ∈ ball (q t) δ) :
      ‖fderiv ℝ f z - fderiv ℝ f (q t)‖ ≤ ε := by
    simpa using (hy z hz).2 t
  have hw : q t + v t ∈ ball (q t) δ := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact (v.norm_coe_le_norm t).trans_lt (mem_ball_zero_iff.mp hv)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm t) he.le)
  simpa only [add_sub_cancel_left] using (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le'
    hd hb (mem_ball_self hδ) hw

theorem smooth (h : Along (n+1) f q) : ContDiffAt ℝ n (lift f) q := by
  induction n generalizing F with
  | zero =>
    exact contDiffAt_zero.mpr ⟨_,h.eventually,fun _ hy =>
      hy.derivative.continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    refine ⟨fun v => applyOne (lift (fderiv ℝ f) v),
      ⟨_,(h.lower (show 1 ≤ n+1+1 by omega)).eventually,fun _ hy => hy.derivative⟩,?_⟩
    have hh := ih (F := E →L[ℝ] F) h.df
    have hl : ContDiffAt ℝ n (applyOne (E := E) (F := F)) (lift (fderiv ℝ f) q) :=
      (applyOne_linear (E := E) (F := F)).contDiff.contDiffAt
    exact hl.comp (f := lift (fderiv ℝ f)) q hh

end Along


theorem track_bound {v : E → Track F} (hs : ContDiffAt ℝ n v x)
    (hu : ∀ t, AtBound n (fun y => v y t) x A) : AtBound n v x A := by
  have ha := (hu 0).nonneg
  refine ⟨ha,hs,fun k hk => Flat.multilinear_unit_bound ha _ fun m hm =>
    (ContinuousMap.norm_le _ ha).mpr fun t => ?_⟩
  let L : Track F →L[ℝ] F := ContinuousMap.evalCLM ℝ t
  have h : ‖iteratedFDeriv ℝ k (L ∘ v) x m‖ ≤ A := (hu t).apply hk hm
  rw [L.iteratedFDeriv_comp_left hs (by exact_mod_cast hk)] at h
  exact h

theorem track_eval {v : E → Track F} (h : AtBound n v x A) (t : Time) :
    AtBound n (fun y => v y t) x A :=
  h.contraction (ContinuousMap.evalCLM ℝ t) fun p => p.norm_coe_le_norm t

theorem Along.compose {v : E → Track F} {g : F → G} (h : Along (n+1) g (v x))
    (hv : AtBound n v x A) (hg : ∀ t, AtBound n g (v x t) B) :
    AtBound n (fun y => lift g (v y)) x (AtBound.compCost n B A) := by
  refine track_bound (h.smooth.comp (f := v) _ hv.smooth) fun t => ?_
  refine ((hg t).comp (f := fun y => v y t) (track_eval hv t)).congr ?_
  filter_upwards [hv.smooth.continuousAt.eventually h.eventually] with y hy
  exact hy.eval t

end KS.Microscopic.Path
