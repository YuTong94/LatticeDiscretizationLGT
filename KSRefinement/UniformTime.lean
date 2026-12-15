import KSRefinement.SlabOperator

/-!
# Differentiating a family of continuous functions on a compact space

Joint continuity of the pointwise time derivative supplies a single
neighborhood on which the mean value estimate is uniform.
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}

variable {f g : Config N → ℝ} {e : Link N} {j : Fin 3}

section Time
variable {X E : Type} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℝ}

omit [NormedSpace ℝ E] in
theorem uniform_near {D : ℝ → C(X,E)}
    (h : ∀ x, ContinuousAt (fun p : ℝ × X => D p.1 p.2) (s,x))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝 s, ∀ x, ‖D r x - D s x‖ ≤ ε := by
  let W := {p : ℝ × X | ‖D p.1 p.2 - D s p.2‖ < ε}
  have hw : ({s} : Set ℝ) ×ˢ (Set.univ : Set X) ⊆ interior W := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    have : t = s := ht
    subst t
    have hc := ((h x).sub ((D s).continuous.comp continuous_snd).continuousAt).norm
    exact mem_interior_iff_mem_nhds.mpr (hc (gt_mem_nhds (by
      simp only [comp_apply,sub_self,norm_zero]; exact he)))
  obtain ⟨u,v,hu,_,hs,hv,hh⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hw
  filter_upwards [hu.mem_nhds (hs (mem_singleton s))] with t ht
  intro x
  exact le_of_lt (interior_subset (s := W) (hh (show (t,x) ∈ u ×ˢ v from ⟨ht,hv (Set.mem_univ x)⟩)))

theorem uniform_time_derivative {F D : ℝ → C(X,E)}
    (h : ∀ x, ContinuousAt (fun p : ℝ × X => D p.1 p.2) (s,x))
    (hd : ∀ᶠ r in 𝓝 s, ∀ x, HasDerivAt (fun u => F u x) (D r x) r) :
    HasDerivAt F (D s) s := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff_ball.mp (hd.and (uniform_near h he))
  filter_upwards [ball_mem_nhds (0:ℝ) hδ] with y hy
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ ε * ‖y‖)).mpr
  intro x
  let g (t : ℝ) := F t x - (t-s) • D s x
  have hg (t) (ht : t ∈ ball s δ) :
      HasDerivWithinAt g (D t x - D s x) (ball s δ) t := by
    have ha := (((hasDerivAt_id' t).sub_const s).smul_const (D s x))
    rw [one_smul] at ha
    exact ((hh t ht).1 x).sub ha |>.hasDerivWithinAt
  have h' : s+y ∈ ball s δ := by
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hy
  have hl := (convex_ball s δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg (fun t ht => (hh t ht).2 x) (mem_ball_self hδ) h'
  simp only [g,sub_self,zero_smul,sub_zero,add_sub_cancel_left] at hl
  simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply]
  rwa [sub_right_comm]

end Time
end KS.Microscopic
