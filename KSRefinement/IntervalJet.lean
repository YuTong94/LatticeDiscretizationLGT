import KSRefinement.AtBound
import KSRefinement.SegmentIntegral

/-!
# Finite derivative bounds for parameter integrals

Joint smoothness near a compact interval justifies differentiation
under the integral. The bound uses only the derivatives in the first
variable on the interval at the base point.
-/
noncomputable section
namespace KS.Smooth
open Filter Topology Set MeasureTheory Metric
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {x : E}

def intervalMean (g : E × ℝ → F) (y : E) := ∫ t in (0:ℝ)..1, g (y,t)
def fstDiff (g : E × ℝ → F) (u : E × ℝ) : E →L[ℝ] F :=
  (fderiv ℝ g u).comp (ContinuousLinearMap.inl ℝ E ℝ)

def OnFiber (n : ℕ) (g : E × ℝ → F) (x : E) :=
  ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ n g (x,t)

namespace OnFiber
variable {g : E × ℝ → F}

theorem lower (h : OnFiber n g x) {j : ℕ} (hj : j ≤ n) : OnFiber j g x :=
  fun t ht => (h t ht).of_le (by exact_mod_cast hj)

theorem eventually (h : OnFiber n g x) : ∀ᶠ y in 𝓝 x, OnFiber n g y := by
  let W := {u | ContDiffAt ℝ n g u}
  have hs : ({x} : Set E) ×ˢ Icc (0:ℝ) 1 ⊆ interior W := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    have : y = x := hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr ((h t ht).eventually (by simp))
  obtain ⟨u,v,hu,_,hx,ht,he⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hs
  filter_upwards [hu.mem_nhds (hx (mem_singleton x))] with y hy
  exact fun t h' => interior_subset (s := W) (he (show (y,t) ∈ u ×ˢ v from ⟨hy,ht h'⟩))

theorem integrable (h : OnFiber n g x) :
    IntervalIntegrable (fun t : ℝ => g (x,t)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => ((h t ht).continuousAt.comp
    (f := fun s : ℝ => (x,s)) (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

theorem diff (h : OnFiber (n+1) g x) : OnFiber n (fstDiff g) x :=
  fun t ht => ((h t ht).fderiv_right (m := n) (by simp)).clm_comp contDiffAt_const

theorem at_fst (h : OnFiber 1 g x) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasFDerivAt (fun y => g (y,t)) (fstDiff g (x,t)) x := by
  have hd := ((h t ht).differentiableAt (by simp)).hasFDerivAt
  exact hd.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))

/-- A compact time interval supplies a uniform dominating constant
on a neighborhood in the parameter space, even in infinite dimension. -/
theorem bounded_near (h : OnFiber n g x) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0:ℝ) 1, ‖g (y,t)‖ ≤ C := by
  let K := ({x} : Set E) ×ˢ Icc (0:ℝ) 1
  have hc : ContinuousOn g K := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    have : y = x := hy
    subst y
    exact (h t ht).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_singleton.prod isCompact_Icc).exists_bound_of_continuousOn hc
  let W := {z | ‖g z‖ < C+1}
  have hs : K ⊆ interior W := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    have : y = x := hy
    subst y
    have he := (hC (x,t) ⟨mem_singleton _,ht⟩).trans_lt (lt_add_one C)
    exact mem_interior_iff_mem_nhds.mpr ((h t ht).continuousAt.norm (gt_mem_nhds he))
  obtain ⟨u,v,hu,_,hx,ht,he⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hs
  refine ⟨C+1,?_⟩
  filter_upwards [hu.mem_nhds (hx (mem_singleton x))] with y hy
  intro t ht'
  exact le_of_lt (interior_subset (s := W) (he (show (y,t) ∈ u ×ˢ v from ⟨hy,ht ht'⟩)))

theorem integral_derivative (h : OnFiber 1 g x) :
    HasFDerivAt (intervalMean g) (intervalMean (fstDiff g) x) x := by
  obtain ⟨C,hC⟩ := h.diff.bounded_near
  obtain ⟨δ,hδ,hx⟩ := Metric.mem_nhds_iff.mp (h.eventually.and hC)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le'' (μ := volume) (bound := fun _ => C)
    (F := fun y t => g (y,t)) (F' := fun y t => fstDiff g (y,t))
    (Metric.ball_mem_nhds x hδ) ?_ h.integrable h.diff.integrable.def'.aestronglyMeasurable ?_
    intervalIntegrable_const ?_
  · filter_upwards [h.eventually] with y hy
    exact hy.integrable.def'.aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact fun y hy => (hx hy).2 t (Ioc_subset_Icc_self ht)
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact fun y hy => (hx hy).1.at_fst t (Ioc_subset_Icc_self ht)

theorem smooth (h : OnFiber (n+1) g x) : ContDiffAt ℝ n (intervalMean g) x := by
  induction n generalizing F with
  | zero =>
    exact contDiffAt_zero.mpr ⟨_,h.eventually,fun _ hy =>
      hy.integral_derivative.continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    exact ⟨intervalMean (fstDiff g),⟨_,(h.lower (show 1 ≤ n+1+1 by omega)).eventually,
      fun _ hy => hy.integral_derivative⟩,ih h.diff⟩


section Scalar
variable {g : E × ℝ → ℝ} {B : ℝ}

def fiberDir (g : E × ℝ → ℝ) (u : E) (p : E × ℝ) := fstDiff g p u

theorem dir (h : OnFiber (n+1) g x) (u : E) : OnFiber n (fiberDir g u) x :=
  fun t ht => (h.diff t ht).clm_apply contDiffAt_const

theorem dir_eq (h : OnFiber 1 g x) (u : E) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (fun y => fiberDir g u (y,t)) =ᶠ[𝓝 x] fixedDir (fun y => g (y,t)) u := by
  filter_upwards [h.eventually] with y hy
  exact (DFunLike.congr_fun (hy.at_fst t ht).fderiv u).symm

theorem integral_dir (h : OnFiber 1 g x) (u : E) :
    fixedDir (intervalMean g) u x = intervalMean (fiberDir g u) x := by
  rw [fixedDir,h.integral_derivative.fderiv]
  exact ContinuousLinearMap.intervalIntegral_apply h.diff.integrable u

theorem value_bound (hf : ∀ t ∈ Icc (0:ℝ) 1, AtBound n (fun y => g (y,t)) x B) :
    ‖intervalMean g x‖ ≤ B := by
    have hh (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) : ‖g (x,t)‖ ≤ B := by
      rw [uIoc_of_le zero_le_one] at ht
      exact (hf t (Ioc_subset_Icc_self ht)).value
    simpa only [intervalMean,sub_zero,abs_one,mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hh

theorem mean_bound (h : OnFiber (n+1) g x)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, AtBound n (fun y => g (y,t)) x B) :
    AtBound n (intervalMean g) x B := by
  induction n generalizing g with
  | zero => exact AtBound.zero (by simpa using h.smooth) (value_bound hf)
  | succ n ih =>
    have h0 := value_bound hf
    have hb := (norm_nonneg _).trans h0
    have h1 := h.lower (show 1 ≤ n+1+1 by omega)
    refine (AtBound.succ h.smooth h0 hb (fun u hu => ?_)).mono (max_self _).le
    have hh := ih (h.dir u) (fun t ht =>
      ((hf t ht).fixedDir_le hu).congr (h1.dir_eq u t ht))
    refine AtBound.congr ?_ (f := intervalMean (fiberDir g u)) ?_
    · exact hh
    · filter_upwards [h1.eventually] with y hy
      exact hy.integral_dir u

end Scalar

end OnFiber
end KS.Smooth
