import KSRefinement.ShiftedMultiplier
import KSRefinement.EquilibriumGauge

/-!
# Repeating the full constrained Euler system on larger periods

Testing against repeated inputs suffices by invariance under the
finite translations preserving the smaller period cell.
-/
noncomputable section
namespace KS.Flat
open Axial Block Cube Cover Grid
open scoped Matrix Classical
set_option synthInstance.maxSize 1024

variable {N T k L : ℕ} [NeZero N] [NeZero T] [NeZero L] {S : Schedule} {A : Interaction S}
  {m : ℕ} {B : Links} {z : Source N T k → ℝ} {p : Target N T → ℝ} {b δ : ℝ}

theorem repeatFine_bound (x : Source N T k → ℝ) : ‖repeatFine N T k L x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i =>
    (norm_le_pi_norm (array x (site i.1.val.1,i.1.val.2)) i.2).trans (array_bound x _)

theorem repeatCoarse_bound (x : Target N T → ℝ) : ‖repeatCoarse N T L x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i =>
    norm_le_pi_norm x ((project N T (site i.1.1),i.1.2),i.2)

theorem feed_repeat (x : Target N T → ℝ) :
    feed (repeatCoarse N T L x) = feed x := by
  funext ⟨a,i⟩ j
  change x ((project N T (site (project (N*L) (T*L) a)),i),j) = x ((project N T a,i),j)
  rw [project_down (dvd_mul_right N L) (dvd_mul_right T L) (project_site _)]

theorem Equilibrium.enlarge (h : Equilibrium A m B z p b) (hA : A.Regular)
    (hp : Repeats N T B) (hB : Axial.Regular δ B) (hd : 0 ≤ δ)
    (hb : b < 1/3) (hs : 48*(640^k*(12*b+δ)) < 1) (L : ℕ) [NeZero L] :
    Equilibrium A m B (repeatFine N T k L z) (repeatCoarse N T L p) b := by
  let F := repeatFine N T k L
  let q := repeatCoarse N T L p
  let f := lagrange (k := k) A m B q
  have hr : ‖F z‖ ≤ b := (repeatFine_bound z).trans h.size
  refine ⟨hr,(repeatCoarse_bound p).trans h.multiplier,?_,?_⟩
  · rw [background,array_repeat]
    exact h.feasible
  have hpos := (norm_nonneg _).trans h.size
  have hn : 0 ≤ 12*b+δ := by positivity
  have hv := (hard_smooth 1 (background_regular hB hd h.size) hn hs).differentiableAt (by simp)
  have hw := (hard_smooth 1 (background_regular hB hd hr) hn hs).differentiableAt (by simp)
  have ht := (stationary_iff hA (h.size.trans_lt hb) hv).mp h.stationary
  apply (stationary_iff hA (hr.trans_lt hb) hw).mpr
  have hf : DifferentiableAt ℝ f (F z) := (lagrange_deriv hA (hr.trans_lt hb) hw q m).differentiableAt
  suffices fderiv ℝ f (F z) = 0 by
    rw [← this]
    exact hf.hasFDerivAt
  apply invariant_vanish
  · intro v hv x
    have hm : moveBy v (feed q) = feed q := by
      unfold q
      rw [feed_repeat,feed_period p hv]
    have hl : f ∘ slide (N*L) (T*L) k v = f :=
      lagrange_slide (hp.enlarge (dvd_mul_right ..) (dvd_mul_right ..)) (hp.translate hv) hm A m
    have he : slide (N*L) (T*L) k v (F z) = F z := slide_repeat hv z
    have hf' := hf
    rw [← he] at hf'
    have hh := congrArg (fun g => fderiv ℝ g (F z) x) hl
    simp only [fderiv_comp _ hf' (slide (N*L) (T*L) k v).differentiableAt,
      ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,he] at hh
    exact hh
  intro y
  have hh : HasFDerivAt (f ∘ F) (0 : (Source N T k → ℝ) →L[ℝ] ℝ) z := by
    rw [show f ∘ F = (L:ℝ)^3 • lagrange A m B p from lagrange_repeat hp A m p]
    simpa only [smul_zero] using ht.const_smul ((L:ℝ)^3)
  exact DFunLike.congr_fun ((hf.hasFDerivAt.comp z F.hasFDerivAt).unique hh) y

end KS.Flat
