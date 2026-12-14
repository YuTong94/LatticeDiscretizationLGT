import KSRefinement.SmoothDensity
import KSRefinement.ChartSmoothBox

/-!
# A global extension of the exponential link chart

Only the extension is used to dominate derivatives of infinite series.
It agrees with the exact chart on an open box whose size is independent
of both periods, the coarse field and the number of binary steps.
-/
noncomputable section
namespace KS
open Axial Cover Cube Wilson Filter Topology Finset
open scoped Classical

namespace Smooth

theorem iterated_eq {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E}
    (h : f =ᶠ[𝓝 x] g) (n : ℕ) : iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  exact (h.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq h.eq_of_nhds n

theorem Letter.linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : F → SU2} {n : ℕ} {a : ℝ}
    (hu : Letter n u a) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    Letter n (u ∘ L) a := by
  unfold Letter at hu
  refine ⟨zero_le_one,hu.rate,hu.smooth.comp L.contDiff,fun j hj x => ?_⟩
  change ‖iteratedFDeriv ℝ j ((fun y => (u y : Q)) ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hu.smooth x (by exact_mod_cast hj)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hu.estimate j hj _))
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL)

def clip (a : Color) := Cube.rotate (Real.smoothTransition (2 - ‖Cube.embed a‖^2) • a)

theorem clip_smooth (n : ℕ) : ContDiff ℝ n (fun a => (clip a : Q)) := by
  have h : ContDiff ℝ n (fun a => ‖Cube.embed a‖^2) :=
    (contDiff_norm_sq ℝ).comp Cube.embed.contDiff
  have hr : ContDiff ℝ n (fun a => (Cube.rotate a : Q)) :=
    contDiff_iff_contDiffAt.mpr (Flat.rotate_smooth n)
  exact hr.comp ((Real.smoothTransition.contDiff.comp (contDiff_const.sub h)).smul contDiff_id)

theorem clip_inside {a : Color} (ha : ‖a‖ < 1/3) : clip a = Cube.rotate a := by
  have h := (embed_norm a).trans_lt (show 3*‖a‖ < 1 by linarith only [ha])
  rw [clip,Real.smoothTransition.one_of_one_le,one_smul]
  nlinarith only [h,norm_nonneg (Cube.embed a)]

theorem clip_outside {a : Color} (ha : 4 < ‖a‖) : clip a = 1 := by
  have he : ‖a‖ ≤ 2 * ‖Cube.embed a‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    simpa only [Real.norm_eq_abs,embed_coord] using tangent_le i (Cube.embed a)
  have h : 2 < ‖Cube.embed a‖ := by linarith only [ha,he]
  rw [clip,Real.smoothTransition.zero_of_nonpos,zero_smul,rotate_zero]
  nlinarith only [h]

theorem clip_bound (n : ℕ) : ∃ a : ℝ, 1 ≤ a ∧ Letter n clip a := by
  obtain ⟨a,ha,h⟩ := compact_bounds (isCompact_closedBall (0:Color) 4) (clip_smooth n)
  refine ⟨a,ha,zero_le_one,zero_le_one.trans ha,clip_smooth n,?_⟩
  intro j hj x
  by_cases hj' : j = 0
  · subst j
    simp [unit_norm]
  rw [one_mul]
  by_cases hx : ‖x‖ ≤ 4
  · exact (h j hj _ (by rwa [Metric.mem_closedBall,dist_zero_right])).trans (le_self_pow₀ ha hj')
  have he : (fun y => (clip y : Q)) =ᶠ[𝓝 x] fun _ => (1:Q) := by
    filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds (not_le.mp hx))] with y hy
    change 4 < ‖y‖ at hy
    rw [clip_outside hy]
    rfl
  rw [iterated_eq he, iteratedFDeriv_const_of_ne hj',Pi.zero_apply,norm_zero]
  exact pow_nonneg (zero_le_one.trans ha) _

end Smooth
namespace Flat
open Smooth

variable {N T k : ℕ} [NeZero N] [NeZero T]

def localColor (N T k : ℕ) [NeZero N] [NeZero T] (e : Edge) :
    (Source N T k → ℝ) →L[ℝ] Color :=
  LinearMap.mkContinuous
    (⟨⟨fun x => array x e,by
      intro x y
      funext i
      simp only [array, Cube.inflate, Pi.add_apply]
      split <;> simp⟩,fun t x => array_smul x t e⟩ :
      (Source N T k → ℝ) →ₗ[ℝ] Color) 1 fun x => (array_bound x e).trans_eq (one_mul _).symm

theorem localColor_bound (N T k : ℕ) [NeZero N] [NeZero T] (e : Edge) :
    ‖localColor N T k e‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => (array_bound x e).trans_eq (one_mul _).symm

def clipped (N T k : ℕ) (B : Links) (x : Source N T k → ℝ) : Links :=
  fun e => clip (array x e) * Cube.reference (2^k) B e

theorem clipped_inside (B : Links) {x : Source N T k → ℝ} (hx : ‖x‖ < 1/3) :
    clipped N T k B x = background N T k B x := by
  funext e
  rw [clipped,clip_inside ((array_bound _ _).trans_lt hx)]
  rfl

theorem controlled (n : ℕ) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ N T k, ∀ [NeZero N] [NeZero T], ∀ B,
      Controlled n (clipped N T k B) a := by
  obtain ⟨a,ha,h⟩ := clip_bound n
  refine ⟨a,ha,?_⟩
  intro N T k _ _ B e
  exact ((h.linear (localColor N T k e) (localColor_bound ..)).mul
    (Letter.const n (Cube.reference (2^k) B e))).mono (add_zero _).le

end Flat
end KS
