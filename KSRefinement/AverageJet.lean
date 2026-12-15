import KSRefinement.EnergyJet

/-!
# Uniform jets of the averaged constrained Hessian

Each differentiation inserts one factor of the segment parameter.
Consequently the common bound for the weight suffices at every order.
-/
noncomputable section
namespace KS
open Flat Smooth Decay Grid Filter Topology MeasureTheory Set Metric Block
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

namespace Flat
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {p : ℝ → ℝ} {g : E → ℝ} {x v : E} {a C D : ℝ} {n : ℕ}

theorem segment_bound (hp : Continuous p) (hp' : ∀ t ∈ Icc (0:ℝ) 1, ‖p t‖ ≤ D)
    (hx : ‖x‖ ≤ a) (hv : ‖v‖ < a)
    (hg : ∀ y, ‖y‖ ≤ 2*a → ∀ l : ℕ, ContDiffAt ℝ l g y)
    (h : ∀ t ∈ Icc (0:ℝ) 1, AtBound n g (x+t • v) C) :
    AtBound n (segmentIntegral p g x) v (D*C) := by
  induction n generalizing p g with
  | zero =>
    refine AtBound.zero (by simpa using segment_smooth hp hx hv hg 0) ?_
    unfold segmentIntegral
    have hh (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) : ‖p t • g (x+t • v)‖ ≤ D*C := by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      rw [norm_smul]
      exact mul_le_mul (hp' t ht') (h t ht').value (norm_nonneg _)
        ((norm_nonneg _).trans (hp' t ht'))
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hh
  | succ n ih =>
    have h' := ih hp hp' hg (fun t ht => (h t ht).lower (Nat.le_succ n))
    have he : max (D*C) (D*C) = D*C := max_self _
    refine (AtBound.succ (segment_smooth hp hx hv hg _) h'.value h'.nonneg
      (fun u hu => ?_)).mono he.le
    have ht (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖p t*t‖ ≤ D := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (by
        rw [Real.norm_eq_abs,abs_of_nonneg ht.1]; exact ht.2)).trans (hp' t ht)
    have hd := ih (hp.mul continuous_id) ht
      (fun y hy l => smooth_fixedDir (hg y hy (l+1)) u) (fun t ht => (h t ht).fixedDir_le hu)
    refine hd.congr ?_
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hv)] with w hw
    have hd' := segment_derivative hp hx (show ‖w‖ < a from hw)
      (g := g) fun z hz => hg z hz 1
    have hi := segment_integrable (hp.mul continuous_id) hx (show ‖w‖ < a from hw).le
      (g := fderiv ℝ g) fun z hz => ((hg z hz 1).fderiv_right (m := 0) (by simp)).continuousAt
    rw [fixedDir,hd'.fderiv]
    exact ContinuousLinearMap.intervalIntegral_apply hi u

end Flat

namespace Tile.ShellChart
variable {S : Schedule} {A : Interaction S} {k N T m : ℕ} [NeZero N] [NeZero T]
  {U : SpaceTime N T} {v : Source N T k → ℝ} (Q : ShellChart A k)

theorem on_segment (hv : ‖v‖ < Q.domainRadius) (m : ℕ) (U : SpaceTime N T)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Q.Inside m U (Q.center m U + t • v) := by
  unfold Inside
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv

theorem average_jet (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ v, ‖v‖ < Q.domainRadius →
        MatrixJet n (finePos N T k) (finePos N T k) a
          (morseMatrix (Q.energy m U) (Q.center m U)) v := by
  obtain ⟨a,ha⟩ := Q.energy_jet hA hR n
  refine ⟨a.scale 2,?_⟩
  intro N T _ _ m U hu v hv i j
  have hf := (Q.center_control hu m).1
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖morseWeight t‖ ≤ 2 := by
    rw [morseWeight,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [ht.1,ht.2]
  have he := segment_bound continuous_morseWeight hp hf.minimum.interior.le
    (hv.trans_le Q.P.top.inner_range) (g := fun z => hessian (Q.energy m U) z i j)
    (fun y hy => hessian_smooth (hf.smooth y hy) i j)
    (fun t ht => ha N T m U hu _ (Q.on_segment hv m U t ht) i j)
  refine he.mono ?_
  norm_num [KernelCost.weight,KernelCost.scale,mul_assoc]

end Tile.ShellChart
end KS
