import KSRefinement.ShellCoefficients
import KSRefinement.IntervalJet
import KSRefinement.ConstraintForm

/-!
# Calculus of bounded insertions in a fixed finite Gaussian shell

Only existence of finite bounds is needed to identify the intrinsic
coefficients. The separate uniform estimates control the remainder.
-/
noncomputable section
namespace KS.Shell
open Finset MeasureTheory
open scoped NNReal

variable {J : Type} [Fintype J] [DecidableEq J]
    {F G : Row J → ℝ} {k n : ℕ} {C : ℝ}

def RegularTest (k : ℕ) (F : Row J → ℝ) := ∃ C, Rows k F C

theorem Rows.test (h : Rows k F C) : RegularTest k F := ⟨C,h⟩

namespace RegularTest

theorem continuous (h : RegularTest k F) : Continuous F := h.choose_spec.continuous

theorem bounded (h : RegularTest k F) : Bounded F := h.choose_spec.bounded

theorem lower (h : RegularTest k F) (hn : n ≤ k) : RegularTest n F :=
  (h.choose_spec.lower hn).test

theorem diff (h : RegularTest (k+1) F) : Differentiable ℝ F := h.choose_spec.1

theorem part (h : RegularTest (k+1) F) (i : J) : RegularTest k (partialD i F) := by
  obtain ⟨b,_,hb⟩ := h.choose_spec.2.2
  exact (hb i).test

theorem succ (hd : Differentiable ℝ F) (hb : ∃ a, ∀ x, |F x| ≤ a)
    (hp : ∀ i, RegularTest k (partialD i F)) : RegularTest (k+1) F := by
  obtain ⟨a,ha⟩ := hb
  choose B hB using hp
  exact ⟨max a (∑ i, B i),hd,fun x => (ha x).trans (le_max_left ..),B,le_max_right ..,hB⟩

theorem add (h : RegularTest k F) (g : RegularTest k G) : RegularTest k (fun x => F x + G x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  induction k generalizing F G a b with
  | zero =>
    exact ⟨a+b,ha.continuous.add hb.continuous,fun x =>
      (abs_add_le _ _).trans (add_le_add (ha.bound x) (hb.bound x))⟩
  | succ k ih =>
    obtain ⟨c,hc,hc'⟩ := ha.2.2
    obtain ⟨d,hd,hd'⟩ := hb.2.2
    refine succ (ha.1.add hb.1) ⟨a+b,fun x =>
      (abs_add_le _ _).trans (add_le_add (ha.bound x) (hb.bound x))⟩ fun i => ?_
    have he : partialD i (fun x => F x + G x) = fun x => partialD i F x + partialD i G x := by
      funext x
      rw [partialD,((ha.1 x).hasFDerivAt.add (hb.1 x).hasFDerivAt).fderiv]
      rfl
    rw [he]
    exact ih (c i) (hc' i) (d i) (hd' i)

theorem mul (h : RegularTest k F) (g : RegularTest k G) : RegularTest k (fun x => F x * G x) := by
  induction k generalizing F G with
  | zero =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := g
    refine ⟨a*b,ha.continuous.mul hb.continuous,fun x => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (ha.bound x) (hb.bound x) (abs_nonneg _) ha.nonneg
  | succ k ih =>
    have he (i : J) : partialD i (fun x => F x * G x) =
        fun x => F x * partialD i G x + G x * partialD i F x := by
      funext x
      rw [partialD,((h.diff x).hasFDerivAt.mul (g.diff x).hasFDerivAt).fderiv]
      simp only [partialD,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    refine succ (h.diff.mul g.diff) ⟨h.choose*g.choose,fun x => ?_⟩ fun i => ?_
    · rw [abs_mul]
      exact mul_le_mul (h.choose_spec.bound x) (g.choose_spec.bound x) (abs_nonneg _)
        h.choose_spec.nonneg
    rw [he]
    exact (ih (h.lower (Nat.le_succ k)) (g.part i)).add
      (ih (g.lower (Nat.le_succ k)) (h.part i))

theorem smooth_one (h : RegularTest (k+1) F) : ContDiff ℝ 1 F := by
  refine contDiff_one_iff_fderiv.mpr ⟨h.diff,?_⟩
  have he : fderiv ℝ F = fun x => ∑ i, partialD i F x •
      (ContinuousLinearMap.proj i : Row J →L[ℝ] ℝ) := by
    funext x
    ext v
    exact (Flat.fderiv_grad F x v).trans (Flat.pairing_apply _ _).symm
  rw [he]
  exact continuous_finset_sum _ fun i _ => (h.part i).continuous.smul continuous_const


open KS.Smooth

/-- Moments along the ray from the origin. The exponent counts how many
derivatives have fallen on this radial average. -/
def ray (m : ℕ) (F : Row J → ℝ) (x : Row J) :=
  ∫ t in (0:ℝ)..1, t^m * F (t • x)

omit [Fintype J] [DecidableEq J] in
theorem ray_zero (m : ℕ) (F : Row J → ℝ) : ray m F 0 = ((m:ℝ)+1)⁻¹ * F 0 := by
  simp only [ray,smul_zero,intervalIntegral.integral_mul_const,integral_pow]
  simp

theorem ray_bound (h : RegularTest k F) (m : ℕ) (x : Row J) :
    |ray m F x| ≤ h.choose := by
  have he (s : ℝ) (hs : s ∈ Set.uIoc (0:ℝ) 1) : ‖s^m * F (s • x)‖ ≤ h.choose := by
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hs.1.le]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs.1.le hs.2)).trans
      (h.choose_spec.bound _)
  simpa [Real.norm_eq_abs,ray] using intervalIntegral.norm_integral_le_of_norm_le_const he

theorem ray_fiber (h : RegularTest (k+1) F) (m : ℕ) (x : Row J) :
    OnFiber 1 (fun p : Row J × ℝ => p.2^m * F (p.2 • p.1)) x := by
  have hs := h.smooth_one
  exact fun t _ => (show ContDiff ℝ 1 (fun p : Row J × ℝ => p.2^m * F (p.2 • p.1))
    from (contDiff_snd.pow m).mul (hs.comp (contDiff_snd.smul contDiff_fst))).contDiffAt

theorem ray_part (h : RegularTest (k+1) F) (m : ℕ) (i : J) :
    partialD i (ray m F) = ray (m+1) (partialD i F) := by
  funext x
  have hf := h.ray_fiber m x
  refine (hf.integral_dir (unit i)).trans ?_
  unfold intervalMean ray
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  rw [show OnFiber.fiberDir _ (unit i) (x,t) = _ from
    (hf.dir_eq (unit i) t ht).self_of_nhds]
  have hd := (((h.diff (t • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t)).const_mul (t^m))
  change fderiv ℝ (fun y : Row J => t^m * F (t • y)) x (unit i) = _
  rw [show fderiv ℝ (fun y : Row J => t^m * F (t • y)) x = _ from hd.fderiv]
  simp [partialD,pow_succ,mul_assoc]

theorem average (h : RegularTest k F) (m : ℕ) : RegularTest k (ray m F) := by
  induction k generalizing F m with
  | zero =>
    refine ⟨h.choose,?_,h.ray_bound m⟩
    have hc := h.continuous
    unfold ray
    fun_prop
  | succ k ih =>
    refine succ (fun x => (h.ray_fiber m x).integral_derivative.differentiableAt)
      ⟨h.choose,h.ray_bound m⟩ fun i => ?_
    rw [h.ray_part]
    exact ih (h.part i) _

theorem split (h : RegularTest (k+1) F) (x : Row J) :
    F x = F 0 + ∑ i, x i * ray 0 (partialD i F) x := by
  simpa [ray,divisor,radial] using radial_step h.diff (fun i => (h.part i).continuous) x 0

end RegularTest
end KS.Shell
