import KSRefinement.MomentumStrip
import KSRefinement.ContourMean

/-!
# The normalized Brillouin-zone average

Each of the three directions can serve as the innermost variable.
This permits one contour shift to give decay for the maximum norm.
-/

noncomputable section
namespace KS.Brillouin
open Fiber Strip Finset Real Set
open scoped ComplexConjugate

def point (a b d : ℝ) : Momentum := ![a,b,d]

def avg (f : Momentum → ℂ) := mean fun a => mean fun b => mean fun d => f (point a b d)

def coeff (F : Point → ℂ) (n : Cover.Site) :=
  avg fun θ => character (center θ) n * F (center θ)

variable {f g : Momentum → ℂ} {F : Point → ℂ} {A R : ℝ}

@[fun_prop] theorem point_continuous {X : Type} [TopologicalSpace X] {a b d : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hd : Continuous d) :
    Continuous (fun x => point (a x) (b x) (d x)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hd

theorem point_eta (θ : Momentum) : point (θ 0) (θ 1) (θ 2) = θ := by
  funext i; fin_cases i <;> rfl

theorem avg_const_mul (u : ℂ) (f : Momentum → ℂ) :
    avg (fun θ => u * f θ) = u * avg f := by simp only [avg,mean_const_mul]

theorem avg_mul_const (u : ℂ) (f : Momentum → ℂ) :
    avg (fun θ => f θ * u) = avg f * u := by simp only [avg,mean_mul_const]

theorem avg_conj (f : Momentum → ℂ) :
    avg (fun θ => conj (f θ)) = conj (avg f) := by simp only [avg,mean_conj]

theorem avg_neg (f : Momentum → ℂ) :
    avg (fun θ => f (-θ)) = avg f := by
  have he (a b d) : - point a b d = point (-a) (-b) (-d) := by
    funext i; fin_cases i <;> rfl
  unfold avg
  simp only [he]
  rw [← mean_neg (fun a => mean fun b => mean fun d => f (point a b d))]
  congr 1
  funext a
  rw [← mean_neg (fun b => mean fun d => f (point (-a) b d))]
  congr 1
  funext b
  exact mean_neg (fun d => f (point (-a) (-b) d))

theorem avg_norm (hf : ∀ θ, ‖f θ‖ ≤ A) : ‖avg f‖ ≤ A :=
  mean_norm fun _ => mean_norm fun _ => mean_norm fun _ => hf _

theorem mean_inner_continuous (hf : Continuous f) (a : ℝ) :
    Continuous (fun b => mean fun d => f (point a b d)) := by
  apply mean_continuous
  unfold Function.uncurry
  fun_prop

theorem mean_outer_continuous (hf : Continuous f) :
    Continuous (fun a => mean fun b => mean fun d => f (point a b d)) := by
  apply mean_continuous
  unfold Function.uncurry
  apply mean_continuous
  unfold Function.uncurry
  fun_prop

theorem avg_sub (hf : Continuous f) (hg : Continuous g) :
    avg (fun θ => f θ - g θ) = avg f - avg g := by
  unfold avg
  rw [← mean_sub (mean_outer_continuous hf) (mean_outer_continuous hg)]
  congr 1
  funext a
  rw [← mean_sub (mean_inner_continuous hf a) (mean_inner_continuous hg a)]
  congr 1
  funext b
  exact mean_sub (by fun_prop) (by fun_prop)

theorem swap_last (hf : Continuous f) :
    avg f = mean (fun a => mean fun d => mean fun b => f (point a b d)) := by
  unfold avg
  congr 1
  funext a
  exact mean_swap (f := fun b d => f (point a b d)) (by unfold Function.uncurry; fun_prop)

theorem swap_first (hf : Continuous f) :
    avg f = mean (fun b => mean fun d => mean fun a => f (point a b d)) := by
  rw [avg,mean_swap (f := fun a b => mean fun d => f (point a b d)) (by
    unfold Function.uncurry
    apply mean_continuous
    unfold Function.uncurry
    fun_prop)]
  congr 1
  funext b
  exact mean_swap (f := fun a d => f (point a b d)) (by unfold Function.uncurry; fun_prop)

theorem avg_slice (hf : Continuous f) (i : Dir)
    (hs : ∀ θ : Momentum, ‖mean (fun t => f (Function.update θ i t))‖ ≤ A) :
    ‖avg f‖ ≤ A := by
  fin_cases i
  · rw [swap_first hf]
    refine mean_norm fun b => mean_norm fun d => ?_
    have he (a : ℝ) : point a b d = Function.update (point 0 b d) 0 a := by
      funext j; fin_cases j <;> simp [point,Function.update]
    exact (congrArg (fun g => ‖mean g‖) (funext fun t => congrArg f (he t))).le.trans (hs _)
  · rw [swap_last hf]
    refine mean_norm fun a => mean_norm fun d => ?_
    have he (b : ℝ) : point a b d = Function.update (point a 0 d) 1 b := by
      funext j; fin_cases j <;> simp [point,Function.update]
    exact (congrArg (fun g => ‖mean g‖) (funext fun t => congrArg f (he t))).le.trans (hs _)
  refine mean_norm fun a => mean_norm fun b => ?_
  have he (d : ℝ) : point a b d = Function.update (point a b 0) 2 d := by
    funext j; fin_cases j <;> simp [point,Function.update]
  exact (congrArg (fun g => ‖mean g‖) (funext fun t => congrArg f (he t))).le.trans (hs _)

end KS.Brillouin
