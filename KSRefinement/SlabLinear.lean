import KSRefinement.CollarTest

/-!
# Linear combinations of twice differentiable link functions
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}

variable {f g : Config N → ℝ} {e : Link N} {j : Fin 3}

variable {h s δ b K D : ℝ} {J : ℕ} {E : Config N → ℝ} {u : ℕ → Config N → ℝ}

namespace Regular
omit [NeZero N]

theorem const (c : ℝ) : Regular (fun _ : Config N => c) := by
  have hz (e : Link N) (j : Fin 3) (a : ℝ) :
      diff e j (fun _ => a) = fun _ => 0 := by funext; simp [diff]
  refine ⟨continuous_const,fun e j => ?_,fun e j => ?_,fun _ _ _ =>
    differentiableAt_const _,fun e j U => ?_⟩
  · rw [hz]; exact continuous_const
  · rw [hz,hz]; exact continuous_const
  rw [hz]
  exact differentiableAt_const _

theorem diff_add (hf : Regular f) (hg : Regular g) (e : Link N) (j : Fin 3) :
    diff e j (fun W => f W + g W) = fun W => diff e j f W + diff e j g W :=
  funext fun W => ((hf.at_zero e j W).add (hg.at_zero e j W)).deriv

theorem second_add (hf : Regular f) (hg : Regular g) (e : Link N) (j : Fin 3) :
    diff e j (diff e j (fun W => f W + g W)) =
      fun W => diff e j (diff e j f) W + diff e j (diff e j g) W := by
  rw [hf.diff_add hg]
  exact funext fun W => ((hf.twice e j W).add (hg.twice e j W)).deriv

theorem add (hf : Regular f) (hg : Regular g) : Regular (fun W => f W + g W) := by
  refine ⟨hf.cont.add hg.cont,fun e j => ?_,fun e j => ?_,fun e j U =>
    (hf.exists₁ e j U).add (hg.exists₁ e j U),fun e j U => ?_⟩
  · rw [hf.diff_add hg]
    exact (hf.first e j).add (hg.first e j)
  · rw [hf.second_add hg]
    exact (hf.second e j).add (hg.second e j)
  rw [hf.diff_add hg]
  exact (hf.exists₂ e j U).add (hg.exists₂ e j U)

theorem smul (hf : Regular f) (a : ℝ) : Regular (fun W => a * f W) :=
  (const a).mul hf

theorem first_smul (hf : Regular f) (a : ℝ) (e : Link N) (j : Fin 3) :
    diff e j (fun W => a * f W) = fun W => a * diff e j f W :=
  funext fun W => ((hf.at_zero e j W).const_mul a).deriv

theorem second_smul (hf : Regular f) (a : ℝ) (e : Link N) (j : Fin 3) :
    diff e j (diff e j (fun W => a * f W)) = fun W => a * diff e j (diff e j f) W := by
  rw [hf.first_smul]
  exact funext fun W => ((hf.twice e j W).const_mul a).deriv

theorem sum {I : Type*} {S : Finset I} {F : I → Config N → ℝ}
    (hF : ∀ i ∈ S, Regular (F i)) : Regular (fun W => ∑ i ∈ S, F i W) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (hF _ (mem_insert_self ..)).add (ih fun l hl => hF _ (mem_insert_of_mem hl))

theorem first_sum {I : Type*} {S : Finset I} {F : I → Config N → ℝ}
    (hF : ∀ i ∈ S, Regular (F i)) (e : Link N) (j : Fin 3) :
    diff e j (fun W => ∑ i ∈ S, F i W) = fun W => ∑ i ∈ S, diff e j (F i) W := by
  funext W
  exact (HasDerivAt.fun_sum fun i hi => (hF i hi).at_zero e j W).deriv

theorem second_sum {I : Type*} {S : Finset I} {F : I → Config N → ℝ}
    (hF : ∀ i ∈ S, Regular (F i)) (e : Link N) (j : Fin 3) :
    diff e j (diff e j (fun W => ∑ i ∈ S, F i W)) =
      fun W => ∑ i ∈ S, diff e j (diff e j (F i)) W := by
  rw [first_sum hF]
  exact funext fun W => (HasDerivAt.fun_sum fun i hi => (hF i hi).twice e j W).deriv

end Regular

namespace WKB

def terms (J : ℕ) (h : ℝ) (u : ℕ → Config N → ℝ) (W : Config N) :=
  ∑ i ∈ range (J+1), h^i * u i W

def series (J : ℕ) (h c : ℝ) (E : Config N → ℝ) (u : ℕ → Config N → ℝ)
    (W : Config N) := c + (-h⁻¹) * E W + terms J h u W

omit [NeZero N]
variable (hE : Regular E) (hu : ∀ i ≤ J, Regular (u i))

include hu in
theorem smooth_terms (h : ℝ) : Regular (terms J h u) :=
  Regular.sum (F := fun i W => h^i * u i W) fun i hi =>
    (hu i (Nat.le_of_lt_succ (mem_range.mp hi))).smul _

include hE hu in
theorem smooth_series (h c : ℝ) : Regular (series J h c E u) :=
  ((Regular.const c).add (hE.smul _)).add (smooth_terms hu h)

include hu in
theorem first_terms (h : ℝ) (e : Link N) (j : Fin 3) :
    diff e j (terms J h u) = fun W => ∑ i ∈ range (J+1), h^i * diff e j (u i) W := by
  unfold terms
  rw [Regular.first_sum (F := fun i W => h^i * u i W)
    (fun i hi => (hu i (Nat.le_of_lt_succ (mem_range.mp hi))).smul _)]
  funext W
  exact sum_congr rfl fun i hi =>
    congrFun ((hu i (Nat.le_of_lt_succ (mem_range.mp hi))).first_smul _ e j) W

include hu in
theorem second_terms (h : ℝ) (e : Link N) (j : Fin 3) :
    diff e j (diff e j (terms J h u)) =
      fun W => ∑ i ∈ range (J+1), h^i * diff e j (diff e j (u i)) W := by
  unfold terms
  rw [Regular.second_sum (F := fun i W => h^i * u i W)
    (fun i hi => (hu i (Nat.le_of_lt_succ (mem_range.mp hi))).smul _)]
  funext W
  exact sum_congr rfl fun i hi =>
    congrFun ((hu i (Nat.le_of_lt_succ (mem_range.mp hi))).second_smul _ e j) W

include hE hu in
theorem first_series (h c : ℝ) (e : Link N) (j : Fin 3) :
    diff e j (series J h c E u) =
    fun W => -h⁻¹ * diff e j E W + ∑ i ∈ range (J+1), h^i * diff e j (u i) W := by
  unfold series
  rw [((Regular.const c).add (hE.smul _)).diff_add (smooth_terms hu h),
    (Regular.const c).diff_add (hE.smul _),first_terms hu,hE.first_smul]
  have hz : diff e j (fun _ => c) = fun _ => 0 := by funext; simp [diff]
  simp only [hz,zero_add]

include hE hu in
theorem second_series (h c : ℝ) (e : Link N) (j : Fin 3) :
    diff e j (diff e j (series J h c E u)) =
    fun W => -h⁻¹ * diff e j (diff e j E) W +
      ∑ i ∈ range (J+1), h^i * diff e j (diff e j (u i)) W := by
  unfold series
  rw [((Regular.const c).add (hE.smul _)).second_add (smooth_terms hu h),
    (Regular.const c).second_add (hE.smul _),second_terms hu,hE.second_smul]
  have hz (a : ℝ) : diff e j (fun _ => a) = fun _ => 0 := by funext; simp [diff]
  simp only [hz,zero_add]

end WKB
end KS.Microscopic
