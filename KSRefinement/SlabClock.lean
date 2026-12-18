import KSRefinement.SlabPointwise

/-!
# Differentiation of the transported series in physical time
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

namespace WKB
variable {W V U : Config N}

variable {A Y : ℝ → Config N → ℝ} {v y : ℕ → ℝ → Config N → ℝ}

def value (J : ℕ) (d h : ℝ) (A : ℝ → Config N → ℝ) (v : ℕ → ℝ → Config N → ℝ)
    (s : ℝ) := series J h (Collar.normLog N d h s) (A s) (fun i => v i s)

def rate (J : ℕ) (h : ℝ) (Y : ℝ → Config N → ℝ) (y : ℕ → ℝ → Config N → ℝ)
    (s : ℝ) := slope J h s (Y s) (fun i => y i s)

theorem log_time (hh : 0 < h) (hA : LogTime A Y) (hv : ∀ i ≤ J, LogTime (v i) (y i))
    (d : ℝ) : LogTime (value J d h A v) (rate J h Y y) := by
  refine ⟨fun t => smooth_series (hA.spatial t) (fun i hi => (hv i hi).spatial t) _ _,
    fun t => ?_,fun t ht W => ?_,fun t ht W => ?_⟩
  · exact (continuous_const.fun_add (continuous_const.fun_mul (hA.slope t))).fun_add
      (continuous_finsetSum _ fun i hi =>
        continuous_const.fun_mul ((hv i (Nat.le_of_lt_succ (mem_range.mp hi))).slope t))
  · have hc := (Collar.normLog_deriv N d hh ht).continuousAt
    refine ⟨((hc.comp (x := (t,W)) (g := Collar.normLog N d h) (f := Prod.fst) continuousAt_fst).fun_add
      ((continuousAt_const (y := -h⁻¹)).fun_mul (hA.joint t ht W).1)).fun_add ?_,
      (((continuousAt_const (y := -(Collar.dimension N/2))).div (continuousAt_fst (p := (t,W))) ht.ne').fun_add
        ((continuousAt_const (y := -h⁻¹)).fun_mul (hA.joint t ht W).2)).fun_add ?_⟩
    · exact tendsto_finsetSum _ fun i hi =>
        continuousAt_const.fun_mul ((hv i (Nat.le_of_lt_succ (mem_range.mp hi))).joint t ht W).1
    exact tendsto_finsetSum _ fun i hi =>
      continuousAt_const.fun_mul ((hv i (Nat.le_of_lt_succ (mem_range.mp hi))).joint t ht W).2
  exact ((Collar.normLog_deriv N d hh ht).fun_add ((hA.derivative t ht W).const_mul _)).fun_add
    (HasDerivAt.fun_sum fun i hi =>
      ((hv i (Nat.le_of_lt_succ (mem_range.mp hi))).derivative t ht W).const_mul _)

omit [NeZero N] in
theorem rescale (ha : 0 < a) (H : LogTime A Y) :
    LogTime (fun t => A (t/a)) (fun t W => Y (t/a) W / a) := by
  refine ⟨fun t => H.spatial _,fun t => (H.slope _).div_const a,fun t ht W => ?_,
    fun t ht W => ?_⟩
  · have hc : Continuous (fun p : ℝ × Config N => (p.1/a,p.2)) :=
      (continuous_fst.div_const _).prodMk continuous_snd
    have hj := H.joint (t/a) (div_pos ht ha) W
    exact ⟨hj.1.comp (x := (t,W)) (g := uncurry A) (f := fun p : ℝ × Config N => (p.1/a,p.2)) hc.continuousAt,
      (hj.2.comp (x := (t,W)) (g := uncurry Y) (f := fun p : ℝ × Config N => (p.1/a,p.2)) hc.continuousAt).div_const _⟩
  have hd := (H.derivative (t/a) (div_pos ht ha) W).comp t ((hasDerivAt_id' t).div_const a)
  simpa only [comp_def,one_div,div_eq_mul_inv,one_mul] using hd

end WKB
end KS.Microscopic
