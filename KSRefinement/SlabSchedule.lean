import KSRefinement.SlabRestart

/-!
# The preliminary dyadic step and the two families

Only k possible initial arrays occur for a grouping factor 2^k.
The index to the source is the base-two logarithm of the current
ratio to the microscopic mesh. The nonlinear estimates are imposed
on this single map, before either trajectory is formed.
-/

noncomputable section
namespace KS.Block
open Iteration Rooted
open Cover (Component)
open Finset

abbrev Endpoint := (ℕ × ℕ) × Bool

def logRatio (a : Endpoint) : ℕ := if a.2 then a.1.2 - a.1.1 else 0
def finer (r : ℕ) : Endpoint := ((0,r),true)

@[simp] theorem logRatio_finer (r : ℕ) : logRatio (finer r) = r := by simp [logRatio,finer]

structure Schedule where
  c : ℝ
  k : ℕ
  μ : ℝ
  short : SlabTime.Short c
  steps : 0 < k
  positive : 0 < μ
  reserve : μ < SlabTime.exponent c / 2

namespace Schedule
variable (S : Schedule)

def s := 2^S.k
theorem grouping : 2 ≤ S.s := Nat.le_self_pow S.steps.ne' _

def G : Geometry (ℕ × ℕ) :=
  ⟨S.c,S.s,logRatio,S.μ,S.short,S.grouping,S.positive,S.reserve⟩

def stage (a : Endpoint) (m : ℕ) := logRatio a + S.k*m

def remainder (r : ℕ) : Fin S.k := ⟨r % S.k,Nat.mod_lt r S.steps⟩
def base (r : ℕ) := finer (S.remainder r)
def depth (r : ℕ) := r / S.k

theorem stage_base (r m : ℕ) : S.stage (S.base r) (S.depth r + m) = r + S.k*m := by
  simp only [stage,base,logRatio_finer,remainder,depth,mul_add,← add_assoc,Nat.mod_add_div]

theorem ratio (a : Endpoint) (m : ℕ) : S.G.ratio a m = 2^(S.stage a m) := by
  change 2^logRatio a * (2^S.k)^m = 2^(logRatio a + S.k*m)
  rw [pow_add,pow_mul]

theorem decompose (r : ℕ) :
    2^r = 2^(S.remainder r).val * S.s^(S.depth r) ∧ 2^(S.remainder r).val < S.s := by
  have h := S.stage_base r 0
  simp only [Nat.add_zero,mul_zero] at h
  refine ⟨?_,pow_lt_pow_right₀ (by norm_num : 1 < (2:ℕ)) (S.remainder r).isLt⟩
  simpa only [G,Geometry.ratio,base,logRatio_finer] using
    ((S.ratio (S.base r) (S.depth r)).trans (congrArg (fun t => 2^t) h)).symm

end Schedule

abbrev Rule (d : Degree 5) (E : Type) := ℕ → Earlier d → E

/-- Uniform control in the number of microscopic dyadic refinements. -/
structure Local (S : Schedule) {d : Degree 5} {E : Type} [NormedAddCommGroup E]
    (F : Rule d E) : Prop where
  envelope : ∃ (A : ℝ) (k : ℕ), 0 ≤ A ∧
    ∀ j (z : Earlier d) (R : ℝ), 0 ≤ R → (∀ e, ‖z e‖ ≤ R) →
      ‖F j z‖ ≤ A * (1+R)^k
  lipschitz : ∀ R : ℝ, 0 < R →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i j n (z w : Earlier d) (δ : ℝ), 0 ≤ δ →
      (∀ e, ‖z e‖ ≤ R) → (∀ e, ‖w e‖ ≤ R) → (∀ e, ‖z e - w e‖ ≤ δ) →
      ‖F (i+S.k*n) z - F (j+S.k*n) w‖ ≤ K * (δ + (rate S.s)^n)

structure Interaction (S : Schedule) where
  seed : Fin S.k → Jets
  source : ∀ d : Degree 5, Rule d (Space Component d)

namespace Interaction
variable {S : Schedule} (A : Interaction S)

def Regular : Prop := ∀ d, ¬d.Gaussian → Local S (A.source d)

def inputs (v : Endpoint → Jets) : Inputs S.G where
  start d a := v a d
  source d a m := A.source d (S.stage a m)

/-- The first array is only used at the finitely many starting ratios. -/
def first := A.inputs (fun a => A.seed (S.remainder (logRatio a)))

/-- All trajectories beginning with a preliminary step, indexed by the
full dyadic logarithm of the ratio. -/
def atRatio (r : ℕ) : Jets := A.first.run (S.base r) (S.depth r)

def common := A.inputs (fun a => A.atRatio (logRatio a))

theorem shifted (a : Endpoint) (m : ℕ) (d : Degree 5) :
    A.common.x d a m = A.first.x d (S.base (logRatio a)) (S.depth (logRatio a)+m) := by
  refine A.common.restart A.first a _ _ ?_ (fun _ _ => rfl) ?_ m d
  · rw [S.ratio,S.ratio,← Nat.add_zero (S.depth (logRatio a)),S.stage_base]
    rfl
  intro e _ n
  change A.source e (S.stage a n) = A.source e (S.stage (S.base _) (S.depth _ + n))
  rw [S.stage_base]
  rfl

theorem unique_path (a : Endpoint) (m : ℕ) (d : Degree 5) :
    A.common.x d a m = A.atRatio (S.stage a m) d := by
  have hb : S.base (S.stage a m) = S.base (logRatio a) := by
    simp only [Schedule.base,Schedule.stage,Schedule.remainder,Nat.add_mul_mod_self_left]
  have hd : S.depth (S.stage a m) = S.depth (logRatio a) + m := by
    exact Nat.add_mul_div_left _ _ S.steps
  rw [A.shifted,atRatio,hb,hd]
  rfl

theorem bounds (h : A.Regular) (v : Endpoint → Jets)
    (hv : ∀ d, ¬d.Gaussian → ∃ B : ℝ, 0 ≤ B ∧ ∀ a, ‖v a d‖ ≤ B) :
    (A.inputs v).Bounds where
  initial := hv
  envelope d hd := by
    obtain ⟨B,k,hb,he⟩ := (h d hd).envelope
    exact ⟨B,k,hb,fun a m => he (S.stage a m)⟩
  lipschitz d hd R hR := by
    obtain ⟨K,hk,hl⟩ := (h d hd).lipschitz R hR
    exact ⟨K,hk,fun a m => hl (logRatio (a,false)) (logRatio (a,true)) m⟩

theorem first_bounds (h : A.Regular) : A.first.Bounds := by
  apply A.bounds h
  intro d _
  refine ⟨∑ i, ‖A.seed i d‖,sum_nonneg (fun i _ => norm_nonneg _),fun a => ?_⟩
  exact single_le_sum (f := fun i : Fin S.k => ‖A.seed i d‖) (fun _ _ => norm_nonneg _)
    (mem_univ (S.remainder (logRatio a)))

theorem initial (h : A.Regular) : ∃ B : ℝ, 0 < B ∧ ∀ r d, ‖A.atRatio r d‖ ≤ B := by
  obtain ⟨B,hb,hB⟩ := A.first.uniform (A.first_bounds h)
  exact ⟨B,hb,fun r d => hB d (S.base r) (S.depth r)⟩

theorem common_bounds (h : A.Regular) : A.common.Bounds := by
  obtain ⟨B,hb,hB⟩ := A.initial h
  exact A.bounds h _ (fun d _ => ⟨B,hb.le,fun a => hB (logRatio a) d⟩)

theorem comparison (h : A.Regular) :
    ∃ C : ℝ, 0 < C ∧ ∀ d i m,
      ‖A.common.x d (i,false) m - A.common.x d (i,true) m‖ ≤ C * (rate S.s)^m :=
  A.common.difference (A.common_bounds h)

end Interaction
end KS.Block
