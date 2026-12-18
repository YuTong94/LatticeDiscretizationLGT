import KSRefinement.Transport
import KSRefinement.Chessboard
import KSRefinement.Rate

/-!
# Effective action comparison on a common grid

This file connects the two-family coefficient induction, integration on
positive fibers, total variation of normalized densities, and the
mixed-scale recurrence. The shell approximation and the mixed recurrence
are explicit hypotheses. No bound on the TV distance is assumed.
-/

noncomputable section
open MeasureTheory Real
namespace KS

/-- The constants do not depend on the cutoff pair. k counts dyadic
halvings in one ordinary blocking step. -/
structure Parameters where
  k : ℕ
  hk : 0 < k
  A : ℝ
  hA : 1 ≤ A
  c : ℝ
  hc : 0 < c
  K : ℝ
  hK : 1 ≤ K
  T : ℝ

abbrev Coefficients (P : Parameters) :=
  Iteration.ComparisonData (ℕ × ℕ) 5 ((2:ℝ)^P.k) (1/8)

def CoeffBound {P : Parameters} (H : Coefficients P) (C : ℝ) : Prop :=
  0 < C ∧ ∀ d i (n : ℕ), ‖H.x d i n - H.y d i n‖ ≤
    C * exp (-(1/8:ℝ) * (n * log ((2:ℝ)^P.k)))

/-- One endpoint before and after restricting the history. -/
structure Regular {X : Type} [MeasurableSpace X] (μ : Measure X)
    (P : Parameters) (z : ℝ) where
  event : Set X
  measurable : MeasurableSet event
  law : Measure X
  prob : IsProbabilityMeasure law
  conditional : ∀ s, MeasurableSet s → μ.real (s ∩ event) = law.real s * μ.real event
  failures : Chessboard.History P.c P.A (exp z) (μ.real eventᶜ)

/-- The same lower threshold works for every cutoff and every number of steps. -/
def TailBound (P : Parameters) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ z f, t ≤ z → Chessboard.History P.c P.A (exp z) f → f ≤ rare P.c z

theorem terminal_threshold (P : Parameters) : ∃ t, TailBound P t := by
  obtain ⟨N, hN⟩ := Chessboard.history_bound P.c P.A P.hc
  refine ⟨max 0 N, le_max_left _ _, ?_⟩
  intro z f hz h
  have h₀ : 0 ≤ z := le_trans (le_max_left _ _) hz
  have hn : N ≤ exp z := (le_trans (le_max_right _ _) hz).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp z))
  apply (hN (exp z) f hn h).trans
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr P.hc.le)
  rw [← Real.exp_mul]
  exact exp_le_exp.mpr (by linarith)

/-- One finite sequence of fiber integrations. Its terminal trial
density and exact density are read out on the common coarse space Y.
The parameter a here is the starting mesh after any preliminary step.
The error from that step can be included in η. -/
structure ShellApprox (Y : Type) (A y : ℝ) where
  X : ℕ → Type
  [space : ∀ n, MeasurableSpace (X n)]
  steps : ℕ
  kernel : ∀ n, X (n+1) → Measure (X n)
  exactWeight : ∀ n, X n → ℝ
  trialWeight : ∀ n, X n → ℝ
  η : ℝ
  ε : ℕ → ℝ
  shell : Transport.Shells steps kernel exactWeight trialWeight η ε
  a : ℝ
  s : ℝ
  B : ℝ
  D : ℝ
  start : 0 < a
  ratio : 1 < s
  seed : 0 ≤ B
  cost : 0 ≤ D
  seed_le : η ≤ B * a ^ 2
  step_le : ∀ j, j < steps → ε j ≤ D * (a * s ^ j) ^ 2
  prefactor : B + D / (s ^ 2 - 1) ≤ A / 2
  final_mesh : a * s ^ steps = exp (-y)
  readout : Y → X steps

attribute [instance] ShellApprox.space

namespace ShellApprox
variable {Y : Type} {A y : ℝ} (S : ShellApprox Y A y)
def density (u : Y) := S.exactWeight S.steps (S.readout u)
def trial (u : Y) := S.trialWeight S.steps (S.readout u)

theorem error : Transport.LogError (A/2 * exp (-2*y)) S.density S.trial := by
  have h := S.shell.quadratic S.ratio S.seed S.cost S.seed_le S.step_le (le_refl _)
  rw [S.final_mesh, sq (exp (-y)), ← exp_add, show -y + -y = -2*y by ring] at h
  have e := h.weaken (mul_le_mul_of_nonneg_right S.prefactor (exp_pos _).le)
    (fun x => (S.shell.nonneg _ le_rfl x).1) (fun x => (S.shell.nonneg _ le_rfl x).2)
  obtain ⟨c, hc, h⟩ := e
  exact ⟨c, hc, fun u => h.upper (S.readout u), fun u => h.lower (S.readout u)⟩
end ShellApprox

/-- The same evaluation rule at the two cutoffs. The bound on the
difference is the sum over cells and the maximum of the coefficient
differences. The shared support is allowed to have zero density.
No decay in the coefficients is postulated here. -/
structure Evaluation {P : Parameters} (H : Coefficients P)
    (r : ℕ × ℕ) (x y : ℝ) (Y : Type) where
  left : ShellApprox Y P.A y
  right : ShellApprox Y P.A y
  depth : ℕ
  depth_eq : (depth:ℝ) * log ((2:ℝ)^P.k) = x-y
  support : Y → ℝ
  support_nonneg : ∀ u, 0 ≤ support u
  test : Y → (∀ d, H.E d) → ℝ
  lipschitz : ∀ u v w (R : ℝ), 0 ≤ R → (∀ d, ‖v d - w d‖ ≤ R) →
    |test u v - test u w| ≤ P.A * exp (4*y) * R
  left_formula : ∀ u, left.trial u = support u * exp (test u (fun d => H.x d r depth))
  right_formula : ∀ u, right.trial u = support u * exp (test u (fun d => H.y d r depth))

private theorem compare_weight {a b r s : ℝ} (hs : 0 ≤ s) (h : a - b ≤ r) :
    s * exp a ≤ exp r * (s * exp b) := by
  rw [mul_left_comm (exp r), ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hs

variable {P : Parameters} {H : Coefficients P} {r : ℕ × ℕ} {x y z C t : ℝ}
  {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

omit [MeasurableSpace Y] in
theorem Evaluation.transfer (V : Evaluation H r x y Y) (hc : CoeffBound H C) :
    Transport.LogError (P.A*C*exp (4*y-(x-y)/8)) V.left.trial V.right.trial := by
  have step (u : Y) : |V.test u (fun d => H.x d r V.depth) -
      V.test u (fun d => H.y d r V.depth)| ≤ P.A*C*exp (4*y-(x-y)/8) := by
    have hb (d) := hc.2 d r V.depth
    have e := V.lipschitz u _ _ _ (mul_nonneg hc.1.le (exp_pos _).le) hb
    rw [V.depth_eq, show -(1/8:ℝ)*(x-y) = -((x-y)/8) by ring] at e
    rw [sub_eq_add_neg (4*y), exp_add]
    exact e.trans_eq (by ring)
  refine ⟨1, one_pos, ?_, ?_⟩
  · intro u
    rw [one_mul, V.left_formula, V.right_formula]
    exact compare_weight (V.support_nonneg u) (abs_le.mp (step u)).2
  · intro u
    rw [one_mul, V.left_formula, V.right_formula]
    exact compare_weight (V.support_nonneg u) (by linarith [(abs_le.mp (step u)).1])

/-- At b both pushforwards have normalized regular densities obtained by
integrating from their own microscopic meshes. -/
structure CoarseData (H : Coefficients P) (r : ℕ × ℕ) (x y : ℝ)
    (μ : Measure X) (ν : Measure Z) (p : X → Y) (q : Z → Y) where
  first : Regular μ P y
  second : Regular ν P y
  eval : Evaluation H r x y Y
  reference : Measure Y
  norm₁ : Comparison.NormalizedDensity (first.law.map p) reference eval.left.density
  norm₂ : Comparison.NormalizedDensity (second.law.map q) reference eval.right.density

theorem CoarseData.tv {μ : Measure X} {ν : Measure Z} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {p : X → Y} {q : Z → Y}
    (D : CoarseData H r x y μ ν p q) (hp : Measurable p) (hq : Measurable q)
    (hc : CoeffBound H C) (ht : TailBound P t) (hy : t ≤ y) :
    Comparison.tv (μ.map p) (ν.map q) ≤ lawCost P.A C P.c x y := by
  let := D.first.prob
  let := D.second.prob
  let : IsProbabilityMeasure (D.first.law.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (D.second.law.map q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  have heq : P.A/2*exp (-2*y) + P.A*C*exp (4*y-(x-y)/8) + P.A/2*exp (-2*y)
      = logCost P.A C x y := by unfold logCost; ring
  have hn := logCost_nonneg (x := x) (y := y) P.hA hc.1
  have hh := Transport.two_trial_tv D.norm₁ D.norm₂ D.eval.left.error D.eval.right.error
    (D.eval.transfer hc) (heq.symm ▸ hn)
  rw [heq] at hh
  have h₁ := ht.2 y _ hy D.first.failures
  have h₂ := ht.2 y _ hy D.second.failures
  apply (Comparison.tv_le_regular hp hq D.first.measurable D.second.measurable
    D.first.conditional D.second.conditional).trans
  exact (add_le_add (add_le_add hh h₁) h₂).trans_eq (by unfold lawCost; ring)

end KS
