import KSRefinement.JetBound

/-!
# Comparing two flat Taylor recursions

The Boolean index selects the two cutoffs in each pair. The one-family
induction supplies a single bounded ball for both sets of earlier jets.
On that ball we use the local source estimate, allowing an extra cutoff
error even at identical input jets. This gives the forcing estimate needed
by the two-family induction.
-/

noncomputable section
namespace KS
open Iteration Finset

/-- The comparison hypotheses concern the Gaussian sector, the linear maps
and the local source maps on bounded sets of strictly earlier coefficients. -/
structure JetPair {ι : Type} (J : JetData (ι × Bool)) : Prop where
  gauss : ∀ d, d.Gaussian → UniformRate (J.s ^ (-(1/8 : ℝ)))
    (fun i n => J.x d (i,false) n - J.x d (i,true) n)
  difference : ∀ d, ¬ d.Gaussian → ∃ K : ℝ, 0 ≤ K ∧ ∀ i n v,
    ‖J.D d (i,false) n v - J.D d (i,true) n v‖ ≤ K * (J.s ^ (-(1/8 : ℝ))) ^ n * ‖v‖
  lipschitz : ∀ d, ¬ d.Gaussian → ∀ R : ℝ, 0 < R →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i n (z w : EarlierJet J.E d) (δ : ℝ), 0 ≤ δ →
      (∀ e, ‖z e‖ ≤ R) → (∀ e, ‖w e‖ ≤ R) → (∀ e, ‖z e - w e‖ ≤ δ) →
      ‖J.source d (i,false) n z - J.source d (i,true) n w‖ ≤
        L * (δ + (J.s ^ (-(1/8 : ℝ))) ^ n)

namespace JetPair
variable {ι : Type} {J : JetData (ι × Bool)} (h : JetPair J)
include h

/-- The sum over earlier rates is uniform because the degree set is finite.
An empty earlier set gives zero for this sum, leaving the local cutoff error. -/
theorem forcing (d : Degree 5) (hd : ¬ d.Gaussian)
    (lower : ∀ e, e.Earlier d → UniformRate (J.s ^ (-(1/8 : ℝ)))
      (fun i n => J.x e (i,false) n - J.x e (i,true) n)) :
    UniformRate (J.s ^ (-(1/8 : ℝ)))
      (fun i n => J.F d (i,false) n - J.F d (i,true) n) := by
  obtain ⟨R, hR, bound⟩ := J.uniform
  obtain ⟨L, hL, lip⟩ := h.lipschitz d hd R hR
  let B := {e : Degree 5 // e.Earlier d}
  letI := Fintype.ofFinite B
  let A : B → ℝ := fun e => Classical.choose (lower e.val e.property)
  have hA (e : B) : 0 ≤ A e := (Classical.choose_spec (lower e.val e.property)).1
  have hsum : 0 ≤ ∑ e, A e := sum_nonneg fun e _ => hA e
  refine ⟨L * ((∑ e, A e) + 1), mul_nonneg hL (add_nonneg hsum zero_le_one), ?_⟩
  intro i n
  have hr : 0 ≤ (J.s ^ (-(1/8 : ℝ))) ^ n :=
    pow_nonneg (Real.rpow_nonneg (zero_le_one.trans J.hs.le) _) _
  rw [mul_assoc, add_mul, one_mul]
  refine lip i n (fun e => J.x e.val (i,false) n) (fun e => J.x e.val (i,true) n)
    _ (mul_nonneg hsum hr) (fun e => bound _ _ _) (fun e => bound _ _ _) ?_
  intro e
  have hle : A e ≤ ∑ b, A b := single_le_sum (fun b _ => hA b) (mem_univ e)
  exact ((Classical.choose_spec (lower e.val e.property)).2 i n).trans
    (mul_le_mul_of_nonneg_right hle hr)

/-- Both endpoint bounds, the initial difference and the forcing field
follow from the single jet recursion and the local comparison estimates. -/
def comparison : ComparisonData ι 5 J.s (1/8) where
  E := J.E
  D := fun d i => J.D d (i,false)
  D' := fun d i => J.D d (i,true)
  x := fun d i => J.x d (i,false)
  y := fun d i => J.x d (i,true)
  F := fun d i => J.F d (i,false)
  F' := fun d i => J.F d (i,true)
  hs := J.hs
  hp := by norm_num
  gauss := h.gauss
  prod := by
    intro d hd
    obtain ⟨C, hC, hprod⟩ := J.products d hd
    exact ⟨C, hC, fun i => hprod (i,false)⟩
  zero := by
    intro d hd
    obtain ⟨A, hA, ha⟩ := J.initial d hd
    exact ⟨A+A, add_nonneg hA hA, fun i =>
      (norm_sub_le _ _).trans (add_le_add (ha (i,false)) (ha (i,true)))⟩
  step := fun d hd i => J.step d hd (i,false)
  step' := fun d hd i => J.step d hd (i,true)
  bounded := by
    intro d _
    obtain ⟨A, hA, ha⟩ := J.bound d
    exact ⟨A, hA, fun i => ha (i,true)⟩
  difference := h.difference
  forcing := h.forcing

/-- A common constant controls both the cutoff pair and the refinement depth. -/
theorem uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ d i n, ‖J.x d (i,false) n - J.x d (i,true) n‖ ≤
      C * (J.s ^ (-(1/8 : ℝ))) ^ n :=
  h.comparison.uniform

end JetPair
end KS
