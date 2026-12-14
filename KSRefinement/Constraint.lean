import KSRefinement.Minimum
import KSRefinement.NearIdentity

/-!
# Solving the nonlinear constraint in a fixed chart

The parameter y enters only through its projection onto the kernel of L.
A small derivative of the lifted nonlinear remainder gives contraction in
the sup norm and an exponentially local inverse for the linearized equation.
-/

noncomputable section
namespace KS.Decay

open Matrix Metric
open scoped NNReal

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {L : Matrix Y X ℝ} {R : Matrix X Y ℝ}
  {C : (X → ℝ) → Y → ℝ} {y z : X → ℝ} {r q η : ℝ}

/-- Equation (5) enforces exactly the constraint and the prescribed projection. -/
theorem constraint_iff (right : L * R = 1) :
    (1-R*L) *ᵥ y - R *ᵥ (C z - L *ᵥ z) = z ↔
      C z = 0 ∧ (1-R*L) *ᵥ z = (1-R*L) *ᵥ y := by
  have hp : L * (1-R*L) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, right, Matrix.one_mul, sub_self]
  have proj (hc : C z = 0) :
      (1-R*L) *ᵥ y - R *ᵥ (C z - L *ᵥ z) = z ↔
        (1-R*L) *ᵥ z = (1-R*L) *ᵥ y := by
    rw [hc, zero_sub, Matrix.mulVec_neg, sub_neg_eq_add, ← eq_sub_iff_add_eq,
      Matrix.mulVec_mulVec, Matrix.sub_mulVec (1 : Matrix X X ℝ) (R*L) z, Matrix.one_mulVec,
      eq_comm]
  constructor
  · intro h
    have eq := congrArg (fun x => L *ᵥ x) h
    simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hp, Matrix.zero_mulVec,
      right, Matrix.one_mulVec, zero_sub, neg_sub] at eq
    rw [← Matrix.mul_assoc, right, Matrix.one_mul] at eq
    have hc : C z = 0 := sub_eq_self.mp eq
    exact ⟨hc, (proj hc).mp h⟩
  · rintro ⟨hc,hp'⟩
    exact (proj hc).mpr hp'

/-- A strict margin at the origin places the solution inside the ball.
The same Lipschitz constant controls uniqueness on the closed ball. -/
theorem solve_constraint (right : L * R = 1) (hr : 0 < r) (hq : 0 ≤ q) (hq' : q < 1)
    (small : ‖(1-R*L) *ᵥ y‖ + ‖R *ᵥ C 0‖ < (1-q)*r)
    (lip : ∀ x ∈ closedBall (0 : X → ℝ) r, ∀ w ∈ closedBall (0 : X → ℝ) r,
      ‖R *ᵥ (C x - L *ᵥ x) - R *ᵥ (C w - L *ᵥ w)‖ ≤ q * ‖x-w‖) :
    ∃ z : X → ℝ, ‖z‖ < r ∧ C z = 0 ∧ (1-R*L) *ᵥ z = (1-R*L) *ᵥ y ∧
      (∀ w : X → ℝ, ‖w‖ ≤ r → C w = 0 → (1-R*L) *ᵥ w = (1-R*L) *ᵥ y → w = z) ∧
      Filter.Tendsto (fun n : ℕ =>
        (fun x => (1-R*L) *ᵥ y - R *ᵥ (C x - L *ᵥ x))^[n] 0) Filter.atTop (nhds z) := by
  let T : (X → ℝ) → X → ℝ := fun x => (1-R*L) *ᵥ y - R *ᵥ (C x - L *ᵥ x)
  let s := closedBall (0 : X → ℝ) r
  have hz : (0 : X → ℝ) ∈ s := mem_closedBall_self hr.le
  have init : ‖T 0‖ < (1-q)*r := by
    simpa [T] using (norm_sub_le ((1-R*L) *ᵥ y) (R *ᵥ C 0)).trans_lt small
  have hl (x : X → ℝ) (hx : x ∈ s) (w : X → ℝ) (hw : w ∈ s) :
      ‖T x - T w‖ ≤ q * ‖x - w‖ := by
    unfold T
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    exact lip x hx w hw
  have step (x : X → ℝ) (hx : x ∈ s) : ‖T x‖ < r := by
    have h := hl x hx 0 hz
    rw [sub_zero] at h
    have hb : ‖x‖ ≤ r := by simpa [s, mem_closedBall] using hx
    have hm := h.trans (mul_le_mul_of_nonneg_left hb hq)
    have ha := norm_add_le (T x - T 0) (T 0)
    rw [sub_add_cancel] at ha
    linarith
  have maps : Set.MapsTo T s s := by
    intro x hx
    simpa [s, mem_closedBall] using (step x hx).le
  have hc : ContractingWith (⟨q,hq⟩ : ℝ≥0) (maps.restrict T s s) := by
    refine ⟨hq', LipschitzWith.of_dist_le_mul fun x w => ?_⟩
    change dist (T x.val) (T w.val) ≤ q * dist x.val w.val
    rw [dist_eq_norm, dist_eq_norm]
    exact hl _ x.property _ w.property
  obtain ⟨x,hx,hfx,ht,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete maps hc hz (edist_ne_top _ _)
  change T x = x at hfx
  have hn := step x hx
  rw [hfx] at hn
  obtain ⟨ha,hb⟩ := (constraint_iff (C := C) (y := y) right).mp hfx
  refine ⟨x, hn, ha, hb, ?_, ht⟩
  intro w hw hwc hwp
  have hw' : w ∈ s := by simpa [s, mem_closedBall] using hw
  have hfw : T w = w := (constraint_iff right).mpr ⟨hwc,hwp⟩
  have hi := hl w hw' x hx
  rw [hfw, hfx] at hi
  by_contra hne
  exact (not_lt.mpr hi) (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hq')

omit [DecidableEq Y] in
/-- For the lifted remainder F(z) = R(C(z) - Lz), a single derivative
bound supplies both the contraction hypothesis and the inverse estimate
for the derivative of z ↦ z + F(z) throughout the ball. -/
theorem constraint_derivative [PseudoMetricSpace X]
    (A : (X → ℝ) → Matrix X X ℝ) (hη : 0 ≤ η) (hq : 0 ≤ q) (hq' : q < 1)
    (deriv : ∀ z ∈ closedBall (0 : X → ℝ) r,
      HasFDerivAt (fun x => R *ᵥ (C x - L *ᵥ x))
        (Matrix.toLin' (A z)).toContinuousLinearMap z)
    (rows : ∀ z ∈ closedBall (0 : X → ℝ) r, Rows η q (A z)) :
    (∀ x ∈ closedBall (0 : X → ℝ) r, ∀ w ∈ closedBall (0 : X → ℝ) r,
      ‖R *ᵥ (C x - L *ᵥ x) - R *ᵥ (C w - L *ᵥ w)‖ ≤ q * ‖x-w‖) ∧
    ∀ z ∈ closedBall (0 : X → ℝ) r,
      (1 + A z) * (1 + A z)⁻¹ = 1 ∧ (1 + A z)⁻¹ * (1 + A z) = 1 ∧
      Rows η (1/(1-q)) (1 + A z)⁻¹ := by
  constructor
  · have ht := remainder_of_rows (H := 0) _ A hη hq deriv
      (fun z hz => by simpa only [sub_zero] using rows z hz)
    simpa only [Matrix.zero_mulVec, sub_zero] using ht
  · intro z hz
    apply Rows.nearIdentity _ hη hq'
    rw [sub_add_eq_sub_sub, sub_self, zero_sub]
    intro i
    simpa only [Matrix.neg_apply, abs_neg] using rows z hz i

end KS.Decay
