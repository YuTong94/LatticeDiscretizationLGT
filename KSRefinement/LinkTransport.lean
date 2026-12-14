import KSRefinement.FlowTransfer
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The per-link estimates used by the final comparison in §9

For right multiplication by a skew generator, differentiating the relative
transport removes both unitary factors from the norm. This gives a unit
Lipschitz constant in the integrated field error. Freezing the continuum
coefficient at the initial vertex then gives a quadratic quadrature error.
-/

noncomputable section
namespace KS.FlowTransfer
open Wilson Set

/-- A right transport on an edge of physical length r, from the identity
to u. The generator is expressed in physical units. -/
structure Transport (r : ℝ) (A : ℝ → Quaternion ℝ) (u : SU2) where
  path : ℝ → SU2
  start : path 0 = 1
  finish : path r = u
  skew : ∀ t ∈ Icc 0 r, star (A t) = - A t
  ode : ∀ t ∈ Icc 0 r, HasDerivWithinAt (fun s => (path s : Quaternion ℝ))
    ((path t : Quaternion ℝ) * A t) (Icc 0 r) t

variable {r Z W : ℝ} {A B : ℝ → Quaternion ℝ} {u v : SU2}

private theorem relative_norm (u v : SU2) :
    ‖(u : Quaternion ℝ) * star (v : Quaternion ℝ) - 1‖ = chord u v := by
  have hv : (v : Quaternion ℝ) * star (v : Quaternion ℝ) = 1 := v.property.2
  rw [← hv, ← sub_mul, norm_mul, norm_star, Block.norm_unit, mul_one]
  rfl

/-- Comparison for transports of two time-dependent generators. -/
theorem Transport.chord_le (p : Transport r A u) (q : Transport r B v)
    (hr : 0 ≤ r) (h : ∀ t ∈ Ico 0 r, ‖A t - B t‖ ≤ Z) :
    chord u v ≤ r * Z := by
  let f := fun t => (p.path t : Quaternion ℝ) * star (q.path t : Quaternion ℝ)
  let D := fun t => (p.path t : Quaternion ℝ) * (A t - B t) * star (q.path t : Quaternion ℝ)
  have hd : ∀ t ∈ Icc 0 r, HasDerivWithinAt f (D t) (Icc 0 r) t := by
    intro t ht
    letI : StarModule ℝ (Quaternion ℝ) :=
      ⟨fun s x => by rw [star_trivial s, Quaternion.star_smul]⟩
    have hstar : HasDerivWithinAt (fun s => star (q.path s : Quaternion ℝ))
        (star ((q.path t : Quaternion ℝ) * B t)) (Icc 0 r) t :=
      (starL' ℝ (A := Quaternion ℝ)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
        t (q.ode t ht)
    have hd₀ := (p.ode t ht).mul hstar
    rw [star_mul, q.skew t ht, neg_mul, mul_neg, ← mul_assoc, ← sub_eq_add_neg,
      ← sub_mul, ← mul_sub] at hd₀
    exact hd₀
  have hb : ∀ t ∈ Ico 0 r, ‖D t‖ ≤ Z := by
    intro t ht
    dsimp only [D]
    rw [norm_mul, norm_mul, norm_star, Block.norm_unit, Block.norm_unit, one_mul, mul_one]
    exact h t ht
  have htop := norm_image_sub_le_of_norm_deriv_le_segment' hd hb r (right_mem_Icc.mpr hr)
  dsimp only [f] at htop
  rw [p.finish, q.finish, p.start, q.start, sub_zero, mul_comm Z] at htop
  change ‖(u : Quaternion ℝ) * star (v : Quaternion ℝ) - 1 * star (1 : Quaternion ℝ)‖ ≤ _ at htop
  rwa [star_one, one_mul, relative_norm] at htop

/-- For a reference field with derivative bounded by W, its frozen
transport differs from the exact one by at most r² W in chordal distance. -/
theorem Transport.freeze (p : Transport r (fun _ => B 0) u) (q : Transport r B v)
    (hr : 0 ≤ r) {B' : ℝ → Quaternion ℝ}
    (hd : ∀ t ∈ Icc 0 r, HasDerivWithinAt B (B' t) (Icc 0 r) t)
    (hb : ∀ t ∈ Ico 0 r, ‖B' t‖ ≤ W) (hW : 0 ≤ W) :
    chord u v ≤ r^2 * W := by
  rw [sq, mul_assoc]
  apply p.chord_le q hr
  intro t ht
  rw [norm_sub_rev, mul_comm r]
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb t (Ico_subset_Icc_self ht)
  rw [sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left ht.2.le hW)

/-- The differential equations for three transports give both hypotheses
on links used in the comparison. A is the physical link logarithm, B the
restriction of the smooth reference field to each edge and B' its derivative. -/
def Sampled.ofTransport {n : ℕ} {P : Flow n} {Y : Config n} {γ : Rectangle}
    (g : Gauge n) (sample reference : Config n) (hr : 0 ≤ r) (hW : 0 ≤ W)
    (A : Vertex n → Fin 2 → Quaternion ℝ)
    (B B' : Vertex n → Fin 2 → ℝ → Quaternion ℝ)
    (flowed : ∀ x i, Transport r (fun _ => A x i) (gauge g (P γ.time Y) x i))
    (frozen : ∀ x i, Transport r (fun _ => B x i 0) (sample x i))
    (exactRef : ∀ x i, Transport r (B x i) (reference x i))
    (err : ∀ x i, ‖A x i - B x i 0‖ ≤ Z)
    (hd : ∀ x i, ∀ t ∈ Icc 0 r, HasDerivWithinAt (B x i) (B' x i t) (Icc 0 r) t)
    (hb : ∀ x i, ∀ t ∈ Ico 0 r, ‖B' x i t‖ ≤ W) :
    Sampled P Y γ r Z W where
  g := g
  sample := sample
  reference := reference
  field x i := (flowed x i).chord_le (frozen x i) hr (fun _ _ => err x i)
  quadrature x i := (frozen x i).freeze (exactRef x i) hr (hd x i) (hb x i) hW

end KS.FlowTransfer
