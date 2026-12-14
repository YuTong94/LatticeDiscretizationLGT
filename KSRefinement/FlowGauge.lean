import KSRefinement.WilsonODE

/-!
# Gauge covariance of the spatial Wilson flow

The ambient energy, including its extension off the unit spheres, is gauge
invariant. Differentiation along tangent vectors and invariance of the
Casimir metric identify the gradient. Uniqueness then identifies the flows.
-/

noncomputable section
namespace KS.Energy
open Wilson
open scoped RealInnerProductSpace

variable {n : ℕ} [NeZero n]

/-- The two endpoints act by left and right quaternion multiplication. -/
def rotate (g : Gauge n) : Ambient n →L[ℝ] Ambient n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => (WithLp.equiv 2 _).symm fun e : Link n =>
        (g e.1 : Quaternion ℝ) * A e * star (g (e.1 + axis e.2) : Quaternion ℝ)
      map_add' := by
        intro A B
        apply PiLp.ext
        intro e
        simp [mul_add, add_mul]
      map_smul' := by
        intro r A
        apply PiLp.ext
        intro e
        simp [mul_smul_comm, smul_mul_assoc] }

theorem rotate_apply (g : Gauge n) (A : Ambient n) (e : Link n) :
    rotate g A e = (g e.1 : Quaternion ℝ) * A e * star (g (e.1 + axis e.2) : Quaternion ℝ) :=
  rfl

theorem rotate_embed (g : Gauge n) (U : Config n) :
    rotate g (embed U) = embed (gauge g U) := rfl

private theorem cancel (g : SU2) (a b : Quaternion ℝ) :
    a * star (g : Quaternion ℝ) * ((g : Quaternion ℝ) * b) = a * b := by
  rw [← mul_assoc, mul_assoc a, unitary.star_mul_self_of_mem g.property, mul_one]

private theorem real_conj (g : SU2) (q : Quaternion ℝ) :
    ((g : Quaternion ℝ) * q * star (g : Quaternion ℝ)).re = q.re := by
  have h (a b : Quaternion ℝ) : (a * b).re = (b * a).re := by
    simp only [Quaternion.mul_re, mul_comm]
  rw [h, ← mul_assoc, unitary.star_mul_self_of_mem g.property, one_mul]

theorem rotate_inner_link (g : Gauge n) (A B : Ambient n) (e : Link n) :
    ⟪rotate g A e, rotate g B e⟫ = ⟪A e, B e⟫ := by
  rw [rotate_apply, rotate_apply, Quaternion.inner_def, star_mul, star_star, cancel, star_mul,
    ← mul_assoc, mul_assoc _ (A e), real_conj, Quaternion.inner_def]

theorem rotate_inner (g : Gauge n) (A B : Ambient n) :
    ⟪rotate g A, rotate g B⟫ = ⟪A,B⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun e _ => rotate_inner_link g A B e

theorem rotate_transport (g : Gauge n) (A : Ambient n) {x y : Vertex n} (p : Path x y) :
    transport (rotate g A) p =
      (g x : Quaternion ℝ) * transport A p * star (g y : Quaternion ℝ) := by
  induction p with
  | nil x =>
    rw [transport, transport, mul_one, unitary.mul_star_self_of_mem (g x).property]
  | edge x i => rfl
  | rev p ih =>
    rw [transport, transport, ih, star_mul, star_mul, star_star, mul_assoc]
  | join p q hp hq =>
    rw [transport, transport, hp, hq, ← mul_assoc _ _ (star _), cancel, mul_assoc (g _ : Quaternion ℝ)]

theorem rotate_energy (g : Gauge n) (A : Ambient n) :
    ambientEnergy (rotate g A) = ambientEnergy A := by
  simp only [ambientEnergy, rotate_transport, real_conj]

theorem rotate_tangent (g : Gauge n) (U : Config n) (A : Ambient n) (ha : Tangent U A) :
    Tangent (gauge g U) (rotate g A) := by
  intro e
  rw [← rotate_embed, rotate_inner_link, ha e]

private theorem pairing (g : Gauge n) (U : Config n) (A : Ambient n) (ha : Tangent U A) :
    ⟪gradient (gauge g U), rotate g A⟫ = ⟪rotate g (gradient U), rotate g A⟫ := by
  have e : ambientEnergy ∘ rotate g = ambientEnergy := funext (rotate_energy g)
  have d := (differentiable_ambientEnergy (rotate g (embed U))).hasFDerivAt.comp (embed U)
    (rotate g).hasFDerivAt
  rw [e, rotate_embed] at d
  have eq := DFunLike.congr_fun d.fderiv A
  rw [ContinuousLinearMap.comp_apply, gradient_pairing U _ ha,
    gradient_pairing _ _ (rotate_tangent g U A ha), casimir, casimir] at eq
  rw [rotate_inner]
  linarith

/-- Covariance of the intrinsic gradient in the product of Casimir metrics. -/
theorem gradient_gauge (g : Gauge n) (U : Config n) :
    gradient (gauge g U) = rotate g (gradient U) := by
  have eg : gauge g⁻¹ (gauge g U) = U := by
    funext x i
    simp [Wilson.gauge, ← mul_assoc]
  have er (A : Ambient n) : rotate g (rotate g⁻¹ A) = A := by
    apply PiLp.ext
    intro e
    rw [rotate_apply, rotate_apply]
    change (g e.1 : Quaternion ℝ) * (star (g e.1 : Quaternion ℝ) * A e *
      star (star (g (e.1 + axis e.2) : Quaternion ℝ))) *
        star (g (e.1 + axis e.2) : Quaternion ℝ) = _
    rw [star_star, ← mul_assoc, ← mul_assoc, unitary.mul_star_self_of_mem (g e.1).property,
      one_mul, mul_assoc, unitary.mul_star_self_of_mem (g _).property, mul_one]
  let v := gradient (gauge g U) - rotate g (gradient U)
  have hv : Tangent (gauge g U) v := by
    intro e
    rw [show v e = gradient (gauge g U) e - rotate g (gradient U) e from rfl, inner_sub_right,
      gradient_tangent _ e, rotate_tangent g _ _ (gradient_tangent U) e, sub_zero]
  have h := rotate_tangent g⁻¹ _ _ hv
  rw [eg] at h
  have p := pairing g U _ h
  rw [er] at p
  have hz : ⟪v, v⟫ = 0 := by
    conv_lhs => lhs; unfold v
    rw [inner_sub_left, p, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

theorem Solves.equivariant {a : ℝ} {Φ : Flow n} (h : Solves a Φ) :
    Equivariant Φ := by
  intro s hs g U
  apply trajectory_unique a (fun t => Φ t (gauge g U)) (fun t => gauge g (Φ t U))
    (by simp [h.initial]) (h.ode _) _ hs.le
  intro t ht
  have d := (rotate g).hasFDerivAt.comp_hasDerivWithinAt t (h.ode U t ht)
  simpa only [Function.comp_def, rotate_embed, map_smul, gradient_gauge] using d

end KS.Energy
