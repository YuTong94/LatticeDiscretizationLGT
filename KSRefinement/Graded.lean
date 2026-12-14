import KSRefinement.CompactSpectrum

/-!
# A filtration for the electric energy and a bounded potential

The subspaces F n need not be eigenspaces. We require that the kinetic
operator A preserves them and has a linearly growing lower bound off F n.
Multiplication by V may increase the degree by at most a fixed number.
The polynomial core D is the union of all the finite-dimensional spaces.
-/

noncomputable section
namespace KS
open Set Filter Topology
open scoped InnerProductSpace

structure Graded (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  F : ℕ → Submodule ℂ E
  mono : Monotone F
  finite : ∀ n, FiniteDimensional ℂ (F n)
  D : Submodule ℂ E
  core : ∀ x, x ∈ D ↔ ∃ n, x ∈ F n
  dense : Dense (D : Set E)
  A : D →ₗ[ℂ] E
  kinetic : ∀ p q : D, ⟪A p,q.val⟫_ℂ = ⟪p.val,A q⟫_ℂ
  stable : ∀ n (p : D), p.val ∈ F n → A p ∈ F n
  gap : ℝ
  gap_pos : 0 < gap
  lower : ∀ p : D, 0 ≤ (⟪p.val,A p⟫_ℂ).re
  high : ∀ n (p : D), p.val ∈ (F n)ᗮ →
    gap * n * ‖p.val‖^2 ≤ (⟪p.val,A p⟫_ℂ).re
  V : E →L[ℂ] E
  symmetric : V.toLinearMap.IsSymmetric
  positive : ∀ x : E, 0 ≤ (⟪x,V x⟫_ℂ).re
  width : ℕ
  band : ∀ n x, x ∈ F n → V x ∈ F (n + width)

namespace Graded
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (H : Graded E)

attribute [instance] Graded.finite

theorem mem {n : ℕ} {x : E} (h : x ∈ H.F n) : x ∈ H.D := (H.core x).mpr ⟨n,h⟩

def lo (n : ℕ) : E →L[ℂ] E :=
  (H.F n).subtypeL.comp (H.F n).orthogonalProjection

def hi (n : ℕ) : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - H.lo n

theorem lo_mem (n : ℕ) (x : E) : H.lo n x ∈ H.F n :=
  ((H.F n).orthogonalProjection x).property

theorem lo_of_mem {n : ℕ} {x : E} (hx : x ∈ H.F n) : H.lo n x = x :=
  Submodule.orthogonalProjection_eq_self_iff.mpr hx

theorem hi_eq (n : ℕ) (x : E) : H.hi n x = x - H.lo n x := rfl

theorem hi_mem (n : ℕ) (x : E) : H.hi n x ∈ (H.F n)ᗮ :=
  Submodule.sub_orthogonalProjection_mem_orthogonal _

theorem hi_of_mem {n : ℕ} {x : E} (hx : x ∈ H.F n) : H.hi n x = 0 := by
  rw [hi_eq, H.lo_of_mem hx, sub_self]

theorem lo_le (n : ℕ) (x : E) : ‖H.lo n x‖ ≤ ‖x‖ := by
  change ‖(H.F n).orthogonalProjection x‖ ≤ ‖x‖
  exact ((H.F n).orthogonalProjection.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Submodule.orthogonalProjection_norm_le _))

theorem best (n : ℕ) (x : E) {y : E} (hy : y ∈ H.F n) :
    ‖H.hi n x‖ ≤ ‖x-y‖ := by
  change ‖x - ((H.F n).orthogonalProjection x).val‖ ≤ _
  rw [Submodule.orthogonalProjection_minimal]
  exact ciInf_le (show BddBelow (Set.range (fun z : H.F n => ‖x - z.val‖)) from
    ⟨0, by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩) (⟨y,hy⟩ : H.F n)

theorem hi_le (n : ℕ) (x : E) : ‖H.hi n x‖ ≤ ‖x‖ := by
  simpa using H.best n x (H.F n).zero_mem

theorem hi_anti {n m : ℕ} (h : n ≤ m) (x : E) : ‖H.hi m x‖ ≤ ‖H.hi n x‖ :=
  H.best m x (H.mono h (H.lo_mem n x))

theorem tendsto_lo (x : E) : Tendsto (fun n => H.lo n x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (H.dense x) ε hε
  obtain ⟨n,hn⟩ := (H.core y).mp hy
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (H.best m x (H.mono hm hn)) (by rwa [dist_eq_norm] at hxy)

theorem tendsto_hi (x : E) : Tendsto (fun n => H.hi n x) atTop (𝓝 0) := by
  simpa only [hi_eq, sub_self] using
    (tendsto_const_nhds (x := x)).sub (H.tendsto_lo x)

/-- The identity shift keeps the inverse bounded even at zero energy. -/
def shift : H.D →ₗ[ℂ] E :=
  H.D.subtype + H.A + H.V.toLinearMap.comp H.D.subtype

theorem shift_eq (p : H.D) : H.shift p = p.val + H.A p + H.V p.val := rfl

theorem shift_symm (p q : H.D) : ⟪H.shift p,q.val⟫_ℂ = ⟪p.val,H.shift q⟫_ℂ := by
  simp only [shift_eq, inner_add_left, inner_add_right, H.kinetic, H.symmetric.apply_clm]

theorem shift_pos (p : H.D) : ‖p.val‖^2 ≤ (⟪p.val,H.shift p⟫_ℂ).re := by
  rw [shift_eq, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re,
    show (⟪p.val,p.val⟫_ℂ).re = ‖p.val‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) p.val]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (H.lower p)) (H.positive _)

theorem shift_lower (p : H.D) : ‖p.val‖ ≤ ‖H.shift p‖ := by
  by_cases hp : p.val = 0
  · simp [hp]
  have h := (H.shift_pos p).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  rw [sq] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.mpr hp)

theorem shift_injective : Function.Injective H.shift := by
  intro p q he
  have h := H.shift_lower (p-q)
  rw [map_sub, he, sub_self, norm_zero, norm_le_zero_iff] at h
  exact sub_eq_zero.mp (Subtype.ext h : p-q = 0)


/-- The image of the shifted operator has no nonzero perpendicular vector.
Testing against successive projections leaves only the potential across
the cutoff. Its contribution tends to zero by boundedness. -/
theorem perpendicular {x : E} (hx : ∀ p : H.D, ⟪H.shift p,x⟫_ℂ = 0) : x = 0 := by
  have h (n : ℕ) : ‖H.lo n x‖^2 ≤ ‖H.V‖ * ‖x‖ * ‖H.hi n x‖ := by
    let p : H.D := ⟨H.lo n x, H.mem (H.lo_mem n x)⟩
    have h1 : ⟪p.val + H.A p,H.hi n x⟫_ℂ = 0 :=
      H.hi_mem n x _ ((H.F n).add_mem (H.lo_mem _ _) (H.stable n p (H.lo_mem _ _)))
    have h2 : ⟪H.V p.val,H.hi n x⟫_ℂ = -⟪p.val,H.shift p⟫_ℂ := by
      have h3 : ⟪H.shift p,H.hi n x⟫_ℂ = -⟪p.val,H.shift p⟫_ℂ := by
        change ⟪H.shift p,x - p.val⟫_ℂ = _
        rw [inner_sub_right, hx, zero_sub, H.shift_symm]
      rw [shift_eq, inner_add_left, h1, zero_add] at h3
      exact h3.trans (by rw [shift_eq])
    refine (H.shift_pos p).trans ((Complex.re_le_norm _).trans ?_)
    rw [← norm_neg, ← h2]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((H.V.le_opNorm _).trans (mul_le_mul_of_nonneg_left (H.lo_le n x) (norm_nonneg _)))
      (norm_nonneg _))
  have h3 : ‖x‖^2 ≤ ‖H.V‖ * ‖x‖ * ‖(0 : E)‖ :=
    le_of_tendsto_of_tendsto ((H.tendsto_lo x).norm.pow 2)
      (tendsto_const_nhds.mul (H.tendsto_hi x).norm) (Eventually.of_forall h)
  simp only [norm_zero, mul_zero] at h3
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h3 (sq_nonneg _)))

variable [CompleteSpace E]

theorem dense_shift : DenseRange H.shift := by
  have hb : (LinearMap.range H.shift)ᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    exact fun x hx => H.perpendicular (fun p => hx _ ⟨p,rfl⟩)
  change Dense ((LinearMap.range H.shift : Submodule ℂ E) : Set E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
    hb]
  simp

end Graded
end KS
