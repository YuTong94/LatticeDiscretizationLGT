import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative extension in a local gauge

Section 7 uses a chart on a unit sphere once the boundary image omits a ball.
We prove that step in the ambient chordal metric. The chart is inversion based
at the omitted pole, with image in an affine hyperplane. This avoids any
regularity assumption on the boundary beyond a Lipschitz estimate on its data.
-/

noncomputable section
open scoped RealInnerProductSpace NNReal

namespace KS.Gauge

/-- A finite packing argument for choosing an omitted pole. The boundary
image has an ε-cover with strictly fewer points than a 4ε-separated test
family on the sphere. This criterion needs no interpolation of the grid. -/
theorem omitted_pole {X Y I J : Type*} [PseudoMetricSpace Y] [Fintype I] [Fintype J]
    (s : Set X) (f : X → Y) (p : I → Y) (q : J → Y) {ε : ℝ}
    (hcover : ∀ x ∈ s, ∃ j, dist (f x) (q j) ≤ ε)
    (hsep : ∀ i k, i ≠ k → 4 * ε ≤ dist (p i) (p k))
    (hcard : Fintype.card J < Fintype.card I) :
    ∃ i, ∀ x ∈ s, ε ≤ dist (p i) (f x) := by
  by_contra h
  have hnear (i : I) : ∃ x ∈ s, dist (p i) (f x) < ε := by
    by_contra hn
    exact h ⟨i, fun x hx => le_of_not_gt fun hd => hn ⟨x, hx, hd⟩⟩
  choose x hx hdist using hnear
  choose j hj using fun i => hcover (x i) (hx i)
  have hclose (i : I) : dist (p i) (q (j i)) < 2 * ε := by
    linarith [dist_triangle (p i) (f (x i)) (q (j i)), hj i, hdist i]
  have hinj : Function.Injective j := by
    intro i k heq
    by_contra hne
    have hd := hclose i
    rw [heq] at hd
    linarith [hsep i k hne, hclose k, dist_triangle_right (p i) (p k) (q (j k))]
  exact (not_le.mpr hcard) (Fintype.card_le_of_injective j hinj)

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit inversion at the origin. -/
def invert (v : E) : E := (1 / ‖v‖) ^ 2 • v

private theorem invert_norm {v : E} (hv : v ≠ 0) : ‖invert v‖ = 1 / ‖v‖ := by
  have hv' : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv).ne'
  rw [invert, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  field_simp

private theorem invert_twice {v : E} (hv : v ≠ 0) : invert (invert v) = v := by
  have hv' : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv).ne'
  rw [invert, invert_norm hv, invert, smul_smul, ← mul_pow]
  have h : (1 : ℝ) / (1 / ‖v‖) * (1 / ‖v‖) = 1 := by field_simp
  rw [h, one_pow, one_smul]

/-- Distance distortion of inversion away from the deleted ball. -/
theorem invert_lipschitz {δ : ℝ} (hδ : 0 < δ) {v w : E}
    (hv : δ ≤ ‖v‖) (hw : δ ≤ ‖w‖) :
    dist (invert v) (invert w) ≤ (1 / δ ^ 2) * dist v w := by
  have hv' := norm_pos_iff.mp (hδ.trans_le hv)
  have hw' := norm_pos_iff.mp (hδ.trans_le hw)
  rw [invert, invert, dist_div_norm_sq_smul hv' hw', one_pow]
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  apply div_le_div_of_nonneg_left zero_le_one (pow_pos hδ 2)
  rw [sq]
  exact mul_le_mul hv hw hδ.le (norm_nonneg _)

/-- The stereographic chart maps into the hyperplane ⟪p,z⟫ = 1/2. -/
theorem chart_height {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (hne : p - x ≠ 0) :
    ⟪p, invert (p - x)⟫ = 1 / 2 := by
  have h : ‖p - x‖ ^ 2 = 2 * ⟪p, p - x⟫ := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hp, hx]
    ring
  have hn : ‖p - x‖ ≠ 0 := (norm_pos_iff.mpr hne).ne'
  rw [invert, real_inner_smul_right]
  field_simp
  linarith

/-- Correct an arbitrary ambient extension back into the same hyperplane. -/
def flatten (p z : E) : E := z + (1 / 2 - ⟪p, z⟫) • p

theorem flatten_height {p : E} (hp : ‖p‖ = 1) (z : E) :
    ⟪p, flatten p z⟫ = 1 / 2 := by
  rw [flatten, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
  ring

private theorem flatten_norm {p : E} (hp : ‖p‖ = 1) (z : E) :
    1 / 2 ≤ ‖flatten p z‖ := by
  have h := abs_real_inner_le_norm p (flatten p z)
  rw [flatten_height hp, hp, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  exact h

theorem flatten_lipschitz {p : E} (hp : ‖p‖ = 1) (v w : E) :
    dist (flatten p v) (flatten p w) ≤ 2 * dist v w := by
  unfold flatten
  refine (dist_add_add_le _ _ _ _).trans ?_
  rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, hp, mul_one, Real.norm_eq_abs,
    sub_sub_sub_cancel_left, abs_sub_comm, ← inner_sub_right]
  have h := abs_real_inner_le_norm p (v - w)
  rw [hp, one_mul] at h
  linarith

/-- Return to the unit sphere by inverting the corrected extension. -/
def fromPlane (p z : E) := p - invert (flatten p z)

theorem fromPlane_unit {p : E} (hp : ‖p‖ = 1) (z : E) : ‖fromPlane p z‖ = 1 := by
  have hz : flatten p z ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (flatten_norm hp z))
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [fromPlane, norm_sub_sq_real, hp, invert_norm hz, invert, real_inner_smul_right,
    flatten_height hp]
  ring

theorem fromPlane_chart {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (hne : p - x ≠ 0) :
    fromPlane p (invert (p - x)) = x := by
  rw [fromPlane, flatten, chart_height hp hx hne, sub_self, zero_smul, add_zero,
    invert_twice hne, sub_sub_cancel]

theorem fromPlane_lipschitz {p : E} (hp : ‖p‖ = 1) (v w : E) :
    dist (fromPlane p v) (fromPlane p w) ≤ 8 * dist v w := by
  rw [fromPlane, fromPlane, dist_sub_left]
  have h := invert_lipschitz (by norm_num : (0 : ℝ) < 1 / 2)
    (flatten_norm hp v) (flatten_norm hp w)
  norm_num at h
  linarith [flatten_lipschitz hp v w]

variable [FiniteDimensional ℝ E] {X : Type*} [PseudoMetricSpace X]

/-- Quantitative extension on a unit sphere for boundary values omitting a ball
of chordal radius δ. All constants are independent of the number of vertices. -/
theorem extend_sphere {s : Set X} {f : X → E} {p : E} {δ : ℝ} {K : ℝ≥0}
    (hp : ‖p‖ = 1) (hf : ∀ x ∈ s, ‖f x‖ = 1)
    (hδ : 0 < δ) (hsep : ∀ x ∈ s, δ ≤ dist p (f x)) (hlip : LipschitzOnWith K f s) :
    ∃ g : X → E, Set.EqOn f g s ∧ (∀ x, ‖g x‖ = 1) ∧
      ∀ x y, dist (g x) (g y) ≤
        8 * (lipschitzExtensionConstant E : ℝ) * (1 / δ ^ 2) * K * dist x y := by
  let L : ℝ≥0 := ⟨1 / δ ^ 2, div_nonneg zero_le_one (sq_nonneg _)⟩
  have hnd (x) (hx : x ∈ s) : δ ≤ ‖p - f x‖ := by
    rw [← dist_eq_norm]
    exact hsep x hx
  have hchart : LipschitzOnWith (L * K) (fun x => invert (p - f x)) s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    refine (invert_lipschitz hδ (hnd x hx) (hnd y hy)).trans ?_
    rw [dist_sub_left, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip.dist_le_mul x hx y hy) L.val_nonneg
  obtain ⟨F, hF, hFs⟩ := hchart.extend_finite_dimension
  refine ⟨fun x => fromPlane p (F x), ?_, fun x => fromPlane_unit hp _, ?_⟩
  · intro x hx
    dsimp only
    rw [← hFs hx, fromPlane_chart hp (hf x hx) (norm_pos_iff.mp (hδ.trans_le (hnd x hx)))]
  · intro x y
    refine (fromPlane_lipschitz hp (F x) (F y)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hF.dist_le_mul x y) (by norm_num : (0 : ℝ) ≤ 8)).trans_eq ?_
    rw [NNReal.coe_mul, NNReal.coe_mul]
    rw [show (L : ℝ) = 1 / δ ^ 2 from rfl]
    ring

end Sphere

section Frame

variable {G : Type*} [Group G] [MetricSpace G] {X : Type*}

/-- The two invariances of the metric on unit quaternions used below. -/
structure BiInvariant (G : Type*) [Group G] [MetricSpace G] : Prop where
  left : ∀ a b c : G, dist (a * b) (a * c) = dist b c
  right : ∀ a b c : G, dist (a * c) (b * c) = dist a b

/-- Gauge-transform a single link or a path transporter. -/
def link (g : X → G) (U : X → X → G) (x y : X) := g x * U x y * (g y)⁻¹

/-- Relative gauge with respect to the local axial frame. -/
def relative (g T : X → G) (x : X) := g x * (T x)⁻¹

omit [MetricSpace G] in
theorem link_relative (g T : X → G) (U : X → X → G) (x y : X) :
    link (relative g T) (link T U) x y = link g U x y := by
  simp [relative, link, mul_assoc]

/-- In the axial frame, the discrepancy between a transformed link angle and
the distance across its two relative gauge values is at most the frame error. -/
theorem frame_error (h : BiInvariant G) (g T : X → G) (U : X → X → G) (x y : X) :
    |dist (link g U x y) 1 - dist (relative g T x) (relative g T y)| ≤
      dist (link T U x y) 1 := by
  rw [← link_relative g T U x y]
  let a := relative g T x
  let b := relative g T y
  let u := link T U x y
  change |dist (a * u * b⁻¹) 1 - dist a b| ≤ dist u 1
  have h₁ : dist (a * u * b⁻¹) 1 = dist (a * u) b := by
    simpa using h.right (a * u) b b⁻¹
  have h₂ : dist (a * u) a = dist u 1 := by simpa using h.left a u 1
  rw [h₁, ← h₂]
  exact abs_dist_sub_le _ _ _

variable [PseudoMetricSpace X]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Fill one cell in a prescribed local frame. The group is represented
isometrically on the unit sphere, using chordal distance. On boundary pairs
U may denote transport along a chosen boundary path. On neighboring vertices
U is the given link. The assumptions package the corresponding path estimates. -/
theorem extend_cell (h : BiInvariant G) (embed : G → E) (hi : Isometry embed)
    (hunit : ∀ a, ‖embed a‖ = 1) (honto : ∀ v : E, ‖v‖ = 1 → ∃ a, embed a = v)
    (s : Set X) (g T : X → G) (U : X → X → G)
    {A B : ℝ≥0} (hboundary : ∀ x ∈ s, ∀ y ∈ s, dist (link g U x y) 1 ≤ A * dist x y)
    (hframe : ∀ x y, dist (link T U x y) 1 ≤ B * dist x y)
    {p : E} (hp : ‖p‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ s, δ ≤ dist p (embed (relative g T x))) :
    ∃ g' : X → G, Set.EqOn g g' s ∧ ∀ x y, dist (link g' U x y) 1 ≤
      (8 * (lipschitzExtensionConstant E : ℝ) * (1 / δ ^ 2) * (A + B : ℝ) + B) *
        dist x y := by
  have hlip : LipschitzOnWith (A + B) (fun x => embed (relative g T x)) s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [hi.dist_eq, NNReal.coe_add, add_mul]
    linarith [(abs_le.mp (frame_error h g T U x y)).1, hboundary x hx y hy, hframe x y]
  obtain ⟨F, heq, hF, hLip⟩ := extend_sphere hp (fun _ _ => hunit _) hδ hsep hlip
  choose f hf using fun x => honto (F x) (hF x)
  let g' : X → G := fun x => f x * T x
  have hrel (x : X) : relative g' T x = f x := by simp [relative, g']
  refine ⟨g', ?_, ?_⟩
  · intro x hx
    have hr : relative g T x = f x := hi.injective ((heq hx).trans (hf x).symm)
    change g x = f x * T x
    rw [← hr]
    simp [relative]
  · intro x y
    have hd := (abs_le.mp (frame_error h g' T U x y)).2
    rw [hrel, hrel, ← hi.dist_eq (f x) (f y), hf, hf] at hd
    have hxy := hLip x y
    rw [NNReal.coe_add] at hxy
    rw [add_mul]
    linarith [hframe x y]

end Frame

end KS.Gauge
