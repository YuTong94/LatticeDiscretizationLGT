import KSRefinement.DecayBasic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The two flat gaps in Section 4.3

The space indexed by X contains the remaining tree-fixed link coordinates.
Y indexes coarse constraints and Z indexes plaquettes, including color.
A filling of a link relative to its block is encoded by the identity
F C + J L = I. Its absolute row and column bounds record the weighted area
of each filling and the maximum total multiplicity of a plaquette.

The proof allows these spaces and the matrices to vary. Only three scalars
enter the lower bound on the augmented constrained Hessian. The concrete
lattice construction of the right inverse and the fillings is external.
-/

noncomputable section
namespace KS.Decay
open Finset
open scoped Matrix

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

private theorem flat_quad (U : Matrix X X ℝ) (v : X → ℝ) :
    quad U v = v ⬝ᵥ (U *ᵥ v) := by
  simp only [quad, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private theorem flat_mass (v : X → ℝ) : mass v = v ⬝ᵥ v := by
  simp only [mass, dotProduct, sq]

private theorem flat_mass_nonneg (v : X → ℝ) : 0 ≤ mass v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem flat_mass_zero {v : X → ℝ} (h : mass v = 0) : v = 0 := by
  funext i
  have hh : (v i)^2 ≤ mass v :=
    Finset.single_le_sum (f := fun j => (v j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (hh.trans_eq h) (sq_nonneg _))

/-- The gap of the constraint Gram matrix follows from any right inverse
of bounded squared norm. This includes one assembled by gradient corrections. -/
theorem gram_gap [DecidableEq Y] (L : Matrix Y X ℝ) (R : Matrix X Y ℝ)
    (hLR : L * R = 1) {D : ℝ} (hD : 0 < D) (hR : ∀ v, mass (R *ᵥ v) ≤ D * mass v) :
    Gap (1 / D) (L * Lᵀ) := by
  intro v
  rw [flat_quad, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← flat_mass]
  have hx : (Lᵀ *ᵥ v) ⬝ᵥ (R *ᵥ v) = mass v := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hLR, Matrix.one_mulVec, flat_mass]
  have hc : ((Lᵀ *ᵥ v) ⬝ᵥ (R *ᵥ v))^2 ≤ mass (Lᵀ *ᵥ v) * mass (R *ᵥ v) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [hx] at hc
  have hv := flat_mass_nonneg v
  rcases hv.eq_or_lt with hv|hv
  · rw [← hv, mul_zero]
    exact flat_mass_nonneg _
  have hs := hc.trans (mul_le_mul_of_nonneg_left (hR v) (flat_mass_nonneg _))
  rw [sq, ← mul_assoc] at hs
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hD]
  exact le_of_mul_le_mul_right hs hv

private theorem gram_is_unit [DecidableEq Y] (L : Matrix Y X ℝ) (R : Matrix X Y ℝ)
    (hLR : L * R = 1) : IsUnit (L * Lᵀ) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v he
  have he' : (L * Lᵀ) *ᵥ (u-v) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
  have ht : Lᵀ *ᵥ (u-v) = 0 := by
    apply flat_mass_zero
    rw [flat_mass, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, he', dotProduct_zero]
  have h := congrArg (fun w => Rᵀ *ᵥ w) ht
  dsimp only at h
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hLR, Matrix.transpose_one,
    Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact sub_eq_zero.mp h

/-- Schur's inequality gives a dimension-independent bound on the total
squared size of all fillings, including cancellations in their signed weights. -/
theorem filling_mass (F : Matrix X Z ℝ) {A B : ℝ} (ha : 0 ≤ A)
    (hr : ∀ i, ∑ p, |F i p| ≤ A) (hc : ∀ p, ∑ i, |F i p| ≤ B)
    (z : Z → ℝ) : mass (F *ᵥ z) ≤ A * B * mass z := by
  have hi (i : X) : ((F *ᵥ z) i)^2 ≤ A * ∑ p, |F i p| * (z p)^2 := by
    have hs : 0 ≤ ∑ p, |F i p| * (z p)^2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr i) hs)
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · exact fun _ _ => abs_nonneg _
    · exact fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    · intro p _
      rw [mul_pow, ← mul_assoc, ← sq, sq_abs]
  refine le_trans (Finset.sum_le_sum fun i _ => hi i) ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [mass, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc p) (sq_nonneg _)

/-- A variation with zero linearized block is determined by its curl. -/
theorem filling_control [DecidableEq X] (F : Matrix X Z ℝ) (C : Matrix Z X ℝ)
    (J : Matrix X Y ℝ) (L : Matrix Y X ℝ) (fill : F * C + J * L = 1)
    {A B : ℝ} (ha : 0 ≤ A) (hr : ∀ i, ∑ p, |F i p| ≤ A) (hc : ∀ p, ∑ i, |F i p| ≤ B)
    (v : X → ℝ) (hv : L *ᵥ v = 0) : mass v ≤ A * B * mass (C *ᵥ v) := by
  have h : F *ᵥ (C *ᵥ v) = v := by
    have h' := congrArg (fun M : Matrix X X ℝ => M *ᵥ v) fill
    dsimp only at h'
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero, add_zero, Matrix.one_mulVec] at h'
    exact h'
  exact (congrArg mass h.symm).trans_le (filling_mass F ha hr hc _)

/-- The projection onto the direction of the constraints. The right inverse
used to show full rank need not be the canonical one used in this definition. -/
def flatProjection [DecidableEq Y] (L : Matrix Y X ℝ) : Matrix X X ℝ :=
  Lᵀ * ((L * Lᵀ)⁻¹ * L)

/-- Pull back the physical form by the constrained projection and add a unit
Gaussian on its orthogonal complement. -/
def flatHessian [DecidableEq X] [DecidableEq Y] (L : Matrix Y X ℝ)
    (U : Matrix X X ℝ) : Matrix X X ℝ :=
  let P := flatProjection L
  let K := 1 - P
  Kᵀ * U * K + Pᵀ * P

theorem flat_orthogonal [DecidableEq X] [DecidableEq Y] (L : Matrix Y X ℝ)
    (R : Matrix X Y ℝ) (hLR : L * R = 1) (v : X → ℝ) :
    let P := flatProjection L
    let K := 1 - P
    L *ᵥ (K *ᵥ v) = 0 ∧ mass v = mass (K *ᵥ v) + mass (P *ᵥ v) := by
  intro P K
  have hp : L * P = L := by
    have hi := Matrix.mul_nonsing_inv (L * Lᵀ)
      ((Matrix.isUnit_iff_isUnit_det _).mp (gram_is_unit L R hLR))
    unfold P flatProjection
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.one_mul]
  have hk : L *ᵥ (K *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, show L * K = 0 by rw [show K = 1 - P from rfl,
      Matrix.mul_sub, Matrix.mul_one, hp, sub_self], Matrix.zero_mulVec]
  have ho : (P *ᵥ v) ⬝ᵥ (K *ᵥ v) = 0 := by
    change ((Lᵀ * ((L * Lᵀ)⁻¹ * L)) *ᵥ v) ⬝ᵥ (K *ᵥ v) = 0
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      hk, dotProduct_zero]
  have ho' : (K *ᵥ v) ⬝ᵥ (P *ᵥ v) = 0 := (dotProduct_comm _ _).trans ho
  have hv : K *ᵥ v + P *ᵥ v = v := by
    rw [← Matrix.add_mulVec, show K + P = 1 from sub_add_cancel _ _, Matrix.one_mulVec]
  refine ⟨hk, ?_⟩
  calc
    mass v = mass (K *ᵥ v + P *ᵥ v) := congrArg mass hv.symm
    _ = _ := by
      rw [flat_mass, add_dotProduct, dotProduct_add, dotProduct_add,
        ho, ho', zero_add, add_zero, flat_mass, flat_mass]

theorem flatHessian_quad [DecidableEq X] [DecidableEq Y]
    (L : Matrix Y X ℝ) (U : Matrix X X ℝ) (v : X → ℝ) :
    quad (flatHessian L U) v =
      quad U ((1 - flatProjection L) *ᵥ v) + mass (flatProjection L *ᵥ v) := by
  unfold flatHessian
  dsimp only
  rw [flat_quad, Matrix.add_mulVec, dotProduct_add,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose, flat_quad, flat_mass]

/-- Geometric and Gaussian inputs for the flat configuration. No spectral
lower bound or locality estimate for the inverse of H is assumed. -/
structure FlatGeometry {X : Type} [Fintype X] [DecidableEq X] (H : Matrix X X ℝ)
    (γ A B : ℝ) where
  Y : Type
  Z : Type
  [coarse : Fintype Y]
  [faces : Fintype Z]
  [dec : DecidableEq Y]
  L : Matrix Y X ℝ
  R : Matrix X Y ℝ
  right : L * R = 1
  C : Matrix Z X ℝ
  F : Matrix X Z ℝ
  J : Matrix X Y ℝ
  fill : F * C + J * L = 1
  area : ∀ i, ∑ p, |F i p| ≤ A
  multiplicity : ∀ p, ∑ i, |F i p| ≤ B
  U : Matrix X X ℝ
  curl : ∀ v, γ * mass (C *ᵥ v) ≤ quad U v
  hessian : H = flatHessian L U

attribute [instance] FlatGeometry.coarse FlatGeometry.faces FlatGeometry.dec

/-- The same three input constants give a common gap, independently of
the lattice size and blocking depth. The cap at one is the auxiliary gap. -/
theorem FlatGeometry.gap [DecidableEq X] {H : Matrix X X ℝ} {γ A B : ℝ}
    (D : FlatGeometry H γ A B) (hγ : 0 < γ) (ha : 0 < A) (hb : 0 < B) :
    Gap (min 1 (γ / (A * B))) H := by
  intro v
  let P := flatProjection D.L
  let k := (1 - P) *ᵥ v
  obtain ⟨hk, hm⟩ := flat_orthogonal D.L D.R D.right v
  have hfill := filling_control D.F D.C D.J D.L D.fill ha.le D.area D.multiplicity k hk
  have hctrl : γ / (A * B) * mass k ≤ quad D.U k := by
    refine le_trans ?_ (D.curl k)
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos ha hb), mul_assoc γ, mul_comm _ (A * B)]
    exact mul_le_mul_of_nonneg_left hfill hγ.le
  rw [D.hessian, flatHessian_quad, hm, mul_add]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (flat_mass_nonneg k)).trans hctrl
  · exact mul_le_of_le_one_left (flat_mass_nonneg _) (min_le_left _ _)

/-! ## From individual path fillings to the flat geometry -/

/-- Signed multiplicities of a bounded collection of cells give a row
or column estimate. The support can overcount the nonzero terms. -/
theorem support_bound (f : X → ℝ) (s : Finset X) {A R : ℝ}
    (hn : 0 ≤ R) (hcard : (s.card : ℝ) ≤ A) (hb : ∀ i ∈ s, |f i| ≤ R)
    (hzero : ∀ i, i ∉ s → f i = 0) : ∑ i, |f i| ≤ A * R := by
  have h := Finset.sum_le_card_nsmul s (fun i => |f i|) R hb
  rw [nsmul_eq_mul] at h
  refine le_trans (le_of_eq (Finset.sum_subset (Finset.subset_univ s) ?_).symm)
    (h.trans (mul_le_mul_of_nonneg_right hcard hn))
  exact fun i _ hi => abs_eq_zero.mpr (hzero i hi)

variable {T : Type} [Fintype T]

private theorem average_abs_bound (w : T → ℝ) (f : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) (ht : ∑ t, w t = 1) {A : ℝ}
    (hf : ∀ t, ∑ i, |f t i| ≤ A) : ∑ i, |∑ t, w t * f t i| ≤ A := by
  calc
    _ ≤ ∑ i, ∑ t, |w t * f t i| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t, w t * ∑ i, |f t i| := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, abs_mul, abs_of_nonneg (hw _)]
    _ ≤ ∑ t, w t * A :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hf t) (hw t)
    _ = A := by rw [← Finset.sum_mul, ht, one_mul]

/-- For an internal edge the reference path lies on the tree, hence its
linearized value vanishes. For a crossing edge the mean of the reference
paths is the corresponding coarse link. Each signed filling has boundary
equal to the edge minus its reference path in the tree-fixed coordinates. -/
def FlatGeometry.ofPaths [DecidableEq X] [DecidableEq Y] {γ A B : ℝ}
    (L : Matrix Y X ℝ) (R : Matrix X Y ℝ) (hLR : L * R = 1)
    (C : Matrix Z X ℝ) (U : Matrix X X ℝ) (hU : ∀ v, γ * mass (C *ᵥ v) ≤ quad U v)
    (J : Matrix X Y ℝ) (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (ht : ∑ t, w t = 1)
    (path : T → Matrix X X ℝ) (avg : ∑ t, w t • path t = J * L)
    (fill : T → Matrix X Z ℝ) (boundary : ∀ t, fill t * C + path t = 1)
    (area : ∀ t i, ∑ p, |fill t i p| ≤ A) (overlap : ∀ t p, ∑ i, |fill t i p| ≤ B) :
    FlatGeometry (flatHessian L U) γ A B where
  Y := Y
  Z := Z
  L := L
  R := R
  right := hLR
  C := C
  F := ∑ t, w t • fill t
  J := J
  fill := by
    rw [← avg, Matrix.sum_mul, ← Finset.sum_add_distrib]
    simp only [Matrix.smul_mul, ← smul_add, boundary, ← Finset.sum_smul, ht, one_smul]
  area i := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact average_abs_bound w (fun t p => fill t i p) hw ht (fun t => area t i)
  multiplicity p := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact average_abs_bound w (fun t i => fill t i p) hw ht (fun t => overlap t p)
  U := U
  curl := hU
  hessian := rfl

/-! ## Constructing the right inverse by endpoint gauge correction -/

omit [Fintype Y] in
/-- The raw block on unrestricted fine links is the straight average A
plus a coarse gradient D times the offset E. G extends an anchor gauge by
a fine gradient. After tree fixing by T₀ the raw block remains unchanged. -/
theorem corrected_right [DecidableEq Y] {W : Type} [Fintype W]
    (L : Matrix Y X ℝ) (T₀ : Matrix X Z ℝ)
    (A : Matrix Y Z ℝ) (S : Matrix Z Y ℝ) (G : Matrix Z W ℝ)
    (D : Matrix Y W ℝ) (E : Matrix W Z ℝ)
    (hA : A * S = 1) (hT : L * T₀ = A + D * E) (hG : L * T₀ * G = D) :
    L * (T₀ * (S - G * E * S)) = 1 := by
  rw [← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hG, hT, Matrix.add_mul, hA, add_sub_cancel_right]

/-- Quantitative Gram bound for the corrected right inverse. The three
constants bound squared operator norms of the straight lift, the endpoint
correction and the tree fixing map, respectively. -/
theorem corrected_gram_gap [DecidableEq Y] {W : Type} [Fintype W]
    (L : Matrix Y X ℝ) (T₀ : Matrix X Z ℝ)
    (A : Matrix Y Z ℝ) (S : Matrix Z Y ℝ) (G : Matrix Z W ℝ)
    (D : Matrix Y W ℝ) (E : Matrix W Z ℝ)
    (hA : A * S = 1) (hT : L * T₀ = A + D * E) (hG : L * T₀ * G = D)
    {b c d : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d)
    (hs : ∀ v, mass (S *ᵥ v) ≤ b * mass v)
    (he : ∀ z, mass ((G * E) *ᵥ z) ≤ c * mass z)
    (ht : ∀ z, mass (T₀ *ᵥ z) ≤ d * mass z) :
    Gap (1 / (d * (2 * (1 + c) * b))) (L * Lᵀ) := by
  apply gram_gap L _ (corrected_right L T₀ A S G D E hA hT hG)
    (mul_pos hd (mul_pos (mul_pos zero_lt_two (add_pos_of_pos_of_nonneg one_pos hc)) hb))
  intro v
  rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, mul_assoc d]
  apply (ht _).trans
  apply mul_le_mul_of_nonneg_left _ hd.le
  let x := S *ᵥ v
  let y := (G * E) *ᵥ x
  have h : mass (x - y) ≤ 2 * (mass x + mass y) := by
    rw [mass, mass, mass, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Pi.sub_apply]
    nlinarith [sq_nonneg (x i + y i)]
  have hxy : mass y ≤ c * mass x := he x
  have hx : mass x ≤ b * mass v := hs v
  exact h.trans (by linarith [mul_le_mul_of_nonneg_left hx hc])

end KS.Decay
