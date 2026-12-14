import KSRefinement.SpatialSquare

/-!
# Chordal costs and deterministic comparison of spatial energies

Each positive link occurs twice in the list of all spatial squares,
counting occurrences even in the smallest periods.
-/

noncomputable section
namespace KS.Micro
open Wilson Energy Axial Torus Finset

def q (u v : SU2) := cost (u⁻¹*v)

theorem q_nonneg (u v : SU2) : 0 ≤ q u v := cost_nonneg _

theorem q_symm (u v : SU2) : q u v = q v u := by
  unfold q
  rw [← cost_inv,mul_inv_rev,inv_inv]

theorem q_left (u v a : SU2) : q (a*u) (a*v) = q u v := by
  simp [q,mul_assoc]

theorem q_right (u v a : SU2) : q (u*a) (v*a) = q u v := by
  have h : (u*a)⁻¹ * (v*a) = a⁻¹ * (u⁻¹*v) * (a⁻¹)⁻¹ := by group
  rw [q,h,cost_conj]
  rfl

theorem q_inv (u v : SU2) : q u⁻¹ v⁻¹ = q u v := by
  rw [← q_right _ _ v,inv_mul_cancel,← q_left _ _ u⁻¹]
  simp [q,cost_inv]
  exact q_symm v u

theorem q_triangle (u v w : SU2) : q u w ≤ 2*(q u v + q v w) := by
  have he : u⁻¹*w = (u⁻¹*v)*(v⁻¹*w) := by group
  have h := gap_mul (u⁻¹*v) (v⁻¹*w)
  rw [← he] at h
  have hs := pow_le_pow_left₀ (gap_nonneg _) h 2
  unfold q
  nlinarith only [gap_sq (u⁻¹*w),gap_sq (u⁻¹*v),gap_sq (v⁻¹*w),
    sq_nonneg (gap (u⁻¹*v)-gap (v⁻¹*w)),hs]

theorem q_mul (u v a b : SU2) : q (u*v) (a*b) ≤ 2*(q u a + q v b) := by
  have h := q_triangle (u*v) (a*v) (a*b)
  rwa [q_right,q_left] at h

variable {N : ℕ}

def localCost (U V : Config N) (x : Vertex N) (i : Fin 2) := q (U x i) (V x i)

theorem square_cost (U V : Config N) (x : Vertex N) :
    cost (square x U) ≤ 2*cost (square x V) +
      8*(localCost U V x 0 + localCost U V (x+axis 0) 1 +
        (localCost U V (x+axis 1) 0 + localCost U V x 1)) := by
  have h := q_triangle 1 (square x V) (square x U)
  rw [q_symm (square x V),show ∀ u, q 1 u = cost u from fun u => by simp [q],
    show q 1 (square x V) = cost (square x V) by simp [q]] at h
  have he : q (square x U) (square x V) ≤
      4*(localCost U V x 0 + localCost U V (x+axis 0) 1 +
        (localCost U V (x+axis 1) 0 + localCost U V x 1)) := by
    rw [square_eq,square_eq,mul_assoc (_ * _),mul_assoc (V _ _ * _)]
    refine (q_mul _ _ _ _).trans ?_
    simp only [localCost]
    have h₁ := q_mul (U x 0) (U (x+axis 0) 1) (V x 0) (V (x+axis 0) 1)
    have h₂ := q_mul (U (x+axis 1) 0)⁻¹ (U x 1)⁻¹ (V (x+axis 1) 0)⁻¹ (V x 1)⁻¹
    rw [q_inv,q_inv] at h₂
    linarith only [h₁,h₂]
  linarith only [h,he]

variable [NeZero N]

def shiftCost (U V : Config N) := ∑ e : Link N, localCost U V e.1 e.2

theorem shift_nonneg (U V : Config N) : 0 ≤ shiftCost U V :=
  sum_nonneg fun _ _ => q_nonneg _ _

theorem shift_triangle (U V W : Config N) :
    shiftCost U V ≤ 2*(shiftCost U W + shiftCost V W) := by
  unfold shiftCost
  rw [← sum_add_distrib,Finset.mul_sum]
  apply sum_le_sum
  intro e _
  rw [localCost,localCost,localCost,q_symm (V _ _)]
  exact q_triangle _ _ _

theorem shift_eq (U V : Config N) : shiftCost U V =
    (∑ x, localCost U V x 0) + ∑ x, localCost U V x 1 := by
  rw [shiftCost,Fintype.sum_prod_type]
  simp [Fin.sum_univ_two,sum_add_distrib]

theorem energy_le (U V : Config N) : energy U ≤ 2*energy V + 16*shiftCost U V := by
  have h := sum_le_sum (s := (univ : Finset (Vertex N))) fun x _ => square_cost U V x
  have he (i j : Fin 2) :
      (∑ x, localCost U V (x+axis j) i) = ∑ x, localCost U V x i :=
    Equiv.sum_comp (Equiv.addRight (axis j)) (fun x => localCost U V x i)
  simp only [sum_add_distrib,← mul_sum,he] at h
  rw [shift_eq]
  change (∑ x, cost (square x U)) ≤ 2*(∑ x, cost (square x V)) + _
  linarith only [h]

theorem energy_one : energy (1 : Config N) = 0 := by
  change (∑ x, cost (square x (1:Config N))) = 0
  simp [square_eq]

end KS.Micro
