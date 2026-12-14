import KSRefinement.InverseConsequences

/-!
# Sensitivity to small local changes and arbitrary distant changes

Split the resolvent identity at the boundary of the comparison box.
The interior part only uses unweighted row estimates. Each nonzero term of
the exterior part travels at least the box radius from the observation site,
so the exponential weights give an additional small factor.
-/
noncomputable section
namespace KS.Decay
open Real Finset
variable {X : Type} [Fintype X] [PseudoMetricSpace X]
  {η V g C D K : ℝ} {A B E : Matrix X X ℝ}

/-- The middle factor vanishes when both indices lie in the observation ball. -/
theorem Rows.exterior_product (hA : Rows η C A) (hE : Rows η K E) (hB : Rows η D B)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hK : 0 ≤ K) (hD : 0 ≤ D) (a : X) (M : ℝ)
    (hloc : ∀ i j, dist i a < M → dist j a < M → E i j = 0) :
    ∑ z, |(A * E * B) a z| ≤ C * K * D * exp (-(η*M)) := by
  let t := ((hA.toRow hC).attach (hE.toRow hK) (fun _ i => i)).attach
    (hB.toRow hD) (fun _ p => p.2)
  have ht : ∀ b, t.length a b < M → t.value a b = 0 := by
    rintro ⟨⟨i,j⟩,z⟩ h
    change dist a i + dist i j + dist j z < M at h
    have hi : dist i a < M := by
      rw [dist_comm]
      linarith [dist_nonneg (x := i) (y := j), dist_nonneg (x := j) (y := z)]
    have hj : dist j a < M := by
      rw [dist_comm]
      linarith [dist_triangle a i j, dist_nonneg (x := j) (y := z)]
    change A a i * E i j * B j z = 0
    rw [hloc i j hi hj, mul_zero, zero_mul]
  refine le_trans ?_ (t.support_tail hη a ht)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_le_sum fun z _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [Matrix.mul_apply, sum_mul]
  exact abs_sum_le_sum_abs _ _

variable [DecidableEq X]

/-- An unweighted local error suffices. The constants do not involve the
number of indices in the ball or the volume of its complement. -/
theorem Controlled.local_change_le (h : Controlled η V g A) (k : Controlled η V g B)
    (hg : 0 < g) (hη : 0 ≤ η) (hV : 0 < V) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ra : Rows η C A) (rb : Rows η D B) (a : X) (M ε : ℝ)
    (hloc : ∀ i, ∑ j, (if dist i a < M ∧ dist j a < M then |A i j - B i j| else 0) ≤ ε) :
    ∑ z, |A⁻¹ a z - B⁻¹ a z| ≤
      V/(g/2) * ε * (V/(g/2)) + V/(g/2) * (D+C) * (V/(g/2)) * exp (-(η*M)) := by
  let N : Matrix X X ℝ := Matrix.of fun i j =>
    if dist i a < M ∧ dist j a < M then B i j - A i j else 0
  let F : Matrix X X ℝ := B - A - N
  have hN : Rows 0 ε N := by
    intro i
    refine le_trans (sum_le_sum fun j _ => ?_) (hloc i)
    simp only [N, Matrix.of_apply, zero_mul, exp_zero, one_mul]
    split
    · exact (abs_sub_comm ..).le
    · simp
  have hε : 0 ≤ ε := (sum_nonneg fun j _ =>
    mul_nonneg (exp_pos _).le (abs_nonneg _)).trans (hN a)
  have hF : Rows η (D+C) F := by
    intro i
    refine le_trans (sum_le_sum fun j _ => ?_) ((rb.difference ra) i)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    simp only [F, N, Matrix.sub_apply, Matrix.of_apply]
    split
    · simp
    · simp
  have hzero (i j : X) (hi : dist i a < M) (hj : dist j a < M) : F i j = 0 := by
    simp [F, N, hi, hj]
  have hq : 0 ≤ V/(g/2) := by positivity
  have r := h.at_zero.2.2
  have s := k.at_zero.2.2
  have hn := (((r.restrict hη).product hN le_rfl hq hε).product
    (s.restrict hη) le_rfl (mul_nonneg hq hε) hq) a
  simp only [zero_mul, exp_zero, one_mul] at hn
  have hf := r.exterior_product hF s hη hq (add_nonneg hD hC) hq a M hzero
  have hid : A⁻¹ - B⁻¹ = A⁻¹ * N * B⁻¹ + A⁻¹ * F * B⁻¹ := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, show N + F = B - A from add_sub_cancel _ _,
      Matrix.mul_sub, Matrix.sub_mul, h.at_zero.2.1, Matrix.mul_assoc, k.at_zero.1,
      Matrix.mul_one, Matrix.one_mul]
  refine le_trans ?_ (add_le_add hn hf)
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← Matrix.sub_apply, hid, Matrix.add_apply]
  exact abs_add_le _ _

end KS.Decay
