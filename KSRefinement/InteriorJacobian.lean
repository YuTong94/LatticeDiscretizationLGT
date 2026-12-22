import KSRefinement.RootTransfer

/-!
# Change of a finite-range Jacobian at nearby inputs

Symmetry of the second derivative puts a displaced coordinate in the
column slot of a derivative bound. An interior weight then moves from
the row to the column at a cost depending only on the range.
-/
noncomputable section
namespace KS.Decay
open Real Flat Finset Smooth
open scoped Classical Matrix

variable {I J Z : Type} [Fintype I] [Fintype J] [PseudoMetricSpace Z]
  {p : I → Z} {q : J → Z} {z : Z} {R η G C L D : ℝ} {M : Matrix J I ℝ}

omit [Fintype J] in
theorem Band.interior (hb : Band q p D M) (hg : GrowthAt p 1 G)
    (hc : 0 ≤ C) (he : ∀ i j, innerWeight z R η (q i) * |M i j| ≤ C) :
    InteriorRows q z R η (exp ((0+1)*D)*G*C) M := by
  let B := Matrix.of fun i j => innerWeight z R η (q i) * M i j
  have hh : Band q p D B := by
    intro i j h
    exact hb _ _ (right_ne_zero_of_mul h)
  have hf (i j) : |B i j| = innerWeight z R η (q i) * |M i j| := by
    rw [show B i j = innerWeight z R η (q i) * M i j from rfl,abs_mul,abs_of_pos (innerWeight_pos ..)]
  have hr := hh.rows hg hc (fun i j => (hf i j).trans_le (he i j)) (le_refl 0)
  intro i
  rw [mul_sum]
  simpa only [hf] using hr.plain le_rfl i

omit [Fintype I] [Fintype J] in
theorem Band.shift (hb : Band q p D M) (hc : 0 ≤ C) (hη : 0 ≤ η)
    (he : ∀ i j, innerWeight z R η (q i) * |M i j| ≤ C) (i : I) (j : J) :
    innerWeight z R η (p i) * |Mᵀ i j| ≤ exp (η*D)*C := by
  rw [Matrix.transpose_apply]
  by_cases h : M j i = 0
  · rw [h,abs_zero,mul_zero]
    positivity
  have hw := innerWeight_move z R hη le_rfl (p i) (q j)
  rw [dist_comm] at hw
  refine (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb _ _ h) hη))
    (he j i) (mul_nonneg (innerWeight_pos ..).le (abs_nonneg _)) (exp_pos _).le

variable [DecidableEq I] {x w : I → ℝ} {s : Set (I → ℝ)}
  {f : (I → ℝ) → J → ℝ} {a : KernelCost}

theorem InteriorError.jacobian (h : InteriorError p z R η L (x-w))
    (hs : Convex ℝ s) (hx : x ∈ s) (hw : w ∈ s)
    (hf : ∀ v ∈ s, ContDiffAt ℝ 2 f v)
    (hh : ∀ v ∈ s, MatrixJet 1 q p a (Flat.jacobian f) v)
    (hL : 0 ≤ L) (hg : GrowthAt p (a.rate/2) G) (hη : 0 ≤ η) (ht : η ≤ a.rate/2)
    (i : J) (j : I) :
    innerWeight z R η (q i) * |(Flat.jacobian f x - Flat.jacobian f w) i j| ≤
      a.size * G * L := by
  apply h.scalar_on (f := fun v => Flat.jacobian f v i j) hs hx hw
    (fun v hv => (hh v hv i j).smooth.differentiableAt (by simp)) hL a.nonneg hg hη ht
  intro v hv l
  change |fixedDir (fun u => Flat.jacobian f u i j) (unit l) v| ≤ _
  rw [← d2_entry (hf v hv),(hf v hv).isSymmSndFDerivAt (by norm_num) (unit l) (unit j),
    d2_entry (hf v hv),← Real.norm_eq_abs,dist_comm,show 2*(a.rate/2) = a.rate by ring]
  exact ((hh v hv i l).fixedDir_le (Flat.unit_norm j).le).value

end KS.Decay
