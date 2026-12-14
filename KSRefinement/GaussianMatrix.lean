import KSRefinement.TorusPower
import KSRefinement.PolarMatrix

/-!
# The periodic matrix of the minimizing Gaussian assignment

The entries are fixed by polarization. Its quadratic form is twice
the assigned energy, with the usual Hessian normalization.
-/
noncomputable section
namespace KS.Flat
open Cover Stencil Finset
open Grid (Point site)
open SlabTime (Short assigned assigned_move assigned_sum rooted coerciveRate)
open scoped Matrix Classical

variable {I : Type} [Fintype I] [DecidableEq I] {c : ℝ} {m : ℕ}

theorem quadratic_assignment (hc : Short c) (hm : 0 < m)
    {V : (I → ℝ) → Cochain} (hV : Rows V) (hb : ∀ x, Slab.boundedField (V x)) (z : Site) :
    Quadratic (fun x => assigned m c z (V x)) := by
  let P := fun p : Edge × Edge => fun x => rooted m c 0 p.1 p.2 *
    (V x (shift z p.1) * V x (shift z p.2))
  apply Quadratic.series (P := P)
  · intro p
    exact (Quadratic.product (hV _) (hV _)).const_mul _
  intro x
  rw [assigned_move hc hm]
  exact assigned_sum hc hm (tempered_of_bounded (shifted_bounded (hb x) z))

variable {N T k : ℕ} [NeZero N] [NeZero T]

def gaussian (N T k m : ℕ) [NeZero N] [NeZero T] (c : ℝ) (x : Source N T k → ℝ) :=
  ∑ i, power (N*2^k) (T*2^k) m c (extend (channel x i))

def gaussianMatrix (N T k m : ℕ) [NeZero N] [NeZero T] (c : ℝ) :=
  polar (gaussian N T k m c)

theorem gaussian_quadratic (hc : Short c) (hm : 0 < m) :
    Quadratic (gaussian N T k m c) := by
  unfold gaussian power
  apply Quadratic.sum (P := fun i x =>
    ∑ z : Point (N*2^k) (T*2^k), assigned m c (site z) (extend (channel x i)))
  intro i
  apply Quadratic.sum (P := fun z x => assigned m c (site z) (extend (channel x i)))
  intro z
  have h : Rows (fun x : Source N T k → ℝ => channel x i) := fun j => Form.read (j,i)
  exact quadratic_assignment hc hm ((extend_rows _ _ _).comp h)
    (fun x => (lift_periodic (includeFree (channel x i))).bounded) (site z)

theorem gaussian_matrix (hc : Short c) (hm : 0 < m) (x : Source N T k → ℝ) :
    Decay.quad (gaussianMatrix N T k m c) x = 2 * gaussian N T k m c x :=
  gaussian_quadratic hc hm x

theorem gaussian_lower (hc : Short c) (hm : 0 < m) (x : Source N T k → ℝ) :
    (2 * coerciveRate c) * Decay.mass (curlMatrix N T k *ᵥ x) ≤
      Decay.quad (gaussianMatrix N T k m c) x := by
  rw [gaussian_matrix hc hm,mul_assoc,gaussian,mass_channels,mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) zero_le_two
  intro i _
  rw [curlMatrix,matrix_channel]
  exact power_lower hc hm (lift_periodic (includeFree (channel x i)))

theorem gaussian_gap (k : ℕ) (hc : Short c) :
    ∃ b : ℝ, 0 < b ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m : ℕ, 0 < m →
      Decay.Gap b (Decay.flatHessian (constraintMatrix N T k) (gaussianMatrix N T k m c)) := by
  obtain ⟨b,hb,h⟩ := uniform_hessian k (mul_pos zero_lt_two (SlabTime.coerciveRate_pos hc.1))
  refine ⟨b,hb,?_⟩
  intro N T _ _ m hm
  exact h N T _ (gaussian_lower hc hm)

end KS.Flat
