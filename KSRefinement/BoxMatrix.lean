import KSRefinement.LogTransfer

/-!
# The partial permutation matrix of a matched box

A row outside the common box is zero. The two location spaces can have
different periods and different distances outside the chosen box.
-/
noncomputable section
namespace KS.Decay
open Real Finset Matrix
open scoped Classical Matrix

variable {I I' J J' Z W : Type} [PseudoMetricSpace Z] [PseudoMetricSpace W]
  {p : I → Z} {p' : I' → W} {q : J → Z} {q' : J' → W}
  {z : Z} {y : W} {R r η C D : ℝ}

structure BoxMap (p : I → Z) (p' : I' → W) (z : Z) (y : W) (R : ℝ) where
  send : I → I'
  back : I' → I
  radial : ∀ i, dist z (p i) ≤ R → dist y (p' (send i)) = dist z (p i)
  reverse : ∀ i, dist y (p' i) ≤ R → dist z (p (back i)) = dist y (p' i)
  left : ∀ i, dist z (p i) ≤ R → back (send i) = i
  right : ∀ i, dist y (p' i) ≤ R → send (back i) = i

namespace BoxMap
variable (e : BoxMap p p' z y R) (f : BoxMap q q' z y R)

def symm : BoxMap p' p y z R := ⟨e.back,e.send,e.reverse,e.radial,e.right,e.left⟩

def mat : Matrix I I' ℝ := Matrix.of fun i j =>
  if dist z (p i) ≤ R ∧ e.send i = j then 1 else 0

theorem inside (i : I) (hi : dist z (p i) ≤ R) : dist y (p' (e.send i)) ≤ R :=
  (e.radial i hi).trans_le hi

theorem inj {i j : I} (hi : dist z (p i) ≤ R) (hj : dist z (p j) ≤ R) :
    e.send i = e.send j ↔ i = j :=
  ⟨fun h => (e.left i hi).symm.trans ((congrArg e.back h).trans (e.left j hj)),congrArg _⟩

theorem transpose : e.matᵀ = e.symm.mat := by
  ext j i
  simp only [mat,Matrix.transpose_apply,Matrix.of_apply,symm]
  have he : dist z (p i) ≤ R ∧ e.send i = j ↔ dist y (p' j) ≤ R ∧ e.back j = i := by
    constructor
    · rintro ⟨hi,rfl⟩
      exact ⟨e.inside i hi,e.left i hi⟩
    rintro ⟨hj,rfl⟩
    exact ⟨(e.reverse j hj).trans_le hj,e.right j hj⟩
  exact if_congr he rfl rfl

variable [Fintype I']

theorem mulVec_apply (v : I' → ℝ) (i : I) :
    (e.mat *ᵥ v) i = if dist z (p i) ≤ R then v (e.send i) else 0 := by
  by_cases h : dist z (p i) ≤ R <;>
    simp [Matrix.mulVec,dotProduct,mat,h,ite_mul]

theorem mul_apply (B : Matrix I' J' ℝ) (i : I) (j : J') :
    (e.mat * B) i j = if dist z (p i) ≤ R then B (e.send i) j else 0 :=
  e.mulVec_apply (fun a => B a j) i

theorem mul_norm [Fintype I] (v : I' → ℝ) : ‖e.mat *ᵥ v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [e.mulVec_apply]
  split
  · exact norm_le_pi_norm _ _
  simp

theorem mul_sum (B : Matrix I' J' ℝ) [Fintype J'] (i : I) :
    ∑ j, |(e.mat * B) i j| ≤ ∑ j, |B (e.send i) j| := by
  refine sum_le_sum fun j _ => ?_
  rw [e.mul_apply]
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

theorem sum_row (i : I) : ∑ j, |e.mat i j| ≤ 1 := by
  by_cases h : dist z (p i) ≤ R <;> simp [mat,h,apply_ite abs]

omit [Fintype I'] in
theorem apply_mul [Fintype I] (A : Matrix J I ℝ) (i : J) (j : I') :
    (A * e.mat) i j = if dist y (p' j) ≤ R then A i (e.back j) else 0 := by
  rw [← Matrix.transpose_apply (A*e.mat) j i,Matrix.transpose_mul,e.transpose,e.symm.mul_apply]
  rfl

theorem sum_mul [Fintype I] (A : Matrix J I ℝ) (i : J) :
    ∑ j, |(A * e.mat) i j| ≤ ∑ j, |A i j| := by
  refine (sum_le_sum (fun j _ => abs_sum_le_sum_abs (fun l => A i l * e.mat l j) univ)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun l _ => ?_
  simp only [abs_mul,← Finset.mul_sum]
  exact mul_le_of_le_one_right (abs_nonneg _) (e.sum_row l)

variable [Fintype J] [Fintype J']

omit [Fintype J'] in
theorem defect_entry (A : Matrix I J ℝ) (B : Matrix I' J' ℝ) {i : I} {j : J}
    (hi : dist z (p i) ≤ R) (hj : dist z (q j) ≤ R) :
    defect e.mat f.mat A B i (f.send j) = A i j - B (e.send i) (f.send j) := by
  rw [defect,Matrix.sub_apply,f.apply_mul,e.mul_apply,ite_eq_left (f.inside _ hj),
    f.left _ hj,ite_eq_left hi]

theorem defect_sum (A : Matrix I J ℝ) (B : Matrix I' J' ℝ)
    (ha : ∀ i, ∑ j, |A i j| ≤ C) (hb : ∀ i, ∑ j, |B i j| ≤ D) (i : I) :
    ∑ j, |defect e.mat f.mat A B i j| ≤ C+D := by
  refine (sum_le_sum fun j _ => abs_sub ((A*f.mat) i j) ((e.mat*B) i j)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add ((f.sum_mul A i).trans (ha i)) ((e.mul_sum B i).trans (hb _))

theorem transfer_entry {A : Matrix I J ℝ} {B : Matrix I' J' ℝ}
    (h : Transfers p z R η C e.mat f.mat A B)
    {i : I} {j : J} (hi : dist z (p i) ≤ R) (hj : dist z (q j) ≤ R) :
    |A i j - B (e.send i) (f.send j)| ≤ C * exp (-η * (R-dist z (p i))) := by
  have he := InteriorRows.entry h i (f.send j)
  rwa [e.defect_entry f A B hi hj,clearance,max_eq_right (sub_nonneg.mpr hi)] at he


theorem finite_range {A : Matrix I J ℝ} {B : Matrix I' J' ℝ} {L : ℝ}
    (ha : ∀ i, ∑ j, |A i j| ≤ C) (hb : ∀ i, ∑ j, |B i j| ≤ D)
    (hr : Band p' q' L B) (hl : 0 ≤ L) (hη : 0 ≤ η) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (he : ∀ i, dist z (p i) + L < R → ∀ j, dist z (q j) ≤ R →
      A i j = B (e.send i) (f.send j)) :
    Transfers p z R η (exp (η*L)*(C+D)) e.mat f.mat A B := by
  intro i
  by_cases hi : dist z (p i) + L < R
  · have hx : dist z (p i) ≤ R := by linarith
    have hz (j : J') : defect e.mat f.mat A B i j = 0 := by
      rw [defect,Matrix.sub_apply,f.apply_mul,e.mul_apply,ite_eq_left hx]
      split
      next hj =>
        rw [he i hi _ ((f.reverse j hj).trans_le hj),f.right j hj,sub_self]
      next hj =>
        have hn : B (e.send i) j = 0 := by
          by_contra hn
          apply hj
          exact (dist_triangle y (p' (e.send i)) _).trans
            ((add_le_add (e.radial i hx).le (hr _ _ hn)).trans hi.le)
        rw [hn,sub_self]
    simp only [hz,abs_zero,sum_const_zero,mul_zero]
    positivity
  refine mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (show clearance z R (p i) ≤ L from max_le hl (by linarith)) hη))
    (e.defect_sum f A B ha hb i) (sum_nonneg fun _ _ => abs_nonneg _) (exp_pos _).le

end BoxMap
end KS.Decay
