import KSRefinement.InteriorError
import KSRefinement.LogRows

/-!
# Transporting matrices between different lattices

The transfer of a product has two errors. The inverse identity has
one error and the two bounding resolvents may act on different spaces.
-/
noncomputable section
namespace KS.Decay
open Matrix Finset Real
open scoped Matrix

variable {I J K I' J' K' Z : Type} [Fintype J] [Fintype K]
  [Fintype I'] [Fintype J'] [Fintype K'] [PseudoMetricSpace Z]
  {p : I → Z} {q : J → Z} {z : Z} {R η θ C D U V : ℝ}

def defect (P : Matrix I I' ℝ) (Q : Matrix J J' ℝ) (A : Matrix I J ℝ) (B : Matrix I' J' ℝ) :=
  A*Q - P*B

def Transfers (p : I → Z) (z : Z) (R η C : ℝ) (P : Matrix I I' ℝ) (Q : Matrix J J' ℝ)
    (A : Matrix I J ℝ) (B : Matrix I' J' ℝ) :=
  InteriorRows p z R η C (defect P Q A B)

namespace Transfers
variable {P : Matrix I I' ℝ} {Q : Matrix J J' ℝ} {S : Matrix K K' ℝ}
  {A H : Matrix I J ℝ} {B L : Matrix I' J' ℝ} {X : Matrix J K ℝ} {Y : Matrix J' K' ℝ}

theorem weaken (h : Transfers p z R θ C P Q A B) (hη : 0 ≤ η) (ht : η ≤ θ) (hc : C ≤ D) :
    Transfers p z R η D P Q A B := InteriorRows.weaken h hη ht le_rfl hc

theorem add (h : Transfers p z R η C P Q A B) (g : Transfers p z R η D P Q H L) :
    Transfers p z R η (C+D) P Q (A+H) (B+L) := by
  unfold Transfers defect
  rw [Matrix.add_mul,Matrix.mul_add,add_sub_add_comm]
  exact InteriorRows.add h g

theorem sub (h : Transfers p z R η C P Q A B) (g : Transfers p z R η D P Q H L) :
    Transfers p z R η (C+D) P Q (A-H) (B-L) := by
  unfold Transfers defect
  rw [Matrix.sub_mul,Matrix.mul_sub,sub_sub_sub_comm,sub_eq_add_neg]
  exact InteriorRows.add h (InteriorRows.neg g)

theorem smul (h : Transfers p z R η C P Q A B) (t : ℝ) :
    Transfers p z R η (|t| * C) P Q (t • A) (t • B) := by
  unfold Transfers defect
  rw [Matrix.smul_mul,Matrix.mul_smul,← smul_sub]
  exact InteriorRows.smul h t

theorem mul (h : Transfers p z R η C P Q A B) (g : Transfers q z R η D Q S X Y)
    (ha : ExpRows p q θ U A) (hy : ∀ j, ∑ k, |Y j k| ≤ V)
    (hη : 0 ≤ η) (ht : η ≤ θ) (hd : 0 ≤ D) (hv : 0 ≤ V) :
    Transfers p z R η (U*D+C*V) P S (A*X) (B*Y) := by
  have he : defect P S (A*X) (B*Y) = A * defect Q S X Y + defect P Q A B * Y := by
    rw [defect,defect,defect,Matrix.mul_sub,Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [Transfers,he]
  exact (InteriorRows.left g ha hη ht hd).add (InteriorRows.right h hy hv)

theorem apply (h : Transfers p z R η C P Q A B) {v : J → ℝ} {w : J' → ℝ}
    (hv : InteriorError q z R η D (v - Q *ᵥ w)) (hw : ‖w‖ ≤ V)
    (ha : ExpRows p q θ U A) (hη : 0 ≤ η) (ht : η ≤ θ) (hd : 0 ≤ D) :
    InteriorError p z R η (U*D+C*V) (A *ᵥ v - P *ᵥ (B *ᵥ w)) := by
  have he : A *ᵥ v - P *ᵥ (B *ᵥ w) = A *ᵥ (v-Q *ᵥ w) + defect P Q A B *ᵥ w := by
    rw [defect,Matrix.sub_mulVec,Matrix.mulVec_sub,Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    abel
  rw [he]
  exact (hv.mulVec ha hη ht hd).add (InteriorRows.apply h hw)

variable [Fintype I] [DecidableEq I] [DecidableEq I'] {M : Matrix I I ℝ} {N : Matrix I' I' ℝ}

theorem one (P : Matrix I I' ℝ) (p : I → Z) (z : Z) (R η : ℝ) :
    Transfers p z R η 0 P P 1 1 := by
  intro i
  simp [defect]

theorem inverse (h : Transfers p z R η C P P M N)
    (hm : IsUnit M.det) (hn : IsUnit N.det)
    (ha : ExpRows p p θ U M⁻¹) (hb : ∀ j, ∑ k, |N⁻¹ j k| ≤ V)
    (hη : 0 ≤ η) (ht : η ≤ θ) (hc : 0 ≤ C) (hv : 0 ≤ V) :
    Transfers p z R η (U*C*V) P P M⁻¹ N⁻¹ := by
  have he : defect P P M⁻¹ N⁻¹ = -(M⁻¹ * defect P P M N * N⁻¹) := by
    rw [defect,defect,Matrix.mul_sub,← Matrix.mul_assoc,nonsing_inv_mul _ hm,
      Matrix.one_mul,Matrix.sub_mul,Matrix.mul_assoc M⁻¹,Matrix.mul_assoc P,mul_nonsing_inv _ hn,
      Matrix.mul_one,neg_sub]
  rw [Transfers,he]
  exact ((InteriorRows.left h ha hη ht hc).right hb hv).neg

end Transfers
end KS.Decay
