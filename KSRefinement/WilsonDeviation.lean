import KSRefinement.WilsonRectangleSplit

/-!
# Accumulated quadratic error when linearizing an ordered product
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ}
variable {U : Config N} {X Y : Section N} {A B C K L J D E F Z : ℝ}
variable (i j : Fin 2) (x : Vertex N)
open Set
variable {V : ℝ → Config N} {t a b r : ℝ} {s : Set ℝ} {P : ℝ → Section N}
variable {R : Fin 2 → Section N} {S : ℝ}
variable {u : ℝ}
open SpatialHeat
variable {D₀ D₁ : ℝ}
open FlowTransfer
variable {M m n l : ℕ} {z : Vertex M}
variable (U : Config N) (w h d : ℕ)
variable {p q : SU2} {v w : Quat}

structure Deviation (p : SU2) (v : Quat) (K : ℝ) : Prop where
  size : ‖(p : Quat) - 1‖ ≤ K
  error : ‖(p : Quat) - 1 - v‖ ≤ K^2

theorem Deviation.start : Deviation 1 0 0 := by
  constructor <;> simp

theorem Deviation.single (h : ‖(p:Quat)-1‖ ≤ K) : Deviation p ((p:Quat)-1) K :=
  ⟨h,by rw [sub_self,norm_zero]; exact sq_nonneg _⟩

theorem Deviation.nn (h : Deviation p v K) : 0 ≤ K := (norm_nonneg _).trans h.size

theorem Deviation.mul (hp : Deviation p v K) (hq : Deviation q w L) :
    Deviation (p*q) (v+w) (K+L) := by
  constructor
  · have he := chord_mul p q 1 1
    rw [one_mul] at he
    exact he.trans (add_le_add hp.size hq.size)
  change ‖(p:Quat)*q - 1 - (v+w)‖ ≤ _
  have he : (p:Quat)*q-1-(v+w) = ((p:Quat)-1-v)+((q:Quat)-1-w)+((p:Quat)-1)*((q:Quat)-1) := by
    rw [sub_mul,mul_sub,one_mul,mul_one]
    abel
  rw [he]
  refine (norm_add_le ..).trans ?_
  have h₁ := (norm_add_le ..).trans (add_le_add hp.error hq.error)
  have h₂ := mul_le_mul hp.size hq.size (norm_nonneg _) hp.nn
  rw [norm_mul]
  exact (add_le_add h₁ h₂).trans (by nlinarith only [mul_nonneg hp.nn hq.nn])

theorem Deviation.turn (h : Deviation p v K) (g : SU2) :
    Deviation (g*p*g⁻¹) (carry g v) K := by
  have he : ((g*p*g⁻¹:SU2) : Quat) - 1 = carry g ((p:Quat)-1) := by
    rw [carry_sub,show carry g 1 = 1 by
      rw [carry,mul_one,unitary.mul_star_self_of_mem g.property]]
    rfl
  constructor
  · rw [he,carry_norm]; exact h.size
  rw [he,← carry_sub,carry_norm]; exact h.error

end KS.WilsonHeat
