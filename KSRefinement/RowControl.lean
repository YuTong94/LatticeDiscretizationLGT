import KSRefinement.ContractRows

/-!
# Products and inverses in exponentially weighted row bounds

The variation is measured in the same norm as the matrix itself.
-/
noncomputable section
namespace KS.Decay
open Real
open scoped Matrix

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {I J K Z : Type} [PseudoMetricSpace Z]

structure RowControl [Fintype J] (p : I → Z) (q : J → Z) (s : Set E)
    (η A L : ℝ) (U : E → Matrix I J ℝ) : Prop where
  size : 0 ≤ A
  slope : 0 ≤ L
  bound : ∀ x ∈ s, ExpRows p q η A (U x)
  change : ∀ x ∈ s, ∀ y ∈ s, ExpRows p q η (L*‖y-x‖) (U y - U x)

structure VectorControl [Fintype I] (s : Set E) (A L : ℝ) (v : E → I → ℝ) : Prop where
  size : 0 ≤ A
  slope : 0 ≤ L
  bound : ∀ x ∈ s, ‖v x‖ ≤ A
  change : ∀ x ∈ s, ∀ y ∈ s, ‖v y - v x‖ ≤ L*‖y-x‖

namespace RowControl
variable [Fintype J] {p : I → Z} {q : J → Z} {r : K → Z} {s : Set E} {t : Set F}
    {η θ A B L M : ℝ} {U V : E → Matrix I J ℝ}

theorem const {U : Matrix I J ℝ} (ha : 0 ≤ A) (h : ExpRows p q η A U) :
    RowControl p q s η A 0 (fun _ => U) := by
  refine ⟨ha,le_rfl,fun _ _ => h,fun _ _ _ _ => ?_⟩
  simp [ExpRows]

theorem restrict (h : RowControl p q s η A L U) (ht : θ ≤ η) :
    RowControl p q s θ A L U :=
  ⟨h.size,h.slope,fun x hx => (h.bound x hx).restrict ht,
    fun x hx y hy => (h.change x hx y hy).restrict ht⟩

theorem comp {g : F → E} (h : RowControl p q s η A L U) (hm : 0 ≤ M)
    (he : Set.MapsTo g t s) (hg : ∀ x ∈ t, ∀ y ∈ t, ‖g y - g x‖ ≤ M*‖y-x‖) :
    RowControl p q t η A (L*M) (U ∘ g) := by
  refine ⟨h.size,mul_nonneg h.slope hm,fun x hx => h.bound _ (he hx),fun x hx y hy => ?_⟩
  exact (h.change _ (he hx) _ (he hy)).mono
    ((mul_le_mul_of_nonneg_left (hg x hx y hy) h.slope).trans_eq (mul_assoc ..).symm)

theorem add (h : RowControl p q s η A L U) (k : RowControl p q s η B M V) :
    RowControl p q s η (A+B) (L+M) (fun x => U x + V x) := by
  refine ⟨add_nonneg h.size k.size,add_nonneg h.slope k.slope,
    fun x hx => (h.bound x hx).add (k.bound x hx),fun x hx y hy => ?_⟩
  rw [add_mul,add_sub_add_comm]
  exact (h.change x hx y hy).add (k.change x hx y hy)

theorem sub (h : RowControl p q s η A L U) (k : RowControl p q s η B M V) :
    RowControl p q s η (A+B) (L+M) (fun x => U x - V x) := by
  refine ⟨add_nonneg h.size k.size,add_nonneg h.slope k.slope,
    fun x hx => (h.bound x hx).sub (k.bound x hx),fun x hx y hy => ?_⟩
  rw [add_mul,sub_sub_sub_comm]
  exact (h.change x hx y hy).sub (k.change x hx y hy)

theorem mul [Fintype K] {V : E → Matrix J K ℝ}
    (h : RowControl p q s η A L U) (k : RowControl q r s η B M V) (he : 0 ≤ η) :
    RowControl p r s η (A*B) (L*B+A*M) (fun x => U x * V x) := by
  refine ⟨mul_nonneg h.size k.size,add_nonneg (mul_nonneg h.slope k.size)
    (mul_nonneg h.size k.slope),fun x hx => (h.bound _ hx).mul (k.bound _ hx) he k.size,
    fun x hx y hy => ?_⟩
  have hu := (h.change x hx y hy).mul (k.bound y hy) he k.size
  have hv := (h.bound x hx).mul (k.change x hx y hy) he (mul_nonneg k.slope (norm_nonneg _))
  have hw := hu.add hv
  rw [Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel] at hw
  exact hw.mono (by exact le_of_eq (by ring))

theorem mulVec [Fintype I] {v : E → J → ℝ}
    (h : RowControl p q s η A L U) (k : VectorControl s B M v) (he : 0 ≤ η) :
    VectorControl s (A*B) (L*B+A*M) (fun x => U x *ᵥ v x) := by
  refine ⟨mul_nonneg h.size k.size,add_nonneg (mul_nonneg h.slope k.size)
    (mul_nonneg h.size k.slope),fun x hx =>
    ((h.bound _ hx).norm he h.size _).trans (mul_le_mul_of_nonneg_left (k.bound _ hx) h.size),
    fun x hx y hy => ?_⟩
  have hl := mul_nonneg h.slope (norm_nonneg (y-x))
  have hu := ((h.change x hx y hy).norm he hl (v y)).trans
    (mul_le_mul_of_nonneg_left (k.bound _ hy) hl)
  have hv := ((h.bound x hx).norm he h.size (v y-v x)).trans
    (mul_le_mul_of_nonneg_left (k.change x hx y hy) h.size)
  have hw := norm_add_le_of_le hu hv
  rw [Matrix.sub_mulVec,Matrix.mulVec_sub,sub_add_sub_cancel] at hw
  exact hw.trans_eq (by ring)

theorem inverse [DecidableEq J] {U : E → Matrix J J ℝ} (he : 0 ≤ η) (ha : 0 ≤ A)
    (hl : 0 ≤ L) (hu : ∀ x ∈ s, U x * (U x)⁻¹ = 1 ∧ (U x)⁻¹ * U x = 1 ∧
      ExpRows q q η A (U x)⁻¹)
    (hd : ∀ x ∈ s, ∀ y ∈ s, ExpRows q q η (L*‖y-x‖) (U y - U x)) :
    RowControl q q s η A (A*L*A) (fun x => (U x)⁻¹) := by
  refine ⟨ha,mul_nonneg (mul_nonneg ha hl) ha,fun x hx => (hu _ hx).2.2,fun x hx y hy => ?_⟩
  have hh := (((hu _ hy).2.2.mul (hd y hy x hx) he (mul_nonneg hl (norm_nonneg _))).mul
    (hu _ hx).2.2 he ha)
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc, (hu _ hx).1,
    (hu _ hy).2.1,Matrix.mul_one,Matrix.one_mul,norm_sub_rev x y] at hh
  exact hh.mono (by exact le_of_eq (by ring))

end RowControl
end KS.Decay
