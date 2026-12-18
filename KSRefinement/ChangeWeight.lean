import KSRefinement.ExtractedColor

/-!
# Changing the exponential weight

Moving to a smaller weight contracts the coefficient norm. The
underlying unweighted tensors are identical. This relation respects
all polynomially growing test fields and, in particular, all the
nonlinear trial densities.
-/
noncomputable section
namespace KS.Rooted
open Real Finset
open scoped Classical
variable {L : Type} {r : L → ℕ} {n : ℕ} {μ ν ξ : ℝ} {v w u v' w' : Coeff L n}

def SameTensor (r : L → ℕ) (μ ν : ℝ) (v w : Coeff L n) : Prop :=
  ∀ z, v z * (weight μ (radius r) z)⁻¹ = w z * (weight ν (radius r) z)⁻¹

namespace SameTensor

theorem refl (r : L → ℕ) (μ : ℝ) (v : Coeff L n) : SameTensor r μ μ v v := fun _ => rfl

theorem symm (h : SameTensor r μ ν v w) : SameTensor r ν μ w v := fun z => (h z).symm

theorem trans (h : SameTensor r μ ν v w) (g : SameTensor r ν ξ w u) :
    SameTensor r μ ξ v u := fun z => (h z).trans (g z)

theorem eq (h : SameTensor r μ μ v w) : v = w := by
  apply lp.ext
  exact funext fun z => mul_right_cancel₀ (inv_ne_zero (weight_pos _ _ _).ne') (h z)

theorem zero (r : L → ℕ) (μ ν : ℝ) (n : ℕ) :
    SameTensor r μ ν (0 : Coeff L n) 0 := by intro z; simp

theorem add (h : SameTensor r μ ν v w) (g : SameTensor r μ ν v' w') :
    SameTensor r μ ν (v+v') (w+w') := by
  intro z
  simp only [FunLike.coe_add,Pi.add_apply,add_mul,h z,g z]

theorem sub (h : SameTensor r μ ν v w) (g : SameTensor r μ ν v' w') :
    SameTensor r μ ν (v-v') (w-w') := by
  intro z
  simp only [FunLike.coe_sub,Pi.sub_apply,sub_mul,h z,g z]

theorem smul (h : SameTensor r μ ν v w) (c : ℝ) :
    SameTensor r μ ν (c • v) (c • w) := by
  intro z
  simp only [FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,h z]

theorem sum {ι : Type} (s : Finset ι) {V W : ι → Coeff L n}
    (h : ∀ i ∈ s, SameTensor r μ ν (V i) (W i)) :
    SameTensor r μ ν (∑ i ∈ s, V i) (∑ i ∈ s, W i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero r μ ν n
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem forms (h : SameTensor r μ ν v w) (hp : 0 < μ) (hq : 0 < ν) (p : ℕ) :
    form hp p r n v = form hq p r n w := by
  ext x
  refine (form_sum hp p r v x).unique ((form_sum hq p r w x).congr_fun ?_)
  intro z
  simp only [← mul_assoc,h z]

theorem of_forms (hp : 0 < μ) (hq : 0 < ν)
    (h : form hp 0 r n v = form hq 0 r n w) : SameTensor r μ ν v w := by
  intro z
  rw [← probe hp,← probe hq,h]

theorem density {v w : Coeff Cover.Component n} (h : SameTensor Cover.radius μ ν v w)
    (hp : 0 < μ) (hq : 0 < ν) (z : Cover.Site) (U : Axial.Links) :
    Axial.density μ v z U = Axial.density ν w z U := by
  rw [Axial.value hp,Axial.value hq,h.forms hp hq]

end SameTensor

theorem change_mass (r : L → ℕ) (h : ν ≤ μ) (v : Coeff L n) :
    Mass (fun z => |v z * exp ((ν-μ) * radius r z)|) ‖v‖ := by
  have hv : Mass (fun z => |v z|) ‖v‖ :=
    ⟨fun _ => abs_nonneg _,summable_array _,(norm_array v).symm.le⟩
  refine hv.smaller (fun _ => abs_nonneg _) fun z => ?_
  rw [abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Nat.cast_nonneg _)))

def reweight (r : L → ℕ) (h : ν ≤ μ) (n : ℕ) : Coeff L n →L[ℝ] Coeff L n :=
  LinearMap.mkContinuous ({
    toFun := fun v => ⟨fun z => v z * exp ((ν-μ) * radius r z),memℓp_gen (by
      simpa [abs_mul] using (change_mass r h v).summable)⟩
    map_add' := by
      intro x y
      apply lp.ext
      exact funext fun z => add_mul (x z) (y z) _
    map_smul' := by
      intro c x
      apply lp.ext
      exact funext fun z => mul_assoc c (x z) _
    } : Coeff L n →ₗ[ℝ] Coeff L n) 1 fun v => by
      rw [one_mul,norm_array]
      exact (change_mass r h v).bound

theorem reweight_apply (r : L → ℕ) (h : ν ≤ μ) (v : Coeff L n) (z : Fin n → L) :
    reweight r h n v z = v z * exp ((ν-μ) * radius r z) := rfl

theorem reweight_norm (r : L → ℕ) (h : ν ≤ μ) (v : Coeff L n) :
    ‖reweight r h n v‖ ≤ ‖v‖ := by rw [norm_array]; exact (change_mass r h v).bound

theorem reweight_same (r : L → ℕ) (h : ν ≤ μ) (v : Coeff L n) :
    SameTensor r μ ν v (reweight r h n v) := by
  intro z
  rw [reweight_apply,mul_assoc,weight,weight,← exp_neg,← exp_neg,← exp_add]
  ring_nf

theorem reweight_eq (g : SameTensor r μ ν v w) (h : ν ≤ μ) : reweight r h n v = w :=
  ((reweight_same r h v).symm.trans g).eq

end KS.Rooted
