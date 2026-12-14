import KSRefinement.ColorMatrix

/-!
# The two uniform flat gaps for the tree and block matrices

The rank estimate uses a local, generally nonorthogonal section.
The augmented quadratic form uses the orthogonal splitting.
-/
noncomputable section
namespace KS.Flat
open Decay Torus
open scoped Matrix Classical

abbrev Source (N T k : ℕ) := Colored (Fine N T k)
abbrev Target (N T : ℕ) := Colored (Bond N T)
abbrev Faces (N T k : ℕ) := Colored (Plaquette (N*2^k) (T*2^k))

def constraintMatrix (N T k : ℕ) [NeZero N] [NeZero T] : Matrix (Target N T) (Source N T k) ℝ :=
  asMatrix (down_rows N T k)
def sectionMatrix (N T k : ℕ) [NeZero N] [NeZero T] : Matrix (Source N T k) (Target N T) ℝ :=
  asMatrix (up_rows N T k)
def curlMatrix (N T k : ℕ) [NeZero N] [NeZero T] : Matrix (Faces N T k) (Source N T k) ℝ :=
  asMatrix (faces_rows N T k)

theorem matrix_section (N T k : ℕ) [NeZero N] [NeZero T] :
    constraintMatrix N T k * sectionMatrix N T k = 1 :=
  matrix_right (down_rows N T k) (up_rows N T k) (fun y => down_up y k)

theorem uniform_gram (k : ℕ) :
    ∃ g : ℝ, 0 < g ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      Gap g (constraintMatrix N T k * (constraintMatrix N T k)ᵀ) := by
  obtain ⟨D,hd,h⟩ := up_bound k
  refine ⟨1/D,by positivity,?_⟩
  intro N T _ _
  exact gram_gap _ _ (matrix_section N T k) hd (matrix_bound _ D (h N T))

theorem uniform_kernel (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ x : Source N T k → ℝ,
      constraintMatrix N T k *ᵥ x = 0 → mass x ≤ D * mass (curlMatrix N T k *ᵥ x) := by
  obtain ⟨D,hd,h⟩ := zero_bound k
  refine ⟨D,hd,?_⟩
  intro N T _ _
  exact matrix_kernel (down_rows N T k) (faces_rows N T k) D (h N T)

theorem uniform_hessian (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ b : ℝ, 0 < b ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
    ∀ H : Matrix (Source N T k) (Source N T k) ℝ,
      (∀ x, γ * mass (curlMatrix N T k *ᵥ x) ≤ quad H x) →
      Gap b (flatHessian (constraintMatrix N T k) H) := by
  obtain ⟨D,hd,h⟩ := uniform_kernel k
  refine ⟨min 1 (γ/D),by positivity,?_⟩
  intro N T _ _ H hH x
  let P := flatProjection (constraintMatrix N T k)
  let y := (1-P) *ᵥ x
  obtain ⟨hy,hx⟩ := flat_orthogonal _ _ (matrix_section N T k) x
  have hc : γ / D * mass y ≤ quad H y := by
    refine le_trans ?_ (hH y)
    rw [div_mul_eq_mul_div,div_le_iff₀ hd,mul_assoc,mul_comm _ D]
    exact mul_le_mul_of_nonneg_left (h N T y hy) hγ.le
  have hn (v : Source N T k → ℝ) : 0 ≤ mass v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [flatHessian_quad,hx,mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_right _ _) (hn y)).trans hc)
    (mul_le_of_le_one_left (hn _) (min_le_left _ _))

end KS.Flat
