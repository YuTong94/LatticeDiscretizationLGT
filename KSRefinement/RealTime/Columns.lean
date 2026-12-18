import KSRefinement.RealTime.System
import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# Hilbert–Schmidt space as square-summable columns

The two indices of a matrix unit are the row and column in the physical
energy basis. This representation keeps real-time evolution unitary and
allows direct comparison to the original thermal diagonal sum.
-/
noncomputable section
namespace KS.RealTime
open Real ComplexConjugate
open scoped InnerProductSpace

abbrev Columns (E : Type) [NormedAddCommGroup E] := lp (fun _ : ℕ => E) 2

namespace Diagonal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (H : Diagonal E ℕ)

def unitEntry (p : ℕ × ℕ) : Columns E := lp.single 2 p.2 (H.b p.1)

theorem orthonormal : Orthonormal ℂ H.unitEntry := by
  apply orthonormal_iff_ite.mpr
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [unitEntry,lp.inner_single_left,lp.single_apply]
  by_cases h : j = l
  · subst l
    simp [orthonormal_iff_ite.mp H.b.orthonormal i k]
  simp [h]

variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem total : (Submodule.span ℂ (Set.range H.unitEntry))ᗮ = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  apply lp.ext
  funext j
  apply H.ext
  intro i
  have hi := (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span
    (Set.mem_range_self (f := H.unitEntry) (i,j)))
  rw [unitEntry,lp.inner_single_left] at hi
  exact hi.trans (inner_zero_right _).symm

def liouville : Diagonal (Columns E) (ℕ × ℕ) where
  b := HilbertBasis.mkOfOrthogonalEqBot H.orthonormal H.total
  energy p := H.energy p.1 - H.energy p.2

theorem entry (i j : ℕ) (x : Columns E) :
    ⟪H.liouville.b (i,j),x⟫_ℂ = ⟪H.b i,x j⟫_ℂ := by
  simp only [liouville,HilbertBasis.coe_mkOfOrthogonalEqBot,unitEntry,lp.inner_single_left]

theorem U_column (t : ℝ) (x : Columns E) (j : ℕ) :
    (H.liouville.U t x) j = phase (imaginary (-t)) (H.energy j) • H.U t (x j) := by
  apply H.ext
  intro i
  rw [← H.entry, H.liouville.U_acts t x (i,j), H.entry, inner_smul_right,H.U_acts t _ i,
    ← mul_assoc]
  change phase _ (H.energy i - H.energy j) * _ = _
  rw [phase,phase,phase,← Complex.exp_add,Complex.ofReal_sub]
  simp only [imaginary,Complex.ofReal_neg]
  congr 2
  ring

theorem eigen_column (t : ℝ) (x : Columns E) (j : ℕ) (c : ℂ) (hx : x j = c • H.b j) :
    (H.liouville.U t x) j = x j := by
  rw [H.U_column,hx,map_smul,H.U_basis,smul_comm _ c,smul_smul (phase _ _),← phase_add]
  simp [phase,imaginary]

end Diagonal

namespace Columns
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [InnerProductSpace ℂ E] in
theorem mem (x : ℕ → E) (h : Summable fun j => ‖x j‖^2) :
    Memℓp x 2 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)).mpr
  simpa using h

def left (A : E →L[ℂ] E) : Columns E →L[ℂ] Columns E :=
  lp.mapCLM 2 (fun _ : ℕ => A) (norm_nonneg A) (fun _ => le_rfl)

theorem left_apply (A : E →L[ℂ] E) (x : Columns E) (j : ℕ) :
    (left A x) j = A (x j) := rfl

theorem left_le {A : E →L[ℂ] E} (h : ∀ x, ‖A x‖ ≤ ‖x‖) (v : Columns E) :
    ‖left A v‖ ≤ ‖v‖ := lp.norm_mono (by norm_num) (fun i => h (v i))

theorem left_symmetric {A : E →L[ℂ] E} (h : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ)
    (v w : Columns E) : ⟪left A v,w⟫_ℂ = ⟪v,left A w⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact tsum_congr fun i => h (v i) (w i)

end Columns
end KS.RealTime
