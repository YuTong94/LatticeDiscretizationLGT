import KSRefinement.FiniteMomentum

/-!
# Distinctness and orthogonality of the microscopic frequencies

Sampling on the coarse anchors identifies the original character.
The remaining phase ambiguity is an integer multiple of the entire
alias period, which vanishes on the chosen half-open interval.
-/
noncomputable section
namespace KS.Modes
open Grid (Point direction project site project_site)
open Cover (Site step)
open Fiber (Dir Momentum Alias)
open Real Finset
open scoped ComplexConjugate Classical

variable {N T M : ℕ}

theorem shift_injective (hM : 0 < M) (t : ℝ) {i j : Fin M}
    (h : Tent.phase ((t + 2*π*i.val)/M) = Tent.phase ((t + 2*π*j.val)/M)) :
    i = j := by
  obtain ⟨z,hz⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have he := congrArg Complex.im hz
  simp at he
  have hd : (i.val:ℝ)-j.val = z*(M:ℝ) := by
    apply mul_left_cancel₀ (by positivity : 2*π ≠ 0)
    have hp : (M:ℝ) ≠ 0 := by positivity
    field_simp at he
    linear_combination he
  have hn : (i.val:ℤ)-j.val = z*(M:ℤ) := by exact_mod_cast hd
  apply Fin.ext
  rcases lt_trichotomy z 0 with hn'|hn'|hn'
  · have hz' := mul_le_mul_of_nonneg_right (by omega : z ≤ -1) (Int.natCast_nonneg M)
    rw [neg_one_mul] at hz'
    omega
  · rw [hn',zero_mul] at hn
    omega
  have hz' := mul_le_mul_of_nonneg_right (by omega : 1 ≤ z) (Int.natCast_nonneg M)
  rw [one_mul] at hz'
  omega

variable [NeZero N] [NeZero T] [NeZero M]

theorem alias_injective : Function.Injective
    (fun p : Frequency N T × Alias M => aliasChar p.1 p.2) := by
  rintro ⟨χ,m⟩ ⟨ψ,n⟩ (he : aliasChar χ m = aliasChar ψ n)
  have hχ : χ = ψ := by
    ext z
    have hh := DFunLike.congr_fun he (project _ _ (M • site z))
    rwa [alias_coarse,alias_coarse,project_site] at hh
  subst ψ
  have hm : m = n := by
    funext i
    have hh := DFunLike.congr_fun he (project _ _ (step 0 i))
    rw [alias_step,alias_step] at hh
    exact shift_injective (NeZero.pos M) (theta χ i) hh
  rw [hm]

theorem orthogonal {G : Type} [AddCommGroup G] [Fintype G] (χ ψ : Characters G) :
    ∑ x, conj (χ x) * ψ x = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  have he (x : G) : conj (χ x) * ψ x = (ψ - χ) x := by
    rw [AddChar.sub_apply,AddChar.map_neg_eq_conj,mul_comm]
  simp_rw [he]
  simp only [AddChar.sum_eq_ite,sub_eq_zero,eq_comm (a := ψ)]

theorem alias_orthogonal (i j : Frequency N T × Alias M) :
    (∑ z, conj (aliasChar i.1 i.2 z) * aliasChar j.1 j.2 z) =
      if i = j then (Fintype.card (Point (N*M) (T*M)) : ℂ) else 0 := by
  simp only [orthogonal,show aliasChar i.1 i.2 = aliasChar j.1 j.2 ↔ i = j from
    alias_injective.eq_iff]

end KS.Modes
