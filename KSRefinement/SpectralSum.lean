import KSRefinement.EigenTail
import Mathlib.Analysis.PSeries

/-!
# Counting states by polynomial projections

The projection to degree at most n has a known trace, even when the
potential mixes degrees. Each eigenstate of energy e has at least a
quarter of its mass below a cutoff linear in e. These facts give a
summable negative power of the shifted spectrum, hence Gibbs summability
with any polynomial weight.
-/

noncomputable section
namespace KS.Graded
open Real Module ComplexConjugate
open scoped InnerProductSpace

theorem shifted_square : Summable (fun n : ℕ => 1 / (1 + (n:ℝ))^2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa only [Nat.cast_add,Nat.cast_one,add_comm] using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Parseval with real summands for an arbitrary countable complex basis. -/
theorem parseval (b : HilbertBasis ℕ ℂ E) (x : E) :
    HasSum (fun i => ‖⟪x,b i⟫_ℂ‖^2) (‖x‖^2) := by
  apply Complex.hasSum_ofReal.mp
  have h := b.hasSum_inner_mul_inner x x
  rw [inner_self_eq_norm_sq_to_K] at h
  rw [Complex.ofReal_pow]
  refine h.congr_fun ?_
  intro i
  rw [← inner_conj_symm (b i) x, Complex.mul_conj, Complex.sq_norm]

variable {H : Graded E}
def Growth (H : Graded E) (d : ℕ) : Prop :=
  ∀ n, finrank ℂ (H.F n) ≤ (1+n)^d

variable [CompleteSpace E]

namespace Basis
variable (B : H.Basis)

theorem projection (n : ℕ) :
    HasSum (fun i => ‖H.lo n (B.b i)‖^2) (finrank ℂ (H.F n) : ℝ) := by
  let b := stdOrthonormalBasis ℂ (H.F n)
  have hm (k : Fin (finrank ℂ (H.F n))) :
      HasSum (fun i => ‖⟪b k,(H.F n).orthogonalProjectionOnto (B.b i)⟫_ℂ‖^2) 1 := by
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    have hn : ‖(b k).val‖ = 1 := b.orthonormal.norm_eq_one k
    simpa only [hn,one_pow] using parseval B.b (b k).val
  have h := hasSum_sum (s := Finset.univ) (fun k _ => hm k)
  simp only [b.sum_sq_norm_inner_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h
  exact h

theorem cutoff : ∃ C : ℝ, 1 ≤ C ∧ ∀ i, ∃ n : ℕ, 1 + (n:ℝ) ≤ C * (1 + B.energy i) ∧
    1 ≤ 4 * ‖H.lo n (B.b i)‖^2 := by
  obtain ⟨A,hA,ht⟩ := H.tails 1
  refine ⟨2*A+2, by linarith, fun i => ?_⟩
  have he := (B.state i).nonneg
  let n := ⌈2*A*(1 + B.energy i)⌉₊
  have hn : 2*A*(1 + B.energy i) ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) < 2*A*(1 + B.energy i)+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨n,by linarith,?_⟩
  have ht' := ht (B.state i) n
  simp only [pow_one] at ht'
  have hhalf : ‖H.hi n (B.b i)‖ ≤ 1/2 :=
    le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 1 + (n:ℝ))
  have h := norm_sub_norm_le (B.b i) (H.lo n (B.b i))
  rw [B.b.orthonormal.norm_eq_one, ← hi_eq] at h
  nlinarith

theorem summable_inverse {d : ℕ} (hg : H.Growth d) :
    Summable (fun i => 1 / (1 + B.energy i)^(d+2)) := by
  let g := fun p : ℕ × ℕ => ‖H.lo p.1 (B.b p.2)‖^2 / (1 + (p.1:ℝ))^(d+2)
  have h (n : ℕ) : HasSum (fun i => g (n,i))
      ((finrank ℂ (H.F n) : ℝ) / (1 + (n:ℝ))^(d+2)) :=
    (B.projection n).div_const _
  have hs : Summable g := by
    refine (summable_prod_of_nonneg (f := g) (fun p => by
      change 0 ≤ g p
      unfold g
      positivity)).mpr ⟨fun n => (h n).summable,?_⟩
    simp_rw [fun n => (h n).tsum_eq]
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ shifted_square
    intro n
    rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg n) (by positivity)
  obtain ⟨C,hC,hcut⟩ := B.cutoff
  choose n hn hn' using hcut
  have inj : Function.Injective (fun i => (n i,i)) := fun _ _ h => congrArg Prod.snd h
  refine Summable.of_nonneg_of_le (fun i => by have := (B.state i).nonneg; positivity)
    (fun i => ?_) ((hs.comp_injective inj).mul_left (4 * C^(d+2)))
  have he := (B.state i).nonneg
  change 1 / (1 + B.energy i)^(d+2) ≤ 4 * C^(d+2) *
    (‖H.lo (n i) (B.b i)‖^2 / (1 + (n i:ℝ))^(d+2))
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (C * (1 + B.energy i))^(d+2) := pow_le_pow_left₀ (by positivity) (hn i) _
    _ ≤ 4 * ‖H.lo (n i) (B.b i)‖^2 * (C * (1 + B.energy i))^(d+2) :=
      le_mul_of_one_le_left (by positivity) (hn' i)
    _ = _ := by rw [mul_pow]; ring

theorem summable_exp {d : ℕ} (hg : H.Growth d) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun i => exp (-t * B.energy i) * (1 + B.energy i)^k) := by
  let p := k + (d+2)
  let C := exp t * (p.factorial : ℝ) / t^p
  refine Summable.of_nonneg_of_le (fun i => by have := (B.state i).nonneg; positivity)
    (fun i => ?_) ((B.summable_inverse hg).mul_left C)
  let e := B.energy i
  have he : 0 ≤ e := (B.state i).nonneg
  change exp (-t * e) * (1 + e)^k ≤ C * (1 / (1+e)^(d+2))
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
  have h := Real.pow_div_factorial_le_exp (t*(1+e)) (by positivity) p
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  unfold C
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = exp (-t * e) * (t^p * (1+e)^p) := by unfold p; ring
    _ ≤ exp (-t * e) * (exp (t*(1+e)) * (p.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← exp_add, show -t * e + t*(1+e) = t by ring]

end Basis
end KS.Graded
