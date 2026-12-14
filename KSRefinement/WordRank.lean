import KSRefinement.Words
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Polynomial size of each cutoff

Words allow continuously many directions and arbitrary order. We first
expand each letter in four real coordinates. Commutativity then reduces
each word to an exponent vector with one entry for every link coordinate.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Module

def unitVec (j : Fin 4) : Q :=
  ![⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩] j

abbrev Index (N : ℕ) := Link N × Fin 4

variable {N : ℕ}

def coord (i : Index N) : Wave N := X (i.1, unitVec i.2)

theorem coordinates (l : Link N) (U : Config N) :
    coord (l,0) U = ((U l.1 l.2 : Q).re : ℂ) ∧
    coord (l,1) U = ((U l.1 l.2 : Q).imI : ℂ) ∧
    coord (l,2) U = ((U l.1 l.2 : Q).imJ : ℂ) ∧
    coord (l,3) U = ((U l.1 l.2 : Q).imK : ℂ) := by
  simp [coord,X,unitVec,Quaternion.inner_def,Quaternion.mul_re]

theorem expand_X (l : Letter N) :
    X l = (l.2.re : ℂ) • coord (l.1,0) + (l.2.imI : ℂ) • coord (l.1,1) +
      (l.2.imJ : ℂ) • coord (l.1,2) + (l.2.imK : ℂ) • coord (l.1,3) := by
  funext U
  obtain ⟨a,b,c,d⟩ := coordinates l.1 U
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,a,b,c,d,X,Quaternion.inner_def,
    Quaternion.mul_re,Quaternion.star_imI,Quaternion.star_imJ,Quaternion.star_imK,
    Quaternion.star_re]
  push_cast
  ring

private def raw (N d : ℕ) : Submodule ℂ (Wave N) :=
  Submodule.span ℂ {f | ∃ v : List (Index N), v.length ≤ d ∧ (v.map coord).prod = f}

private theorem raw_step (i : Index N) {d : ℕ} {f : Wave N} (hf : f ∈ raw N d) :
    coord i * f ∈ raw N (d+1) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨v,hv,rfl⟩ := h
    exact Submodule.subset_span ⟨i::v,by simpa using hv, by simp⟩
  | zero => simp
  | add _ _ _ _ a b => rw [mul_add]; exact (raw _ _).add_mem a b
  | smul c _ _ a => rw [mul_smul_comm]; exact (raw _ _).smul_mem c a

private theorem raw_of_word (w : Word N) (d : ℕ) (h : w.length ≤ d) : mon w ∈ raw N d := by
  induction w generalizing d with
  | nil => exact Submodule.subset_span ⟨[], Nat.zero_le _, by simp [mon]⟩
  | cons l w ih =>
    cases d with
    | zero => simp at h
    | succ d =>
      have hw := ih d (by simpa using h)
      rw [mon,expand_X]
      simp only [add_mul,smul_mul_assoc]
      repeat' first
        | apply (raw N (d+1)).add_mem
        | apply (raw N (d+1)).smul_mem
        | exact raw_step _ hw

variable [NeZero N]

def exponents {d : ℕ} (m : Index N → Fin (d+1)) : Wave N :=
  ∏ i, coord i ^ (m i).val

theorem span_bound (N : ℕ) [NeZero N] (d : ℕ) :
    space N d ≤ Submodule.span ℂ (Set.range (exponents (N := N) (d := d))) := by
  classical
  have h : space N d ≤ raw N d := by
    refine Submodule.span_le.mpr ?_
    rintro f ⟨w,hw,rfl⟩
    exact raw_of_word _ _ hw
  apply h.trans
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v,hv,rfl⟩
  apply Submodule.subset_span
  letI : BEq (Index N) := instBEqOfDecidableEq
  let m := fun i => (⟨v.count i,Nat.lt_succ_of_le (List.count_le_length.trans hv)⟩ : Fin (d+1))
  refine ⟨m,?_⟩
  rw [Finset.prod_list_map_count]
  unfold exponents
  symm
  change _ = ∏ i, coord i ^ v.count i
  refine Finset.prod_subset (f := fun i => coord i ^ v.count i)
    (Finset.subset_univ v.toFinset) ?_
  intro i _ hi
  have hz : v.count i = 0 := List.count_eq_zero.mpr (by simpa using hi)
  simp [hz]

instance finite (N : ℕ) [NeZero N] (d : ℕ) : FiniteDimensional ℂ (space N d) := by
  haveI := FiniteDimensional.span_of_finite ℂ (Set.finite_range (exponents (N := N) (d := d)))
  exact FiniteDimensional.of_injective (Submodule.inclusion (span_bound N d))
    (Submodule.inclusion_injective _)

theorem rank (N : ℕ) [NeZero N] (d : ℕ) :
    finrank ℂ (space N d) ≤ (1+d)^Fintype.card (Index N) := by
  classical
  let g := exponents (N := N) (d := d)
  haveI := FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  refine (Submodule.finrank_mono (span_bound N d)).trans ((finrank_span_le_card
    (R := ℂ) (Set.range g)).trans ?_)
  rw [Set.toFinset_card]
  simpa only [Fintype.card_fun, Fintype.card_fin, add_comm] using Fintype.card_range_le g

end KS.Hamiltonian.Poly
