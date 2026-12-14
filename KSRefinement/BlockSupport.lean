import KSRefinement.BinaryGrid

/-!
# Sharp dependence region for closed tiles

Agreement is required only on edges with both endpoints in the tile.
After k steps the extra margin, measured from the scaled coarse
vertices, is at most 2^k - 1. This treats links on shared faces as
boundary variables and excludes all links leaving a face.
-/

noncomputable section
namespace KS.Binary
open Cover Axial
open Block (Offset)

def Agree (D : Set Site) (U V : Links) : Prop :=
  ∀ x i, x ∈ D → step x i ∈ D → U (x,i) = V (x,i)

def margin (k : ℕ) (D : Set Site) : Set Site :=
  {y | ∃ x ∈ D, size (y-(2^k:ℕ) • x) ≤ 2^k-1}

variable {D E : Set Site} {U V : Links}

theorem Agree.mono (h : Agree D U V) (he : E ⊆ D) : Agree E U V :=
  fun x i hx hy => h x i (he hx) (he hy)

theorem margin_zero (D : Set Site) : margin 0 D ⊆ D := by
  rintro y ⟨x,hx,h⟩
  have he : y = x := by
    funext i
    have hh := (coord_le _ i).trans h
    simp only [pow_zero,one_smul,sub_self,Pi.sub_apply] at hh
    omega
  rwa [he]

theorem margin_succ (k : ℕ) (D : Set Site) : margin k (margin 1 D) ⊆ margin (k+1) D := by
  rintro z ⟨y,⟨x,hx,hy⟩,hz⟩
  simp only [pow_one,show 2-1 = (1:ℕ) by decide] at hy
  refine ⟨x,hx,?_⟩
  rw [pow_succ,mul_smul,show z-(2^k:ℕ) • 2 • x =
    (z-(2^k:ℕ) • y)+(2^k:ℕ) • (y-2 • x) by rw [smul_sub]; abel]
  have hp : 0 < (2:ℕ)^k := by positivity
  exact (size_add _ _).trans ((Nat.add_le_add hz ((Block.size_smul _ _).trans
    (Nat.mul_le_mul_left _ hy))).trans (by omega))

theorem segment_end {i a : ℤ} (hi : i ∈ Cover.segment a) : (i+1).natAbs ≤ a.natAbs := by
  simp only [Cover.segment,Finset.mem_Ico] at hi
  omega

theorem Agree.path {z x : Site} (h : Agree D U V)
    (hz : ∀ y, size y ≤ size x → z+y ∈ D) : Axial.path z U x = Axial.path z V x := by
  have eq (y : Site) (i : Fin 3) (hy : size y ≤ size x) (he : size (step y i) ≤ size x) :=
    h (z+y) i (hz _ hy) (by rw [← shift_step]; exact hz _ he)
  unfold Axial.path
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · apply walk_eq
    intro j hj
    exact eq _ _ (point_le ((segment_abs hj).trans (coord_le x 0)) (Nat.zero_le _)
      (Nat.zero_le _)) (by rw [step0]; exact point_le ((segment_end hj).trans (coord_le x 0)) (Nat.zero_le _) (Nat.zero_le _))
  · apply walk_eq
    intro j hj
    exact eq _ _ (point_le (coord_le x 0) ((segment_abs hj).trans (coord_le x 1))
      (Nat.zero_le _)) (by rw [step1]; exact point_le (coord_le x 0) ((segment_end hj).trans (coord_le x 1)) (Nat.zero_le _))
  · apply walk_eq
    intro j hj
    exact eq _ _ (point_le (coord_le x 0) (coord_le x 1)
      ((segment_abs hj).trans (coord_le x 2))) (by rw [step2]; exact point_le (coord_le x 0) (coord_le x 1) ((segment_end hj).trans (coord_le x 2)))

theorem Agree.connector (h : Agree (margin 1 D) U V) {z : Site} (hz : z ∈ D) :
    Binary.connector U z = Binary.connector V z := by
  funext b
  apply h.path
  intro y hy
  refine ⟨z,hz,?_⟩
  rw [pow_one,add_sub_cancel_left]
  exact hy.trans (offset_le b)

theorem base_mem {z : Site} (hz : z ∈ D) (b : Offset) : base z b ∈ margin 1 D :=
  ⟨z,hz,base_le _ _⟩

theorem middle_mem {z : Site} {i : Fin 3} (hz : z ∈ D) (hi : step z i ∈ D) (b : Offset) :
    step (base z b) i ∈ margin 1 D := by
  have ha (j : Fin 3) := (coord_le (offset b) j).trans (offset_le b)
  by_cases h : offset b i ≤ 0
  · refine ⟨z,hz,?_⟩
    rw [pow_one,base,← shift_step,add_sub_cancel_left]
    apply Finset.sup_le
    intro j _
    have hj := ha j
    simp only [step,Pi.add_apply,Pi.single_apply]
    split <;> subst_vars <;> omega
  refine ⟨step z i,hi,?_⟩
  rw [pow_one,step,step,base,smul_add,
    show 2 • z + offset b + Pi.single i 1 - (2 • z + 2 • Pi.single i 1) =
      offset b - Pi.single i 1 by simp only [two_smul]; abel]
  apply Finset.sup_le
  intro j _
  have hj := ha j
  simp only [Pi.sub_apply,Pi.single_apply]
  split <;> subst_vars <;> omega

theorem Agree.raw (h : Agree (margin 1 D) U V) : Agree D (Binary.raw U) (Binary.raw V) := by
  intro z i hz hi
  apply congrArg Block.raw
  funext b
  have hm := middle_mem hz hi b
  have he := h _ i hm (by rw [base_step]; exact base_mem hi _)
  simp only [words,first,second,h.connector hz,h.connector hi,h _ i (base_mem hz b) hm,he]

theorem Agree.iterate (k : ℕ) (h : Agree (margin k D) U V) :
    Agree D (Binary.raw^[k] U) (Binary.raw^[k] V) := by
  induction k generalizing D with
  | zero =>
    apply h.mono
    intro x hx
    exact ⟨x,hx,by simp only [pow_zero,one_smul,sub_self]; exact le_of_eq rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (ih (h.mono (margin_succ k D))).raw

theorem Agree.face (h : Agree D U V) {x : Site} {i j : Fin 3}
    (hx : x ∈ D) (hi : step x i ∈ D) (hj : step x j ∈ D)
    (hij : step (step x i) j ∈ D) : Axial.face U x i j = Axial.face V x i j := by
  have hji : step (step x j) i ∈ D := by
    rw [step,step,add_right_comm]
    exact hij
  rw [Axial.face,Axial.face,h _ _ hx hi,h _ _ hi hij,h _ _ hj hji,h _ _ hx hj]

end KS.Binary
