import KSRefinement.ContractionSum

/-!
# Comparing shell derivatives across different finite coordinate sets

A relation specifies which coordinates correspond inside the two boxes.
The error and the two absolute values are controlled at zero, recursively
through the prescribed order. The relation need not cover exterior indices.
-/
noncomputable section
namespace KS.Shell
open RegularTest Real

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {q : I → J → Prop} {ε A B : ℝ} {n k : ℕ}
  {F F' : Row I → ℝ} {G G' : Row J → ℝ}

structure ValueMatch (ε x y A : ℝ) : Prop where
  left : |x| ≤ A
  right : |y| ≤ A
  error : |x-y| ≤ A * ε

namespace ValueMatch
variable {x y x' y' : ℝ}

theorem nonneg (h : ValueMatch ε x y A) : 0 ≤ A := (abs_nonneg _).trans h.left

theorem weaken (h : ValueMatch ε x y A) (he : 0 ≤ ε) (ha : A ≤ B) : ValueMatch ε x y B :=
  ⟨h.left.trans ha,h.right.trans ha,h.error.trans (mul_le_mul_of_nonneg_right ha he)⟩

theorem add (h : ValueMatch ε x y A) (g : ValueMatch ε x' y' B) :
    ValueMatch ε (x+x') (y+y') (A+B) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h.left g.left),
    (abs_add_le _ _).trans (add_le_add h.right g.right),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.error g.error)

theorem scale (h : ValueMatch ε x y A) {c : ℝ} (hc : |c| ≤ 1) :
    ValueMatch ε (c*x) (c*y) A := by
  constructor
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans h.left
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans h.right
  · rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans h.error

theorem mul (h : ValueMatch ε x y A) (g : ValueMatch ε x' y' B) :
    ValueMatch ε (x*x') (y*y') (2*A*B) := by
  have hab : A*B ≤ 2*A*B := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg h.nonneg g.nonneg) (by norm_num)
  constructor
  · rw [abs_mul]
    exact (mul_le_mul h.left g.left (abs_nonneg _) h.nonneg).trans hab
  · rw [abs_mul]
    exact (mul_le_mul h.right g.right (abs_nonneg _) h.nonneg).trans hab
  · rw [show x*x'-y*y' = (x-y)*x'+y*(x'-y') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul h.error g.left (abs_nonneg _) ((abs_nonneg _).trans h.error))
      (mul_le_mul h.right g.error (abs_nonneg _) h.nonneg)).trans_eq (by ring)

end ValueMatch

def JetMatch (q : I → J → Prop) (ε : ℝ) : ℕ → (Row I → ℝ) → (Row J → ℝ) → ℝ → Prop
  | 0,F,G,A => RegularTest 0 F ∧ RegularTest 0 G ∧ ValueMatch ε (F 0) (G 0) A
  | k+1,F,G,A => RegularTest (k+1) F ∧ RegularTest (k+1) G ∧ ValueMatch ε (F 0) (G 0) A ∧
      ∀ i j, q i j → JetMatch q ε k (partialD i F) (partialD j G) A

namespace JetMatch

theorem left (h : JetMatch q ε k F G A) : RegularTest k F := by cases k <;> exact h.1
theorem right (h : JetMatch q ε k F G A) : RegularTest k G := by cases k <;> exact h.2.1

theorem value (h : JetMatch q ε k F G A) : ValueMatch ε (F 0) (G 0) A := by
  cases k with
  | zero => exact h.2.2
  | succ k => exact h.2.2.1

theorem part (h : JetMatch q ε (k+1) F G A) {i : I} {j : J} (hij : q i j) :
    JetMatch q ε k (partialD i F) (partialD j G) A := h.2.2.2 i j hij

theorem lower (h : JetMatch q ε k F G A) (hn : n ≤ k) : JetMatch q ε n F G A := by
  induction n generalizing k F G with
  | zero => exact ⟨h.left.lower hn,h.right.lower hn,h.value⟩
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => exact ⟨h.left.lower hn,h.right.lower hn,h.value,
        fun _ _ hij => ih (h.part hij) (by omega)⟩

theorem weaken (h : JetMatch q ε k F G A) (he : 0 ≤ ε) (ha : A ≤ B) :
    JetMatch q ε k F G B := by
  induction k generalizing F G with
  | zero => exact ⟨h.left,h.right,h.value.weaken he ha⟩
  | succ k ih => exact ⟨h.left,h.right,h.value.weaken he ha,fun _ _ hij => ih (h.part hij)⟩

omit [Fintype J] [DecidableEq J] in
theorem add_part (h : RegularTest (k+1) F) (g : RegularTest (k+1) F') (i : I) :
    partialD i (fun x => F x + F' x) = fun x => partialD i F x + partialD i F' x := by
  funext x
  rw [partialD,((h.diff x).hasFDerivAt.add (g.diff x).hasFDerivAt).fderiv]
  rfl

omit [Fintype J] [DecidableEq J] in
theorem mul_part (h : RegularTest (k+1) F) (g : RegularTest (k+1) F') (i : I) :
    partialD i (fun x => F x * F' x) =
      fun x => F x * partialD i F' x + F' x * partialD i F x := by
  funext x
  rw [partialD,((h.diff x).hasFDerivAt.mul (g.diff x).hasFDerivAt).fderiv]
  simp only [partialD,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem add (h : JetMatch q ε k F G A) (g : JetMatch q ε k F' G' B) :
    JetMatch q ε k (fun x => F x + F' x) (fun y => G y + G' y) (A+B) := by
  induction k generalizing F F' G G' with
  | zero => exact ⟨h.left.add g.left,h.right.add g.right,h.value.add g.value⟩
  | succ k ih =>
    refine ⟨h.left.add g.left,h.right.add g.right,h.value.add g.value,fun i j hij => ?_⟩
    rw [add_part h.left g.left,add_part h.right g.right]
    exact ih (h.part hij) (g.part hij)

theorem mul (h : JetMatch q ε k F G A) (g : JetMatch q ε k F' G' B) (he : 0 ≤ ε) :
    JetMatch q ε k (fun x => F x * F' x) (fun y => G y * G' y) (2^(k+1)*A*B) := by
  induction k generalizing F F' G G' A B with
  | zero => exact ⟨h.left.mul g.left,h.right.mul g.right,by simpa using h.value.mul g.value⟩
  | succ k ih =>
    refine ⟨h.left.mul g.left,h.right.mul g.right,(h.value.mul g.value).weaken he ?_,
      fun i j hij => ?_⟩
    · have hh : (2:ℝ) ≤ 2^(k+1+1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
          (show 1 ≤ k+1+1 by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh h.value.nonneg) g.value.nonneg
    rw [mul_part h.left g.left,mul_part h.right g.right]
    refine ((ih (h.lower (Nat.le_succ _)) (g.part hij)).add
      (ih (g.lower (Nat.le_succ _)) (h.part hij))).weaken he ?_
    rw [pow_succ _ (k+1)]
    exact le_of_eq (by ring)

theorem average (h : JetMatch q ε k F G A) (m : ℕ) :
    JetMatch q ε k (ray m F) (ray m G) A := by
  have hh {k F G} (ht : JetMatch q ε k F G A) (r : ℕ) :
      ValueMatch ε (ray r F 0) (ray r G 0) A := by
    rw [ray_zero,ray_zero]
    apply ht.value.scale
    rw [abs_inv,abs_of_pos (by positivity : 0 < (r:ℝ)+1)]
    exact inv_le_one_of_one_le₀ (by simp)
  induction k generalizing F G m with
  | zero => exact ⟨h.left.average m,h.right.average m,hh h m⟩
  | succ k ih =>
    refine ⟨h.left.average m,h.right.average m,hh h m,fun i j hij => ?_⟩
    rw [h.left.ray_part,h.right.ray_part]
    exact ih (h.part hij) _

end JetMatch
end KS.Shell
