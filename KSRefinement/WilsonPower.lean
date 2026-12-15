import KSRefinement.WilsonShortTime

/-!
# Explicit polynomial bounds for Wilson regularity constants

The index records a sufficient natural exponent, retaining
nonnegativity throughout products and sums.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube Set
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K A B C E r t : ℝ} {n m : ℕ}

structure Power (K : ℝ) (n : ℕ) (A : ℝ) : Prop where
  scale : Scale K
  nn : 0 ≤ A
  le : A ≤ K^n

theorem Scale.power (k : Scale K) (n : ℕ) : Power K n (K^n) :=
  ⟨k,pow_nonneg k.pos.le _,le_rfl⟩

theorem Scale.base (k : Scale K) : Power K 1 K :=
  ⟨k,k.pos.le,(pow_one K).symm.le⟩

theorem Scale.constant (k : Scale K) (A : ℝ) (ha : 0 ≤ A := by norm_num)
    (ha' : A ≤ 10000 := by norm_num) : Power K 1 A :=
  ⟨k,ha,(ha'.trans k.large).trans_eq (pow_one K).symm⟩

namespace Power

theorem raise (a : Power K n A) (hn : n ≤ m := by decide) : Power K m A :=
  ⟨a.scale,a.nn,a.le.trans (pow_le_pow_right₀ a.scale.one hn)⟩

theorem mul (a : Power K n A) (b : Power K m B) : Power K (n+m) (A*B) :=
  ⟨a.scale,mul_nonneg a.nn b.nn,(mul_le_mul a.le b.le b.nn
    (a.nn.trans a.le)).trans_eq (pow_add K n m).symm⟩

theorem add (a : Power K n A) (b : Power K m B) : Power K (max n m + 1) (A+B) := by
  have k := a.scale
  have ha := (a.raise (le_max_left n m)).le
  have hb := (b.raise (le_max_right n m)).le
  refine ⟨k,add_nonneg a.nn b.nn,(add_le_add ha hb).trans ?_⟩
  rw [pow_succ,← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith only [k.large]) (pow_nonneg k.pos.le _)

theorem pow (a : Power K n A) (m : ℕ) : Power K (n*m) (A^m) :=
  ⟨a.scale,pow_nonneg a.nn _,(pow_le_pow_left₀ a.nn a.le m).trans_eq (pow_mul K n m).symm⟩

theorem div_inv (a : Power K n A) (m : ℕ) : Power K (n+m) (A/(K^m)⁻¹) := by
  rw [div_inv_eq_mul]
  exact a.mul (a.scale.power _)

theorem below (a : Power K n A) (hb : 0 ≤ B) (he : B ≤ A) : Power K n B :=
  ⟨a.scale,hb,he.trans a.le⟩

end Power
end KS.SpatialFlow.Local
