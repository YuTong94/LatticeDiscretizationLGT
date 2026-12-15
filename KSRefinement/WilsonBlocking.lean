import KSRefinement.WilsonRegularity
import KSRefinement.HeatRestriction
import KSRefinement.FlowTransfer

/-!
# Exact blocking of a spatial configuration by parallel transport
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable {U : Config N} {X Y : Section N} {A B C K L J D E F Z : ℝ}
variable (i j : Fin 2) (x : Vertex N)
open Set
variable {V : ℝ → Config N} {t a b r : ℝ} {s : Set ℝ} {P : ℝ → Section N}
variable {R : Fin 2 → Section N} {S : ℝ}
variable {u : ℝ}
open SpatialHeat
variable {D₀ D₁ : ℝ}
open FlowTransfer
variable {M m n l : ℕ} [NeZero M] {z : Vertex M}

def block (M m : ℕ) [NeZero M] (U : Config N) : Config M :=
  fun z i => side U (aligned N m z) i m

omit [NeZero N] in
theorem align_steps (hn : N = M*m) (z : Vertex M) (i : Fin 2) (l : ℕ) :
    aligned N m (z + l • axis i) = aligned N m z + (l*m) • axis i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [succ_nsmul,← add_assoc,aligned_add hn,ih,aligned_axis hn,Nat.succ_mul,add_smul,add_assoc]

omit [NeZero N] in
theorem side_add (U : Config N) (i : Fin 2) (x : Vertex N) (n m : ℕ) :
    side U x i (n+m) = side U x i n * side U (x+n • axis i) i m := by
  induction m with
  | zero => rw [add_zero,side_zero,mul_one]
  | succ m ih =>
    rw [← add_assoc,side_succ,ih,side_succ,add_smul,add_assoc,mul_assoc]

omit [NeZero N] in
theorem block_side (hn : N = M*m) (U : Config N) (z : Vertex M) (i : Fin 2) (l : ℕ) :
    side (block M m U) z i l = side U (aligned N m z) i (l*m) := by
  induction l with
  | zero => rw [zero_mul,side_zero,side_zero]
  | succ l ih =>
    rw [side_succ,ih,Nat.succ_mul,side_add,block,align_steps hn]

omit [NeZero N] in
theorem block_sides (hn : N = M*m) (U : Config N) (z : Vertex M) (w h : ℕ) :
    sides (block M m U) z w h = sides U (aligned N m z) (w*m) (h*m) := by
  unfold sides
  simp only [block_side hn,align_steps hn]

omit [NeZero N] in
theorem block_square (hn : N = M*m) (U : Config N) (z : Vertex M) :
    square (block M m U) z = (holonomy U (rectangle (aligned N m z) m m) : Quat) := by
  rw [square_holonomy,rectangle_sides,block_sides hn,one_mul,rectangle_sides]

theorem base_aligned (hn : N*2^n = N*2^l*m) (he : 2^n = 2^l*m) (r : Rectangle) :
    aligned (N*2^n) m (base N l r) = base N n r := by
  have hh := aligned_int hn (r.x*2^l:ℕ) (r.y*2^l:ℕ)
  rw [Int.mul_comm (m:ℤ),Int.mul_comm (m:ℤ)] at hh
  unfold base
  push_cast at hh
  simpa only [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using hh

theorem exact_block (U : Config (N*2^n)) (hl : l ≤ n) (r : Rectangle) :
    exactSides N n r U = exactSides N l r (block (N*2^l) (2^(n-l)) U) := by
  have he : 2^n = 2^l*2^(n-l) := by rw [← pow_add,Nat.add_sub_of_le hl]
  have hn : N*2^n = N*2^l*2^(n-l) := by rw [mul_assoc,← he]
  rw [exactSides,exactSides,block_sides hn,base_aligned hn he,
    mul_assoc r.width,mul_assoc r.height,← he]

end KS.WilsonHeat
