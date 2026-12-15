import KSRefinement.WilsonBlocking

/-!
# Transfer of short-link and first-difference bounds to arbitrary blocks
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

omit [NeZero M] in
theorem mesh_factor (hn : N = M*m) : (m:ℝ)*mesh N = mesh M := by
  have hm : m ≠ 0 := by intro h; rw [h,mul_zero] at hn; exact NeZero.ne _ hn
  have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  unfold mesh
  rw [hn,Nat.cast_mul,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hm',one_mul]

omit [NeZero N] in
theorem along_axis {E : Type} [SeminormedAddCommGroup E] (f : Vertex N → E)
    (h : ∀ y, ‖f (y+axis i) - f y‖ ≤ A) (x : Vertex N) (n : ℕ) :
    ‖f (x+n • axis i) - f x‖ ≤ n*A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm _ A]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f (x+n • axis i)) _).trans (add_le_add (h _) ih)

omit [NeZero N] in
theorem ShortLinks.side (h : ShortLinks U A) (x : Vertex N) (i : Fin 2) (n : ℕ) :
    ‖(side U x i n : Quat)-1‖ ≤ n*(mesh N*A) := by
  induction n with
  | zero => simp [side_zero]
  | succ n ih =>
    have he := chord_mul (FlowTransfer.side U x i n) (U (x+n • axis i) i) 1 1
    rw [one_mul] at he
    rw [side_succ,Nat.cast_succ,add_mul,one_mul]
    exact he.trans (add_le_add ih (h _ _))

theorem ShortLinks.block (h : ShortLinks U A) (hn : N = M*m) :
    ShortLinks (block M m U) A := by
  intro y k
  rw [← mesh_factor hn,mul_assoc]
  exact h.side _ _ _

omit [NeZero N] in
theorem LinkSlope.side (h : LinkSlope U B) (x : Vertex N) (i j : Fin 2) (n : ℕ) :
    ‖(side U (x+axis j) i n : Quat) - side U x i n‖ ≤ n*(mesh N^2*B) := by
  induction n with
  | zero => rw [side_zero,side_zero,Nat.cast_zero,zero_mul,sub_self,norm_zero]
  | succ n ih =>
    rw [side_succ,side_succ,Nat.cast_succ,add_mul,one_mul,add_right_comm x (axis j)]
    exact (chord_mul ..).trans (add_le_add ih (h _ _ _))

theorem LinkSlope.block (h : LinkSlope U B) (hn : N = M*m) :
    LinkSlope (block M m U) B := by
  intro y k l
  rw [WilsonHeat.block,aligned_add hn,aligned_axis hn,← mesh_factor hn,mul_pow,mul_assoc,sq,mul_assoc]
  exact along_axis l (fun z => (FlowTransfer.side U z k m : Quat)) (fun z => h.side z k l m) _ m

end KS.WilsonHeat
