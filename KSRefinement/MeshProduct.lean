import KSRefinement.PeriodicResponse

/-!
# Periods and normalization under a product of two block sizes

With s intermediate cells and M microscopic cells per intermediate
spacing, both computations of the action use the same microscopic
torus. The product M*s is the convention of the slab kernels.
-/
noncomputable section
namespace KS.Modes
open Cover (Site Edge Field shift)
open SlabTime (micro Short extend_periodic)
open Block (block angular)

variable {N T M s : ℕ} {c : ℝ} {A F : Field}

theorem scale_periodic (h : Flat.Periodic N T F) (r : ℝ) : Flat.Periodic N T (r • F) := by
  intro x y he i
  simp only [Pi.smul_apply,h _ _ he]

theorem block_periodic (h : Flat.Periodic (N*s) (T*s) F) :
    Flat.Periodic N T (block s F) := by
  apply Flat.of_move
  intro z hz
  funext e
  have he (b : Edge) : F (shift (s • z) b) = F b :=
    congrFun (h.move_eq (Grid.project_smul hz _)) b
  simp only [Flat.move,Function.comp_apply,block,Block.sample_translate,he]

theorem block_scale (s : ℕ) (r : ℝ) (F : Field) :
    block s (r • F) = r • block s F := by
  funext e
  rw [show r • F = fun b => F b * r from funext fun b => mul_comm ..,
    Block.block_mul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem angular_units (M : ℕ) (hs : 0 < s) (c : ℝ) (A : Field) :
    (s:ℝ) • angular M s c A = block M (Slab.extend (M*s) c A) := by
  funext e
  rw [Pi.smul_apply,smul_eq_mul,angular,mul_div_cancel₀ _ (by positivity)]

theorem compose (hc : 0 < c) (hm : 0 < M) (hf : Slab.boundedField F) :
    block (M*s) (Slab.extend M c F) = block s F := by
  funext e
  rw [Nat.mul_comm M s,Binary.nested,Block.block_extend hc hm hf]

theorem mesh (N s M : ℕ) : N*s*M = N*(M*s) := by rw [Nat.mul_assoc,Nat.mul_comm s M]

theorem product_periodic (hm : 0 < M) (c : ℝ) (hf : Flat.Periodic (N*s) (T*s) F) :
    Flat.Periodic (N*(M*s)) (T*(M*s)) (Slab.extend M c F) := by
  rw [← mesh,← mesh T]
  exact extend_periodic hm c hf

theorem same_micro {P Q : ℕ} [NeZero N] [NeZero T] [NeZero P] [NeZero Q]
    (hn : N = P) (ht : T = Q) (c : ℝ) (B : Field) : micro N T c B = micro P Q c B := by
  subst P Q
  rfl

variable [NeZero N] [NeZero T] [NeZero M] [NeZero s]

theorem product_action (hc : Short c) (hf : Flat.Periodic (N*s) (T*s) F) :
    Flat.power (N*s) (T*s) M c F =
      micro (N*(M*s)) (T*(M*s)) c (Slab.extend M c F) / M := by
  rw [SlabTime.normalized hc hf,same_micro (mesh N s M) (mesh T s M)]

theorem intermediate_action (hc : Short c) (ha : Flat.Periodic N T A)
    {v : Frequency N T → Fiber.Vector} (h : CoarseExpansion v A) :
    Flat.power (N*s) (T*s) M c ((s:ℝ) • angular M s c A) =
      micro (N*(M*s)) (T*(M*s)) c (Slab.extend (M*s) c A) / M := by
  have hm := NeZero.pos M
  have hs := NeZero.pos s
  have hp := Block.angular_periodic hc.1 hm hs ha.bounded ha
  rw [product_action hc (scale_periodic hp _),angular_units M hs,h.nested hc.1 hm hs]

end KS.Modes
