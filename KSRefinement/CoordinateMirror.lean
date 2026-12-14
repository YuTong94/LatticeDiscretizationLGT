import KSRefinement.BlockSupport

/-!
# Reflection of oriented paths on the covering lattice

A reversed positive edge is based at the image of its terminal point.
The sign change acts independently on all three coordinates. It does
not change the order of segments in a connector.
-/

noncomputable section
namespace KS.Binary
open Cover Axial
open Wilson (SU2)
open Block (Offset)

abbrev Signs := Fin 3 → Bool

def sign (s : Bool) (x : ℤ) := if s then -x else x

def mirror (s : Signs) (x : Site) : Site := fun i => sign (s i) (x i)

def reverse (s : Signs) (U : Links) : Links := fun e =>
  if s e.2 then (U (mirror s (step e.1 e.2),e.2))⁻¹ else U (mirror s e.1,e.2)

theorem mirror_add (s : Signs) (x y : Site) : mirror s (x+y) = mirror s x + mirror s y := by
  funext i
  simp only [mirror,sign,Pi.add_apply]
  split <;> abel

theorem mirror_smul (s : Signs) (n : ℕ) (x : Site) : mirror s (n • x) = n • mirror s x := by
  funext i
  simp only [mirror,sign,Pi.smul_apply]
  split <;> simp

theorem mirror_point (s : Signs) (a b c : ℤ) :
    mirror s (point a b c) = point (sign (s 0) a) (sign (s 1) b) (sign (s 2) c) :=
  (point_eta _).symm

@[simp] theorem mirror_involution (s : Signs) (x : Site) : mirror s (mirror s x) = x := by
  funext i
  simp only [mirror,sign]
  split <;> simp

theorem mirror_step {s : Signs} (x : Site) {i : Fin 3} (hs : s i = false) :
    mirror s (step x i) = step (mirror s x) i := by
  rw [step,step,mirror_add]
  congr 1
  funext j
  by_cases hj : j = i
  · simp [mirror,hj,hs,sign]
  simp [mirror,Pi.single_apply,hj,sign]

theorem mirror_back {s : Signs} (x : Site) {i : Fin 3} (hs : s i = true) :
    step (mirror s (step x i)) i = mirror s x := by
  rw [step,step,mirror_add,add_assoc]
  suffices mirror s (Pi.single i 1) + Pi.single i 1 = 0 by rw [this,add_zero]
  funext j
  by_cases hj : j = i
  · simp [mirror,hj,hs,sign]
  simp [mirror,Pi.single_apply,hj,sign]

@[simp] theorem reverse_involution (s : Signs) (U : Links) : reverse s (reverse s U) = U := by
  funext e
  rcases e with ⟨x,i⟩
  cases hs : s i
  · simp [reverse,hs]
  simp [reverse,hs,mirror_back x hs]

theorem reverse_translation (s : Signs) (v : Site) (U : Links) :
    reverse s (translate v U) = translate (mirror s v) (reverse s U) := by
  funext e
  rcases e with ⟨x,i⟩
  simp only [reverse,translate,shift_apply,← shift_step,mirror_add,mirror_involution]

theorem reverse_walk (s : Bool) (f : ℤ → SU2) (z : ℤ) :
    walk z (fun i => if s then (f (-(i+1)))⁻¹ else f i) = walk (sign s z) f := by
  cases s
  · rfl
  simp only [sign,if_true]
  refine Int.inductionOn' z 0 (by simp) ?_ ?_
  · intro i _ ih
    rw [walk_succ,ih,show -(i+1) = -i-1 by omega,walk_pred]
  intro i _ ih
  rw [walk_pred,ih,show -(i-1) = -i+1 by omega,walk_succ,sub_add_cancel,inv_inv]

@[simp] theorem sign_zero (b : Bool) : sign b 0 = 0 := by simp [sign]

theorem sign_next (b : Bool) (i : ℤ) :
    sign b (i+1) = if b then -(i+1) else i+1 := rfl

theorem reverse_segment (b : Bool) (f : ℤ → SU2) (z : ℤ) :
    walk z (fun i => if b then (f (sign b (i+1)))⁻¹ else f (sign b i)) = walk (sign b z) f := by
  rw [← reverse_walk]
  cases b <;> rfl

theorem reverse_path (s : Signs) (z x : Site) (U : Links) :
    Axial.path z (reverse s U) x = Axial.path (mirror s z) U (mirror s x) := by
  simp only [Axial.path,reverse,← shift_step,step0,step1,step2,mirror_add,mirror_point,sign_zero]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact reverse_segment (s 0) (fun i => U (mirror s z + point i 0 0,0)) (x 0)
  · exact reverse_segment (s 1) (fun i => U (mirror s z + point (sign (s 0) (x 0)) i 0,1)) (x 1)
  exact reverse_segment (s 2) (fun i =>
    U (mirror s z + point (sign (s 0) (x 0)) (sign (s 1) (x 1)) i,2)) (x 2)

def flip (b : Bool) : Equiv.Perm (Fin 3) := if b then Equiv.swap 0 2 else Equiv.refl _

@[simp] theorem flip_one (b : Bool) : flip b 1 = 1 := by cases b <;> decide

theorem flip_delta (b : Bool) (i : Fin 3) : sign b (delta i) = delta (flip b i) := by
  cases b <;> fin_cases i <;> decide

def perm (s : Signs) (b : Offset) : Offset :=
  (flip (s 0) b.1,flip (s 1) b.2.1,flip (s 2) b.2.2)

theorem mirror_offset (s : Signs) (b : Offset) : mirror s (offset b) = offset (perm s b) := by
  simp only [offset,mirror_point,flip_delta,perm]

theorem reverse_connector (s : Signs) (z : Site) (U : Links) (b : Offset) :
    connector (reverse s U) z b = connector U (mirror s z) (perm s b) := by
  rw [connector,reverse_path,mirror_smul,mirror_offset,connector]

theorem mirror_base (s : Signs) (z : Site) (b : Offset) :
    mirror s (base z b) = base (mirror s z) (perm s b) := by
  rw [base,mirror_add,mirror_smul,mirror_offset,base]

theorem perm_raw (s : Signs) (v : Block.Words) :
    Block.raw (fun b => v (perm s b)) = Block.raw v :=
  Block.raw_sign_changes v _ _ _ (flip_one _) (flip_one _) (flip_one _)

end KS.Binary
