import KSRefinement.RealTime.Strip

/-!
# Ordered products with real times and Euclidean endpoints

The left endpoint is stored in reverse operator order. The head of an
endpoint list is the insertion closest to the remaining real-time word.
The natural number attached to it is its distance from the cut in grid
units. All subsequent distances are relative.
-/
noncomputable section
namespace KS.RealTime
open scoped InnerProductSpace
open ComplexConjugate

variable {α : Type}

structure System (α : Type) where
  H : Type
  [group : NormedAddCommGroup H]
  [hilbert : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  L : Diagonal H (ℕ × ℕ)
  Ω : H
  stationary : ∀ t, L.U t Ω = Ω
  A : α → H →L[ℂ] H
  contract : ∀ a v, ‖A a v‖ ≤ ‖v‖
  symmetric : ∀ a v w, ⟪A a v,w⟫_ℂ = ⟪v,A a w⟫_ℂ

attribute [instance] System.group System.hilbert System.complete

abbrev EndList (α : Type) := List (α × ℕ)

def Short (δ D : ℝ) (l : EndList α) := ∀ p ∈ l, (p.2:ℝ)*δ ≤ 2*D

theorem Short.cons {δ D : ℝ} {l : EndList α} (h : Short δ D l) {j : ℕ}
    (hj : (j:ℝ)*δ ≤ 2*D) (a : α) : Short δ D ((a,j)::l) := by
  rintro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact hj
  exact h p hp

inductive Word (α : Type) where
  | empty
  | one (a : α)
  | wrap (a : α) (t : ℝ) (w : Word α) (s : ℝ) (b : α)

def Word.size : Word α → ℕ
  | empty => 0
  | one _ => 1
  | wrap _ _ w _ _ => w.size + 2

def Word.within (T : ℝ) : Word α → Prop
  | empty | one _ => True
  | wrap _ t w s _ => |t| ≤ T ∧ |s| ≤ T ∧ w.within T

namespace System
variable (S : System α)

def vec (δ : ℝ) : EndList α → S.H
  | [] => S.Ω
  | (a,j)::l => S.L.move ((j*δ:ℝ):ℂ) (S.A a (vec δ l))

theorem vec_zero (δ : ℝ) (a : α) (l : EndList α) :
    S.vec δ ((a,0)::l) = S.A a (S.vec δ l) := by
  rw [vec,Nat.cast_zero,zero_mul,Complex.ofReal_zero,(S.L.zero _).eq]

def pair (δ : ℝ) (l r : EndList α) := ⟪S.vec δ l,S.vec δ r⟫_ℂ

def core : Word α → S.H →L[ℂ] S.H
  | .empty => 1
  | .one a => S.A a
  | .wrap a t w s b => S.A a * S.L.U t * core w * S.L.U s * S.A b

theorem apply_mul (A B : S.H →L[ℂ] S.H) (x : S.H) : (A * B) x = A (B x) := rfl

theorem core_le (w : Word α) (x : S.H) : ‖S.core w x‖ ≤ ‖x‖ := by
  induction w generalizing x with
  | empty => exact le_rfl
  | one a => exact S.contract a x
  | wrap a t w s b ih =>
    simp only [core,S.apply_mul]
    exact (S.contract _ _).trans ((S.L.U_le _ _).trans ((ih _).trans
      ((S.L.U_le _ _).trans (S.contract _ _))))

def mixed (δ : ℝ) (l r : EndList α) (w : Word α) :=
  ⟪S.vec δ l,S.core w (S.vec δ r)⟫_ℂ

def two (w : Word α) (x y : S.H) (z v : ℂ) :=
  ⟪S.L.move (conj z) x,S.core w (S.L.move v y)⟫_ℂ

theorem two_grid (w : Word α) (l r : EndList α) (a b : α) (δ : ℝ) (j k : ℕ) :
    S.two w (S.A a (S.vec δ l)) (S.A b (S.vec δ r)) (j*δ:ℝ) (k*δ:ℝ) =
      S.mixed δ ((a,j)::l) ((b,k)::r) w := by
  rw [two,Complex.conj_ofReal,mixed,vec,vec]

theorem two_real (w : Word α) (l r : EndList α) (a b : α) (δ t s : ℝ) :
    S.two w (S.A a (S.vec δ l)) (S.A b (S.vec δ r)) (imaginary t) (imaginary s) =
      S.mixed δ l r (.wrap a t w s b) := by
  simp only [two,conj_imaginary,mixed,core,S.apply_mul]
  change ⟪S.L.U (-t) _,_⟫_ℂ = _
  rw [S.L.U_inner,neg_neg,← S.symmetric]
  rfl

def timed (p : α × ℝ) := S.L.U (-p.2) * S.A p.1 * S.L.U p.2

def product (l : List (α × ℝ)) := (l.map S.timed).prod

def correlation (l : List (α × ℝ)) := ⟪S.Ω,S.product l S.Ω⟫_ℂ

theorem U_mul (s t : ℝ) : S.L.U s * S.L.U t = S.L.U (s+t) := by
  apply ContinuousLinearMap.ext
  exact fun x => S.L.U_add s t x

/-- The remaining insertions after time t, acted on only by consecutive
time differences. The list is read in the prescribed operator order. -/
def gapVector (t : ℝ) : List (α × ℝ) → S.H
  | [] => S.Ω
  | (a,s)::l => S.L.U (t-s) (S.A a (gapVector s l))

theorem gapVector_eq (t : ℝ) (l : List (α × ℝ)) :
    S.gapVector t l = S.L.U t (S.product l S.Ω) := by
  induction l generalizing t with
  | nil => exact (S.stationary t).symm
  | cons p l ih =>
    rw [gapVector,ih,sub_eq_add_neg]
    change _ = S.L.U t (S.L.U (-p.2) (S.A p.1 (S.L.U p.2 (S.product l S.Ω))))
    rw [S.L.U_add]

theorem correlation_gaps (a : α) (t : ℝ) (l : List (α × ℝ)) :
    S.correlation ((a,t)::l) = ⟪S.Ω,S.A a (S.gapVector t l)⟫_ℂ := by
  rw [gapVector_eq]
  change ⟪S.Ω,S.L.U (-t) (S.A a (S.L.U t (S.product l S.Ω)))⟫_ℂ = _
  rw [← S.L.U_inner,S.stationary]

end System

def InWindow (T : ℝ) (l : List (α × ℝ)) := ∀ p ∈ l, |p.2| ≤ T

/-- Decomposition independent of the system, so the same core word
works on *both* meshes. -/
theorem decompose {T : ℝ} (ht : 0 ≤ T) (l : List (α × ℝ)) (hl : InWindow T l) :
    ∃ (w : Word α) (s t : ℝ), w.size = l.length ∧ w.within (2*T) ∧
      |s| ≤ T ∧ |t| ≤ T ∧ ∀ S : System α,
      S.product l = S.L.U (-s) * S.core w * S.L.U t := by
  induction l using List.bidirectionalRec with
  | nil =>
    refine ⟨.empty,0,0,rfl,trivial,by simpa,by simpa,fun S => ?_⟩
    simp only [System.product,List.map_nil,List.prod_nil,System.core,mul_one,System.U_mul,
      neg_zero,add_zero]
    exact ContinuousLinearMap.ext fun x => (S.L.U_zero x).symm
  | singleton p =>
    have h := hl p (by simp)
    exact ⟨.one p.1,p.2,p.2,rfl,trivial,h,h,fun S => by simp [System.product,System.timed,
      System.core]⟩
  | cons_append p l q ih =>
    have hp := hl p (by simp)
    have hq := hl q (by simp)
    obtain ⟨w,s,t,he,hw,hs,ht',H⟩ := ih (fun a ha => hl a (by simp [ha]))
    refine ⟨.wrap p.1 (p.2 + -s) w (t + -q.2) q.1,p.2,q.2,?_,⟨?_,?_,hw⟩,hp,hq,fun S => ?_⟩
    · simp [Word.size,he]
    · exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
    · exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
    simp only [System.product,List.map_cons,List.map_append,List.map_nil,List.prod_cons,
      List.prod_nil,List.prod_append,mul_one]
    rw [show (l.map S.timed).prod = _ from H S]
    simp only [System.timed,System.core,← S.U_mul,mul_assoc]

theorem System.correlation_core {l : List (α × ℝ)} {S : System α} {w : Word α} {s t : ℝ}
    (h : S.product l = S.L.U (-s) * S.core w * S.L.U t) (δ : ℝ) :
    S.correlation l = S.mixed δ [] [] w := by
  rw [System.correlation,h,S.apply_mul,S.apply_mul,
    S.stationary,← S.L.U_inner s]
  simp [System.mixed,System.vec,S.stationary]

end KS.RealTime
