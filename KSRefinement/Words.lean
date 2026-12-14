import KSRefinement.Hamiltonian
import KSRefinement.Euclidean

/-!
# Polynomial core on the link configurations

Each letter is one real-linear coordinate of a single quaternion. We keep
arbitrary directions as labels so that left and right multiplication and
the link derivatives preserve the length of every monomial. Scalars and
linear combinations are complex.
-/
noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy
open scoped RealInnerProductSpace

abbrev Q := Quaternion ℝ
abbrev Letter (N : ℕ) := Link N × Q
abbrev Word (N : ℕ) := List (Letter N)

variable {N : ℕ}

def X (l : Letter N) : Wave N := fun U => (⟪l.2,(U l.1.1 l.1.2 : Q)⟫ : ℂ)

def mon : Word N → Wave N
  | [] => 1
  | l::w => X l * mon w

def space (N d : ℕ) : Submodule ℂ (Wave N) :=
  Submodule.span ℂ {f | ∃ w : Word N, w.length ≤ d ∧ mon w = f}

theorem mon_mem {w : Word N} {d : ℕ} (hw : w.length ≤ d) : mon w ∈ space N d :=
  Submodule.subset_span ⟨w,hw,rfl⟩

theorem one_mem (d : ℕ) : (1 : Wave N) ∈ space N d :=
  mon_mem (w := []) (Nat.zero_le d)

theorem const_mem (d : ℕ) (c : ℂ) : (fun _ : Config N => c) ∈ space N d := by
  rw [show (fun _ : Config N => c) = c • (1 : Wave N) by ext; simp]
  exact (space N d).smul_mem c (one_mem d)

theorem X_mem (l : Letter N) : X l ∈ space N 1 := by
  simpa [mon] using mon_mem (w := [l]) (d := 1) (by simp)

theorem mono {d k : ℕ} (h : d ≤ k) : space N d ≤ space N k := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w,hw,rfl⟩
  exact mon_mem (hw.trans h)

@[elab_as_elim] theorem induction {d : ℕ} {p : ∀ x, x ∈ space N d → Prop}
    (word : ∀ w : Word N, ∀ h : w.length ≤ d, p (mon w) (mon_mem h))
    (zero : p 0 (space N d).zero_mem)
    (add : ∀ f g, ∀ h : f ∈ space N d, ∀ k : g ∈ space N d, p f h → p g k →
      p (f+g) ((space N d).add_mem h k))
    (smul : ∀ (a : ℂ) f, ∀ h : f ∈ space N d, p f h → p (a • f) ((space N d).smul_mem a h))
    {f : Wave N} (hf : f ∈ space N d) : p f hf := by
  induction hf using Submodule.span_induction with
  | mem f h => obtain ⟨w,hw,rfl⟩ := h; exact word w hw
  | zero => exact zero
  | add _ _ h k a b => exact add _ _ h k a b
  | smul _ _ h a => exact smul _ _ h a

theorem mon_append (w v : Word N) : mon (w++v) = mon w * mon v := by
  induction w with
  | nil => simp [mon]
  | cons l w ih => simp [mon,ih,mul_assoc]

theorem mul_mem {f g : Wave N} {d k : ℕ} (hf : f ∈ space N d) (hg : g ∈ space N k) :
    f*g ∈ space N (d+k) := by
  induction hf using induction with
  | word w hw =>
    induction hg using induction with
    | word v hv =>
      rw [← mon_append]
      exact mon_mem (by simpa using Nat.add_le_add hw hv)
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add]; exact (space _ _).add_mem a b
    | smul c _ _ a => rw [mul_smul_comm]; exact (space _ _).smul_mem c a
  | zero => simp
  | add _ _ _ _ a b => rw [add_mul]; exact (space _ _).add_mem a b
  | smul c _ _ a => rw [smul_mul_assoc]; exact (space _ _).smul_mem c a

theorem cont_X (l : Letter N) : Continuous (X l) := by
  unfold X
  exact Complex.continuous_ofReal.comp (continuous_const.inner
    (continuous_subtype_val.comp ((continuous_apply _).comp (continuous_apply _))))

theorem cont_mon (w : Word N) : Continuous (mon w) := by
  induction w with
  | nil => exact continuous_const
  | cons l w ih => exact (cont_X l).mul ih

theorem cont {f : Wave N} {d : ℕ} (hf : f ∈ space N d) : Continuous f := by
  induction hf using induction with
  | word w _ => exact cont_mon w
  | zero => exact continuous_const
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact (continuous_const (y := c)).smul a

theorem mon_real (w : Word N) : star (mon w) = mon w := by
  induction w with
  | nil => simp [mon]
  | cons l w ih =>
    have h : star (X l) = X l := by ext U; simp [X]
    rw [mon,star_mul,ih,h,mul_comm]

theorem star_mem {f : Wave N} {d : ℕ} (hf : f ∈ space N d) : star f ∈ space N d := by
  induction hf using induction with
  | word w hw => rw [mon_real]; exact mon_mem hw
  | zero => simp
  | add _ _ _ _ a b => rw [star_add]; exact (space _ _).add_mem a b
  | smul c _ _ a => rw [star_smul]; exact (space _ _).smul_mem _ a

/-- Multiplication on both sides includes ordinary Haar translation
and vertex gauge transformations. -/
def rotate (L R : Config N) (U : Config N) : Config N := L * U * R

def twisted (L R : Config N) (l : Letter N) : Letter N :=
  (l.1, star (L l.1.1 l.1.2 : Q) * l.2 * star (R l.1.1 l.1.2 : Q))

theorem re_comm (p q : Q) : (p*q).re = (q*p).re := by
  simp only [Quaternion.mul_re,mul_comm]

theorem twist_pair (a b : SU2) (v q : Q) :
    ⟪star (a : Q) * v * star (b : Q),q⟫ = ⟪v,(a : Q) * q * (b : Q)⟫ := by
  rw [Quaternion.inner_def,Quaternion.inner_def, star_mul, star_mul]
  simp only [mul_assoc]
  rw [re_comm (star _), mul_assoc, mul_assoc]

theorem X_twist (L R : Config N) (l : Letter N) :
    X (twisted L R l) = X l ∘ rotate L R := by
  funext U
  exact congrArg Complex.ofReal (twist_pair _ _ _ _)

theorem mon_twist (L R : Config N) (w : Word N) :
    mon (w.map (twisted L R)) = mon w ∘ rotate L R := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons,mon,X_twist,ih,mon]
    rfl

theorem rotate_mem {f : Wave N} {d : ℕ} (hf : f ∈ space N d) (L R : Config N) :
    f ∘ rotate L R ∈ space N d := by
  induction hf using induction with
  | word w hw => rw [← mon_twist]; exact mon_mem (by simpa using hw)
  | zero => exact (space N d).zero_mem
  | add _ _ _ _ a b => exact (space _ _).add_mem a b
  | smul c _ _ a => exact (space _ _).smul_mem c a

theorem twist_inner (a b : SU2) (v w : Q) :
    ⟪star (a : Q) * v * star (b : Q),star (a : Q) * w * star (b : Q)⟫ = ⟪v,w⟫ := by
  rw [twist_pair, ← mul_assoc (a : Q), ← mul_assoc (a : Q),
    unitary.mul_star_self_of_mem a.property, one_mul, mul_assoc,
    unitary.star_mul_self_of_mem b.property,mul_one]

end KS.Hamiltonian.Poly
