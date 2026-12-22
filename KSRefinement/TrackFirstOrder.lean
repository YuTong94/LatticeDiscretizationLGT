import KSRefinement.TrackLinear

/-!
# First variations in the quaternion algebra

At the identity a skew variation of an inverse has the opposite
sign. The projected staple has first variation equal to that of the
three-link words minus twice the central variation.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

variable {p : Data N} {e : Link N} {j : Fin 3} {n : ℕ}
  {F K : Data N → ℝ}
open Hamiltonian

structure LinearAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x v : E) : Prop where
  value : f 0 = x
  rate : HasDerivAt f v 0

namespace LinearAt

section
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {f h : ℝ → E} {x v y w : E}

theorem map (hf : LinearAt f x v) (L : E →L[ℝ] D) :
    LinearAt (fun t => L (f t)) (L x) (L v) :=
  ⟨congrArg L hf.value,L.hasFDerivAt.comp_hasDerivAt _ hf.rate⟩

theorem add (hf : LinearAt f x v) (hh : LinearAt h y w) :
    LinearAt (fun t => f t+h t) (x+y) (v+w) :=
  ⟨congrArg₂ (· + ·) hf.value hh.value,hf.rate.add hh.rate⟩

theorem sub (hf : LinearAt f x v) (hh : LinearAt h y w) :
    LinearAt (fun t => f t-h t) (x-y) (v-w) :=
  ⟨congrArg₂ (· - ·) hf.value hh.value,hf.rate.sub hh.rate⟩

theorem scale (hf : LinearAt f x v) (a : ℝ) :
    LinearAt (fun t => a • f t) (a • x) (a • v) :=
  ⟨congrArg (a • ·) hf.value,hf.rate.const_smul a⟩

theorem line (v : E) : LinearAt (fun t : ℝ => t • v) 0 v :=
  ⟨zero_smul _ _,by simpa using (hasDerivAt_id' (0:ℝ)).smul_const v⟩

end

variable {D : Type} [NormedRing D] [NormedAlgebra ℝ D]
  {u v : ℝ → D} {a b x y : D}

theorem mul (hu : LinearAt u a x) (hv : LinearAt v b y) :
    LinearAt (fun t => u t * v t) (a*b) (x*b + a*y) :=
  ⟨congrArg₂ (· * ·) hu.value hv.value,by simpa only [hu.value,hv.value] using! hu.rate.mul hv.rate⟩

theorem mul_one (hu : LinearAt u 1 x) (hv : LinearAt v 1 y) :
    LinearAt (fun t => u t * v t) 1 (x+y) := by
  simpa only [_root_.mul_one,one_mul] using hu.mul hv

theorem adj {u : ℝ → Track Quat} {a x : Track Quat} (hu : LinearAt u a x) :
    LinearAt (fun t => star (u t)) (star a) (star x) := hu.map starCurve

private theorem star_one_track : star (1 : Track Quat) = 1 := by ext t : 1; simp

theorem adj_one {u : ℝ → Track Quat} {x : Track Quat} (hu : LinearAt u 1 x)
    (hx : star x = -x) : LinearAt (fun t => star (u t)) 1 (-x) := by
  simpa only [star_one_track,hx] using hu.adj

end LinearAt

def linearStaple (Q : Motion N) (e : Link N) :=
  Q (up₁ e) + Q (up₂ e) - Q (up₃ e) + (-Q (low₁ e) + Q (low₂ e) + Q (low₃ e))

def linearCurl (Q : Motion N) (x : Vertex N) :=
  Q (x,0) + Q (x+axis 0,1) - (Q (x,1) + Q (x+axis 1,0))

def linearForce (Q : Motion N) (e : Link N) := Q e + Q e - linearStaple Q e

variable {q : ℝ → Motion N}

omit [NeZero N] in
theorem skew_staple (h : ∀ e, star (Q e) = -Q e) (e : Link N) :
    star (linearStaple Q e) = -linearStaple Q e := by
  simp only [linearStaple,star_add,star_sub,star_neg,h]
  abel

omit [NeZero N] in
theorem staple_rate (hq : ∀ e, LinearAt (fun t => q t e) 1 (Q e))
    (h : ∀ e, star (Q e) = -Q e) (e : Link N) :
    LinearAt (fun t => staple (q t) e) (1+1) (linearStaple Q e) := by
  have ha := ((hq (up₁ e)).mul_one (hq (up₂ e))).mul_one ((hq (up₃ e)).adj_one (h _))
  have hb := (((hq (low₁ e)).adj_one (h _)).mul_one (hq (low₂ e))).mul_one (hq (low₃ e))
  rw [linearStaple,sub_eq_add_neg]
  exact ha.add hb

omit [NeZero N] in
theorem force_rate (hq : ∀ e, LinearAt (fun t => q t e) 1 (Q e))
    (h : ∀ e, star (Q e) = -Q e) (e : Link N) :
    LinearAt (fun t => force (q t) e) 0 (-linearForce Q e) := by
  have hz := staple_rate hq h e
  have ha := (hz.mul ((hq e).adj_one (h _))).mul (hq e)
  have hb := ((hq e).mul hz.adj).mul (hq e)
  have ht := (ha.sub hb).scale (1/2)
  have h0 (t : ℝ) : t • (0 : Track Quat) = 0 := by ext u : 1; simp
  simp only [star_add,LinearAt.star_one_track,skew_staple h,mul_one,one_mul,add_mul,mul_add,
    sub_self,h0] at ht
  refine ht.rate.congr_deriv (by unfold linearForce; module) |> fun hr => ⟨ht.value,hr⟩

end KS.Microscopic.Path
