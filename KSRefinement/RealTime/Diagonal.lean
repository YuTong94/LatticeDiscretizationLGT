import KSRefinement.RealTime.Grid
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Exponential evolution in a Hilbert basis

The spectrum may be unbounded in both directions. `Acts` specifies
the graph of the exponential. We use `move` only with a proof of domain
membership. No bounded Euclidean evolution on the full space is needed.
-/
noncomputable section
namespace KS.RealTime
open Real ComplexConjugate
open scoped InnerProductSpace

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Diagonal (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  b : HilbertBasis ι ℂ E
  energy : ι → ℝ

def phase (z : ℂ) (t : ℝ) := Complex.exp (-z * t)

theorem phase_add (z w : ℂ) (t : ℝ) :
    phase (z+w) t = phase z t * phase w t := by
  rw [phase,phase,phase,neg_add,add_mul,Complex.exp_add]

theorem phase_conj (z : ℂ) (t : ℝ) : conj (phase z t) = phase (conj z) t := by
  simp [phase,← Complex.exp_conj]

theorem phase_norm (z : ℂ) (t : ℝ) : ‖phase z t‖ = exp (-z.re * t) := by
  simp [phase,Complex.norm_exp]

def imaginary (t : ℝ) := (t : ℂ) * Complex.I

@[simp] theorem imaginary_re (t : ℝ) : (imaginary t).re = 0 := by simp [imaginary]
@[simp] theorem imaginary_im (t : ℝ) : (imaginary t).im = t := by simp [imaginary]
@[simp] theorem conj_imaginary (t : ℝ) : conj (imaginary t) = imaginary (-t) := by
  simp [imaginary]

namespace Diagonal
variable (L : Diagonal E ι) {z w : ℂ} {x y v : E}

def Acts (z : ℂ) (x y : E) : Prop :=
  ∀ i, ⟪L.b i,y⟫_ℂ = phase z (L.energy i) * ⟪L.b i,x⟫_ℂ

def move (z : ℂ) (x : E) : E := by
  classical
  exact if h : ∃ y, L.Acts z x y then h.choose else 0

theorem ext (h : ∀ i, ⟪L.b i,x⟫_ℂ = ⟪L.b i,y⟫_ℂ) : x = y := by
  apply L.b.repr.injective
  apply lp.ext
  funext i
  simp only [HilbertBasis.repr_apply_apply,h]

variable {L}

theorem Acts.eq (h : L.Acts z x y) : L.move z x = y := by
  rw [move,dite_eq_left (show ∃ y, L.Acts z x y from ⟨y,h⟩)]
  exact L.ext fun i => ((show ∃ y, L.Acts z x y from ⟨y,h⟩).choose_spec i).trans (h i).symm

theorem Acts.move (h : L.Acts z x y) : L.Acts z x (L.move z x) := h.eq.symm ▸ h

theorem Acts.add (h : L.Acts z x y) (g : L.Acts w y v) : L.Acts (w+z) x v := by
  intro i
  rw [g i,h i,phase_add,mul_assoc]

theorem Acts.inner (h : L.Acts z x y) (g : L.Acts (conj z) v (L.move (conj z) v)) :
    ⟪y,v⟫_ℂ = ⟪x,L.move (conj z) v⟫_ℂ := by
  rw [← L.b.tsum_inner_mul_inner,← L.b.tsum_inner_mul_inner x]
  apply tsum_congr
  intro i
  rw [← inner_conj_symm, h i, map_mul, phase_conj, inner_conj_symm, g i]
  ring

variable (L)

theorem zero (x : E) : L.Acts 0 x x := by intro i; simp [phase]

theorem of_bound (z : ℂ) (x : E) {v : lp (fun _ : ι => ℝ) 2}
    (h : ∀ i, ‖phase z (L.energy i) * ⟪L.b i,x⟫_ℂ‖ ≤ ‖v i‖) :
    L.Acts z x (L.move z x) ∧ ‖L.move z x‖ ≤ ‖v‖ := by
  let y : lp (fun _ : ι => ℂ) 2 :=
    ⟨fun i => phase z (L.energy i) * ⟪L.b i,x⟫_ℂ, v.memℓp.mono' h⟩
  have hy : L.Acts z x (L.b.repr.symm y) := by
    intro i
    rw [← HilbertBasis.repr_apply_apply,LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [hy.eq,LinearIsometryEquiv.norm_map]
  exact ⟨hy,lp.norm_mono (by norm_num) h⟩

theorem contraction (hz : ∀ i, ‖phase z (L.energy i)‖ ≤ 1) (x : E) :
    L.Acts z x (L.move z x) ∧ ‖L.move z x‖ ≤ ‖x‖ := by
  have h := L.of_bound z x (v := (L.b.repr x).toNorm) (fun i => by
    change _ ≤ ‖‖(L.b.repr x) i‖‖
    rw [norm_mul,norm_norm,HilbertBasis.repr_apply_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) (hz i))
  rwa [lp.norm_toNorm,LinearIsometryEquiv.norm_map] at h

def op (z : ℂ) (hz : ∀ i, ‖phase z (L.energy i)‖ ≤ 1) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := L.move z
      map_add' := fun x y => L.ext fun i => by
        simp only [inner_add_right,(L.contraction hz _).1 i,mul_add]
      map_smul' := fun c x => L.ext fun i => by
        simp only [inner_smul_right,(L.contraction hz _).1 i,RingHom.id_apply]
        ring }
    1 (fun x => by rw [one_mul]; exact (L.contraction hz x).2)

theorem imag_bound (t : ℝ) (i : ι) : ‖phase (imaginary t) (L.energy i)‖ ≤ 1 := by
  simp [phase_norm]

def U (t : ℝ) := L.op (imaginary t) (L.imag_bound t)

theorem U_acts (t : ℝ) (x : E) : L.Acts (imaginary t) x (L.U t x) :=
  (L.contraction (L.imag_bound t) x).1

theorem U_basis (t : ℝ) (i : ι) :
    L.U t (L.b i) = phase (imaginary t) (L.energy i) • L.b i := by
  classical
  apply L.ext
  intro j
  rw [L.U_acts t _ j,inner_smul_right,orthonormal_iff_ite.mp L.b.orthonormal]
  by_cases h : j = i <;> simp [h]

theorem U_le (t : ℝ) (x : E) : ‖L.U t x‖ ≤ ‖x‖ :=
  (L.contraction (L.imag_bound t) x).2

theorem U_inner (t : ℝ) (x y : E) : ⟪L.U t x,y⟫_ℂ = ⟪x,L.U (-t) y⟫_ℂ := by
  have h : L.Acts (conj (imaginary t)) y (L.move (conj (imaginary t)) y) := by
    rw [conj_imaginary]; exact L.U_acts _ _
  rw [(L.U_acts t x).inner h,conj_imaginary]
  rfl

theorem U_add (t s : ℝ) (x : E) : L.U t (L.U s x) = L.U (t+s) x := by
  have h := (L.U_acts s x).add (L.U_acts t _)
  rw [show imaginary t + imaginary s = imaginary (t+s) by simp [imaginary,add_mul]] at h
  exact h.eq.symm.trans (L.U_acts _ _).eq

theorem U_zero (x : E) : L.U 0 x = x := by
  have h := L.U_acts 0 x
  rw [show imaginary 0 = 0 by simp [imaginary]] at h
  exact h.eq.symm.trans (L.zero x).eq

theorem U_norm (t : ℝ) (x : E) : ‖L.U t x‖ = ‖x‖ := by
  have h := L.U_le (-t) (L.U t x)
  rw [L.U_add,neg_add_cancel,L.U_zero] at h
  exact le_antisymm (L.U_le t x) h

theorem U_unitary [CompleteSpace E] (t : ℝ) : L.U t ∈ unitary (E →L[ℂ] E) := by
  have ha : star (L.U t) = L.U (-t) := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    exact (ContinuousLinearMap.adjoint_inner_right (L.U t) x y).trans (L.U_inner t x y)
  rw [Unitary.mem_iff,ha]
  constructor <;> apply ContinuousLinearMap.ext <;> intro x <;>
    simp [U_add,U_zero]

end Diagonal
end KS.RealTime
