import KSRefinement.AxialCalculus

/-!
# SU(2) link letters and their inverses

A positively or negatively oriented link has unit amplitude and frequency
at most one in the ordered-derivative bound. The factor of one half in the
Lie algebra normalization is retained in the derivative formula.
-/

noncomputable section
namespace KS.Axial
open Wilson Hamiltonian Cover
open scoped Classical

theorem unit_norm (q : SU2) : ‖(q : Q)‖ = 1 := by
  have h := normSq_eq_one q
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith only [h,norm_nonneg (q : Q)]

def gen (j : Fin 3) := (1/2:ℝ) • axisQ j

theorem gen_norm (j : Fin 3) : ‖gen j‖ ≤ 1 := by
  have h := congrArg norm (axisQ_sq j)
  rw [norm_mul,norm_neg,norm_one] at h
  rw [gen,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  nlinarith only [h]

def inverse : Q →L[ℝ] Q :=
  { toFun := star
    map_add' := star_add
    map_smul' := by intro r x; simp
    cont := continuous_star }

theorem inverse_bound : ‖inverse‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  exact (norm_star q).trans_le (one_mul _).symm.le

def Word (n : ℕ) (F : Links → SU2) (a : ℝ) : Prop :=
  Jet n (fun U => (F U : Q)) 1 a

namespace Word
variable {n : ℕ} {F G : Links → SU2} {a b : ℝ}

theorem mono (hf : Word n F a) (hb : 0 ≤ b) (h : a ≤ b) : Word n F b :=
  Jet.mono hf hb le_rfl h

theorem one (n : ℕ) : Word n (fun _ => 1) 0 := by
  simpa only [norm_one] using! Jet.const (1:Q) n

theorem inv (hf : Word n F a) : Word n (fun U => (F U)⁻¹) a :=
  Jet.map hf inverse inverse_bound

theorem mul (hf : Word n F a) (hg : Word n G b) : Word n (fun U => F U * G U) (a+b) := by
  have h := Jet.mul hf hg
  rw [one_mul] at h
  exact h

theorem link_deriv (e : Edge) (u : Component) (U : Links) :
    HasDerivAt (fun t => (turn u t U e : Q))
      (if e = u.1 then gen u.2 * (U e : Q) else 0) 0 := by
  by_cases he : e = u.1
  · simp only [turn,he]
    exact (circle_deriv u.2).mul_const (U u.1 : Q)
  simp only [turn,ite_eq_right he]
  exact hasDerivAt_const _ _

theorem link (n : ℕ) (e : Edge) : Word n (fun U => U e) 1 := by
  induction n with
  | zero => exact fun U => (unit_norm (U e)).le
  | succ n ih =>
    refine ⟨fun U => (unit_norm (U e)).le,fun u =>
      ⟨fun U => (link_deriv e u U).differentiableAt,?_⟩⟩
    by_cases he : e = u.1
    · have hh : D u (fun U => (U e : Q)) = fun U => gen u.2 * (U e : Q) := by
        funext U
        exact (link_deriv e u U).deriv.trans (ite_eq_left he)
      rw [hh]
      exact ((Jet.const (gen u.2) n).mul ih).mono zero_le_one
        (mul_le_mul_of_nonneg_right (gen_norm _) zero_le_one) (zero_add _).le
    have hh : D u (fun U => (U e : Q)) = 0 :=
      funext fun U => (link_deriv e u U).deriv.trans (ite_eq_right he)
    rw [hh]
    exact (Jet.zero _ _ 1).mono zero_le_one (by norm_num) le_rfl

end Word
end KS.Axial
