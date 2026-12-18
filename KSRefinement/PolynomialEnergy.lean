import KSRefinement.WordRank
import KSRefinement.FlowTransfer

/-!
# The four-link plaquette as a polynomial

Neither independence of the four links nor a minimum lattice size is
needed for this degree estimate. A reversed link contributes one degree
because quaternion conjugation is real linear.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy FlowTransfer

variable {N : ℕ}

structure Transport (d : ℕ) (F : Config N → SU2) : Prop where
  re : (fun U => ((F U : Q).re : ℂ)) ∈ space N d
  i : (fun U => ((F U : Q).imI : ℂ)) ∈ space N d
  j : (fun U => ((F U : Q).imJ : ℂ)) ∈ space N d
  k : (fun U => ((F U : Q).imK : ℂ)) ∈ space N d

namespace Transport

theorem edge (x : Vertex N) (l : Fin 2) : Transport 1 (fun U : Config N => U x l) := by
  have h (r : Fin 4) : coord ((x,l),r) ∈ space N 1 := X_mem _
  exact ⟨(funext fun U => (coordinates (x,l) U).1) ▸ h 0,
    (funext fun U => (coordinates (x,l) U).2.1) ▸ h 1,
    (funext fun U => (coordinates (x,l) U).2.2.1) ▸ h 2,
    (funext fun U => (coordinates (x,l) U).2.2.2) ▸ h 3⟩

variable {F G : Config N → SU2} {d k : ℕ}

theorem inv (h : Transport d F) : Transport d (fun U => (F U)⁻¹) := by
  have he (U : Config N) : ((F U)⁻¹ : SU2).val = star (F U).val := rfl
  constructor <;> simp only [he,Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,
    Quaternion.imK_star,Complex.ofReal_neg]
  · exact h.re
  · exact (space N d).neg_mem h.i
  · exact (space N d).neg_mem h.j
  · exact (space N d).neg_mem h.k

theorem mul (a : Transport d F) (b : Transport k G) : Transport (d+k) (fun U => F U * G U) := by
  have he (U : Config N) : (F U * G U).val = (F U).val * (G U).val := rfl
  let add := @Submodule.add_mem ℂ (Wave N) _ _ _ (space N (d+k))
  let sub := @Submodule.sub_mem ℂ (Wave N) _ _ _ (space N (d+k))
  constructor <;> simp only [he,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,
    Quaternion.imK_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
  · exact sub (sub (sub (mul_mem a.re b.re) (mul_mem a.i b.i)) (mul_mem a.j b.j))
      (mul_mem a.k b.k)
  · exact sub (add (add (mul_mem a.re b.i) (mul_mem a.i b.re)) (mul_mem a.j b.k))
      (mul_mem a.k b.j)
  · exact add (add (sub (mul_mem a.re b.j) (mul_mem a.i b.k)) (mul_mem a.j b.re))
      (mul_mem a.k b.i)
  · exact add (sub (add (mul_mem a.re b.k) (mul_mem a.i b.j)) (mul_mem a.j b.i))
      (mul_mem a.k b.re)

end Transport

theorem rectangle_mem (x : Vertex N) :
    Transport 4 (fun U => holonomy U (rectangle x 1 1)) := by
  have h (y : Vertex N) (i : Fin 2) : Transport 1 (fun U => side U y i 1) := by
    simp only [side_succ _ _ _ 0, side_zero, zero_smul, add_zero, one_mul]
    exact Transport.edge _ _
  simp only [rectangle_sides, closeSides, sides]
  exact ((h _ _).mul (h _ _)).mul ((h _ _).mul (h _ _)).inv

variable [NeZero N]

theorem energy_mem : (fun U : Config N => (energy U : ℂ)) ∈ space N 4 := by
  let f := fun (x : Vertex N) (U : Config N) =>
    (1 : ℂ) - (normalizedTrace (holonomy U (rectangle x 1 1)) : ℂ)
  have hm : ∑ x, f x ∈ space N 4 :=
    (space N 4).sum_mem fun x _ => (space N 4).sub_mem (one_mem _) (rectangle_mem x).re
  convert hm using 1
  funext U
  simp [energy,f]

def potential (G a : ℝ) (U : Config N) : ℝ := 4 / (G*a^2) * energy U

theorem potential_mem (G a : ℝ) :
    (fun U : Config N => (potential G a U : ℂ)) ∈ space N 4 := by
  simp only [potential,Complex.ofReal_mul]
  exact (space N 4).smul_mem ((4 / (G*a^2) : ℝ) : ℂ) energy_mem

theorem potential_cont (G a : ℝ) : Continuous (potential (N := N) G a) :=
  by simpa using! Complex.continuous_re.comp (cont (potential_mem (N := N) G a))

theorem potential_nonneg {G a : ℝ} (hG : 0 < G) (U : Config N) : 0 ≤ potential G a U :=
  mul_nonneg (by positivity) (energy_nonneg U)

end KS.Hamiltonian.Poly
