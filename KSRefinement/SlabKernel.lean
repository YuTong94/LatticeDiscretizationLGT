import KSRefinement.ContourDecay
import KSRefinement.ShiftedRows

/-!
# Gaussian interpolation kernels on the universal cover

Use positive characters in the Fourier integral. A source at y then
contributes the factor exp(-i θ · y). The entries are real by reflection.
-/

noncomputable section
namespace KS.Brillouin
open Fiber Strip Real Cover
open scoped ComplexConjugate

variable {N : ℕ} {θ : Momentum} {c R : ℝ} {F G : Point → ℂ}

theorem coeff_sub (hf : Regular R F) (hg : Regular R G) (n : Site) :
    coeff (fun z => F z - G z) n = coeff F n - coeff G n := by
  simp only [coeff,mul_sub]
  exact avg_sub ((character_regular hf.pos n).mul hf).continuous
    ((character_regular hg.pos n).mul hg).continuous

theorem coeff_mul (a : ℂ) (F : Point → ℂ) (n : Site) :
    coeff (fun z => a * F z) n = a * coeff F n := by
  rw [coeff,coeff,← avg_const_mul]
  exact congrArg avg (funext fun _ => mul_left_comm _ _ _)

theorem coeff_translate (F : Point → ℂ) (k n : Site) :
    coeff (fun z => character z k * F z) n = coeff F (n+k) := by
  simp only [coeff,character_add,mul_assoc]

theorem char_reflect (θ : Momentum) (n : Site) :
    character (center (-θ)) n = conj (character (center θ) n) := by
  simp only [character,center,Pi.neg_apply,map_prod,map_zpow₀,← Complex.exp_conj,
    map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,mul_neg,neg_mul]

theorem coeff_real (h : ∀ θ, F (center (-θ)) = conj (F (center θ))) (n : Site) :
    ((coeff F n).re:ℂ) = coeff F n := by
  apply Complex.conj_eq_iff_re.mp
  rw [coeff,← avg_conj]
  have hh := avg_neg (fun θ => character (center θ) n * F (center θ))
  simpa only [char_reflect,h,map_mul] using hh

theorem slope_coeff (hc : 0 < c) (hN : 0 < N) (x : Site) (i j : Dir) (v : Vector) (n : Site) :
    coeff (slope N c x i j v) n = (N:ℂ) *
      (coeff (reconstruct N c (step x j) i v) n - coeff (reconstruct N c x i v) n) := by
  unfold Strip.slope
  rw [coeff_mul,coeff_sub (reconstruct_regular hc hN _ _ _) (reconstruct_regular hc hN _ _ _)]

end KS.Brillouin

namespace KS.Slab
open Fiber Strip Brillouin Cover Real

variable {N : ℕ} {c α : ℝ}

def physical (N : ℕ) (c : ℝ) (a b : Edge) :=
  (coeff (reconstruct N c a.1 a.2 (axis b.2)) (-b.1)).re

def angles (N : ℕ) (c : ℝ) (a b : Edge) := physical N c a b / N

def increment (N : ℕ) (c : ℝ) (a : Edge) (j : Dir) (b : Edge) :=
  (N:ℝ) * (physical N c (step a.1 j,a.2) b - physical N c a b)

theorem physical_eq (hN : 0 < N) (c : ℝ) (x : Site) (i : Dir) (b : Edge) :
    (physical N c (x,i) b:ℂ) = coeff (reconstruct N c x i (axis b.2)) (-b.1) :=
  coeff_real (reconstruct_reflect hN c x i b.2) _

theorem increment_eq (hc : 0 < c) (hN : 0 < N) (x : Site) (i j : Dir) (b : Edge) :
    (increment N c (x,i) j b:ℂ) = coeff (slope N c x i j (axis b.2)) (-b.1) := by
  simp only [increment,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sub,
    physical_eq hN,slope_coeff hc hN]

theorem physical_translate (hN : 0 < N) (c : ℝ) (x y : Site) (i : Dir) (b : Edge) :
    (physical N c (x + N • y,i) b:ℂ) = coeff (reconstruct N c x i (axis b.2)) (-b.1+y) := by
  rw [physical_eq hN,← coeff_translate]
  exact congrArg (fun F => Brillouin.coeff F _) (funext (Strip.translate hN c x y i (axis b.2)))

theorem increment_translate (hc : 0 < c) (hN : 0 < N) (x y : Site) (i j : Dir) (b : Edge) :
    (increment N c (x + N • y,i) j b:ℂ) = coeff (slope N c x i j (axis b.2)) (-b.1+y) := by
  rw [increment_eq hc hN,← coeff_translate]
  exact congrArg (fun F => Brillouin.coeff F _) (funext (slope_translate hN c x y i j (axis b.2)))

theorem covariant (hN : 0 < N) (c : ℝ) : Covariant N (angles N c) := by
  rintro y ⟨x,i⟩ ⟨w,j⟩
  rw [shift_apply,shift_apply,add_comm (N • y),angles,angles]
  apply congrArg (· / (N:ℝ))
  apply Complex.ofReal_injective
  rw [physical_translate hN,physical_eq hN]
  simp only [neg_add_rev,add_assoc,neg_add_cancel,add_zero]

end KS.Slab
