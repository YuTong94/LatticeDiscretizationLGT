import KSRefinement.ChannelTranslation

/-!
# Absolute convergence for changes of axial root

A subexponential bound is enough. In particular this includes the
linear tree circulation of any bounded input.
-/

noncomputable section
namespace KS.Cover
open Rooted Real

def Tempered (A : Field) := ∀ μ : ℝ, 0 < μ →
  ∃ M : ℝ, 0 ≤ M ∧ ∀ a, |A a| ≤ M * weight μ edgeRadius a

variable {A B : Field} {M μ : ℝ}

theorem tempered_of_bounded (ha : Slab.boundedField A) : Tempered A := by
  obtain ⟨M,hm,h⟩ := ha
  intro r hr
  exact ⟨M,hm,fun a => (h a).trans (le_mul_of_one_le_right hm (one_le_exp (by positivity)))⟩

theorem Tempered.sub (ha : Tempered A) (hb : Tempered B) : Tempered (A-B) := by
  intro r hr
  obtain ⟨M,hm,h⟩ := ha r hr
  obtain ⟨L,hl,k⟩ := hb r hr
  refine ⟨M+L,add_nonneg hm hl,fun a => ?_⟩
  rw [Pi.sub_apply,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h a) (k a))

theorem curl_of_bound (h : ∀ a, |A a| ≤ M) (f : Face) : |curl A f| ≤ 4*M := by
  rw [curl]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (h _) (h _))) (h _))) (h _)).trans_eq ?_)
  ring

theorem tree_tempered (ha : Slab.boundedField A) : Tempered (tree A) := by
  obtain ⟨M,hm,h⟩ := ha
  intro r hr
  refine ⟨2 * r⁻¹ * (4*M),by positivity,fun a => ?_⟩
  refine (tree_curl_bound (by positivity) (curl_of_bound h) a).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (size_exp hr a.1)
    zero_le_two) (by positivity : 0 ≤ 4*M)).trans_eq ?_
  unfold edgeRadius weight
  ring

def damped (μ : ℝ) (A : Field) (a : Edge) := |A a| * exp (-μ * edgeRadius a)

theorem Tempered.summable (ha : Tempered A) (hm : 0 < μ) : Summable (damped μ A) := by
  obtain ⟨C,_,h⟩ := ha _ (half_pos hm)
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (exp_pos _).le)
    (fun a => ?_) ((summable_volume (half_pos hm)).mul_left C)
  refine (mul_le_mul_of_nonneg_right (h a) (exp_pos _).le).trans_eq ?_
  rw [weight,mul_assoc,← exp_add,show μ/2 * edgeRadius a + -μ * edgeRadius a =
    -(μ/2) * edgeRadius a by ring]

theorem shifted_bounded (ha : Slab.boundedField A) (z : Site) :
    Slab.boundedField (A ∘ shift z) := by
  obtain ⟨M,hM,h⟩ := ha
  exact ⟨M,hM,fun e => h _⟩

end KS.Cover
