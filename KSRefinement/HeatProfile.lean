import KSRefinement.HeatResidual

/-!
# Short physical times and the fifth-order slab profile

The interaction price in the free-copy estimate consumes half the
Gaussian gain on the collar when the aspect is sufficiently small.
-/
noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Real MeasureTheory Function Filter Topology Finset
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {G a t s r : ℝ} {hG : 0 < G}

open Set
variable {δ A C : ℝ}

def profileCost (G C A δ : ℝ) := C + 240*A/(δ^5*G)

theorem profileCost_nonneg (hg : 0 < G) (hc : 0 ≤ C) (ha : 0 ≤ A) (hd : 0 < δ) :
    0 ≤ profileCost G C A δ := by unfold profileCost; positivity

theorem collar_rate (hg : 0 < G) (ha : 0 < a) (ht : 0 < t) (hs : s ∈ Ioo 0 t)
    (hA : 0 ≤ A) (hd : 0 < δ) (hw : 16*t^2 ≤ δ*a^2) (hτ : G*t ≤ 1) :
    C * G * (G*t)^4 + 2 * (exp ((t-s)*(16/(G*a^2))) * (A*exp (-(2*δ)/(G*s)))) ≤
      profileCost G C A δ * G * (G*t)^4 := by
  have hs' := hs.1
  have he : (t-s)*(16/(G*a^2)) ≤ δ/(G*t) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hw hg.le,show 0 ≤ s*t*G by positivity]
  have hh : -(2*δ)/(G*s) ≤ -(2*δ)/(G*t) := by
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hs.2.le hg.le)
  have hu : (t-s)*(16/(G*a^2)) + -(2*δ)/(G*s) ≤ -δ/(G*t) :=
    (add_le_add he hh).trans_eq (by ring)
  have h := (exp_le_exp.mpr hu).trans ((Microscopic.exit_tail (mul_pos hg ht) hd).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (mul_pos hg ht).le hτ
      (by decide : 4 ≤ 5)) (by positivity)))
  rw [mul_left_comm (exp _),← exp_add,← mul_assoc 2]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*A))).trans_eq ?_
  unfold profileCost
  field_simp
  ring

/-- Analytic conditions on a cutoff parametrix. They involve only its
initial concentration and pointwise differential estimates. -/
structure Approximation (G a t : ℝ) (U V : Config N) (P C A δ r : ℝ) where
  F : ℝ → CF N
  initial : StartsAt F V
  terminal : (F t U).re = P
  continuous : ContinuousOn F (Ioc 0 t)
  positive : ∀ s ∈ Ioo 0 t, ∀ W, 0 ≤ (F s W).re
  residual : ∀ s ∈ Ioo 0 t, ∃ d v : CF N, HasDerivAt F d s ∧ Graph G a (F s) v ∧
    Nonempty (LocalError U (fun W => (F s W).re) (fun W => (d W).re + (v W).re) r
      (C*G*(G*t)^4) (A * exp (-(2*δ)/(G*s))))

namespace Family
variable (B : Family N hG a) {U V : Config N} {p u : ℝ}

theorem fifth_profile (ha : 0 < a) (ht : 0 < t) (he : t = a*u)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hd : 0 < δ) (hw : 16*u^2 ≤ δ)
    (hτ : G*t ≤ 1) (hr : 2*(G*t) ≤ r)
    (H : Approximation G a t U V p C A δ r) :
    Microscopic.Profile (2*N^2) (G*a) u (profileCost G C A δ) δ (B.k t U V) p := by
  have hw' : 16*t^2 ≤ δ*a^2 := by
    rw [he,mul_pow,mul_left_comm,mul_comm δ]
    exact mul_le_mul_of_nonneg_left hw (sq_nonneg a)
  have hd' := profileCost_nonneg hG hC hA hd
  let D := profileCost G C A δ * G * (G*t)^4
  have h : exp (-(t*((Micro.edges N:ℝ)*D))) * (H.F t U).re ≤ B.k t U V ∧
      B.k t U V ≤ exp (t*((Micro.edges N:ℝ)*D)) * (H.F t U).re := by
    refine B.compare_parametrix ht H.initial H.continuous H.positive ?_
    intro s hs
    obtain ⟨d,v,hdv,hv,h⟩ := H.residual s hs
    exact ⟨d,v,_,_,_,hdv,hv,mul_nonneg hA (exp_pos _).le,
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sub_le_self t hs.1.le) hG.le) (by norm_num : (0:ℝ) ≤ 2)).trans hr,h,
      collar_rate hG ha ht hs hA hd hw' hτ⟩
  let η := profileCost G C A δ * (G*a*u)^5
  have hm : t * ((Micro.edges N:ℝ)*D) = ((2*N^2:ℕ):ℝ) * η := by
    unfold D η
    rw [Micro.edges_card,he]
    push_cast
    ring
  rw [H.terminal,hm] at h
  have hk := B.strict ht U V
  have hp : 0 < p := pos_of_mul_pos_right (hk.trans_le h.2) (exp_pos _).le
  have hz : 0 ≤ profileCost G C A δ * exp (-δ/(G*a*u)) :=
    mul_nonneg hd' (exp_pos _).le
  refine ⟨η,0,0,B.k t U V,⟨hk,hk,hp,by constructor <;> norm_num,by constructor <;> norm_num,
    ?_,(div_le_iff₀ hp).mpr h.2,?_,?_⟩,le_rfl,hz,hz⟩
  · rw [sub_zero,one_pow,mul_one,neg_mul,le_div_iff₀ hp]
    exact h.1
  · rw [sub_zero,one_pow,div_self hk.ne']
  rw [div_self hk.ne']

end Family
end KS.Hamiltonian.Poly
