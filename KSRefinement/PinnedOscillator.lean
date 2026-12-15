import KSRefinement.OscillatorMoment

/-!
# Identification of the magnetic time weights

Projecting the magnetic equation onto a spatial eigenfunction gives a
pinned oscillator. The affine part of the solution contains both endpoint
values. The formulas for its two moments do not divide by the frequency.
-/
noncomputable section
namespace KS.SlabTime
open Real

variable {x a b : ℝ} {f : Curve}

theorem oscillator_identity (hx : 0 ≤ x) :
    Slab.series 1 x ^ 2 = 2 * Slab.series 2 x + x * Slab.series 2 x ^ 2 := by
  rcases hx.eq_or_lt with he|hp
  · subst x
    rw [Slab.series_rec le_rfl 1,Slab.series_rec le_rfl 2]
    norm_num [Nat.factorial]
  have h := Real.cosh_sq_sub_sinh_sq (√x)
  rw [Slab.cosh_expand,Slab.sinh_expand,mul_pow,Real.sq_sqrt hx] at h
  apply mul_left_cancel₀ hp.ne'
  linear_combination -h

def PinnedMode (x a b : ℝ) (f : Curve) :=
  f = chord a b + x • J (pin f)

theorem PinnedMode.integral (h : PinnedMode x a b f) :
    IntegralMode x a (b-a-x*mean (J f)) f := by
  have hd : constant (b-a-x*mean (J f)) =
      constant (b-a) - x • constant (mean (J f)) := rfl
  unfold IntegralMode
  refine Eq.trans h ?_
  rw [chord,hd,map_sub,map_smul,pin,map_sub,smul_sub]
  abel

theorem PinnedMode.identities (h : PinnedMode x a b f) (hx : 0 ≤ x) (ht : x < 1) :
    mean (J f) * Slab.series 1 x = a * Slab.series 2 x + (b-a) * Slab.series 3 x ∧
    mean f * Slab.series 1 x = (a+b) * Slab.series 2 x := by
  let d := b-a-x*mean (J f)
  have h₁ : mean f = a * Slab.series 1 x + d * Slab.series 2 x := by
    simpa only [endpointMoment,prim_succ,prim_zero,mean,d] using h.integral.moments hx ht 1
  have h₂ : mean (J f) = a * Slab.series 2 x + d * Slab.series 3 x := by
    simpa only [endpointMoment,prim_succ,prim_zero,mean,d] using h.integral.moments hx ht 2
  have hr : Slab.series 1 x = 1 + x * Slab.series 3 x := by
    simpa using Slab.series_rec hx 1
  have hd : d * Slab.series 1 x = b-a-x*a*Slab.series 2 x := by
    rw [hr]
    have he : d = b-a-x*mean (J f) := rfl
    linear_combination he - x * h₂
  constructor
  · rw [hr]
    have he : d = b-a-x*mean (J f) := rfl
    linear_combination h₂ + Slab.series 3 x * he
  rw [h₁]
  linear_combination a * oscillator_identity hx + Slab.series 2 x * hd

theorem rightMoment_eq (f : Curve) : rightMoment f = mean f - mean (J f) := by
  rw [rightMoment,pairing_J,mean_constant,pairing_constant,one_mul,one_mul]

theorem PinnedMode.moments (h : PinnedMode x a b f) (hx : 0 ≤ x) (ht : x < 1) :
    (mean f - rightMoment f) * Slab.series 1 x =
      a * Slab.series 2 x + (b-a) * Slab.series 3 x ∧
    rightMoment f * Slab.series 1 x =
      b * Slab.series 2 x + (a-b) * Slab.series 3 x := by
  obtain ⟨hl,hr⟩ := h.identities hx ht
  rw [rightMoment_eq,sub_sub_cancel]
  exact ⟨hl,by linear_combination hr - hl⟩

theorem pinned_magnetic {c r u a' : ℝ} {g : Curve}
    (hc : Short c) (hr : 0 ≤ r) (hr' : r ≤ 8)
    (h : PinnedMode (c^2*r) a b f) (h' : PinnedMode (c^2*r) a' a g)
    (hz : b + a' = 2*(1-u)*a) :
    c * (mean f - rightMoment f + rightMoment g) = Slab.magnetic c r u * a := by
  have hx : 0 ≤ c^2*r := by positivity
  have ht : c^2*r < 1 :=
    lt_of_le_of_lt (mul_le_mul hc.sq hr' hr (by norm_num)) (by norm_num)
  have hn : 0 < Slab.series 1 (c^2*r) := zero_lt_one.trans_le (Slab.series_one hx)
  have hl := (h.moments hx ht).1
  have hg := (h'.moments hx ht).2
  rw [Slab.magnetic,div_mul_eq_mul_div,eq_div_iff hn.ne']
  linear_combination c * hl + c * hg + c * Slab.series 3 (c^2*r) * hz

end KS.SlabTime
