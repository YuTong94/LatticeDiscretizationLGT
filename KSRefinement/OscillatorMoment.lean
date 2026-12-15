import KSRefinement.EndpointPower
import KSRefinement.OscillatorSeries

/-!
# Time moments of a slab mode

A double primitive gives a recursion for all endpoint moments. The
geometric remainder is uniform in the number of integrations. The final
series formula includes the spatially constant mode.
-/
noncomputable section
namespace KS.SlabTime
open Real Finset Filter
open scoped Topology

def prim (n : ℕ) : Curve →L[ℝ] Curve := J^n
def endpointMoment (f : Curve) (n : ℕ) := prim n f 1

@[simp] theorem prim_zero (f : Curve) : prim 0 f = f := by
  rw [prim,pow_zero]
  rfl

theorem prim_succ (n : ℕ) (f : Curve) : prim (n+1) f = J (prim n f) := by
  rw [prim,prim,pow_succ']
  rfl

theorem prim_J (n : ℕ) (f : Curve) : prim n (J f) = prim (n+1) f := by
  rw [prim,prim,pow_succ]
  rfl

theorem prim_constant (n : ℕ) (a : ℝ) (t : Time) :
    prim n (constant a) t = a * t.val^n / (n.factorial:ℝ) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [prim_succ,J_apply]
    have he : (∫ x in (0:ℝ)..t.val, extend (prim n (constant a)) x) =
        ∫ x in (0:ℝ)..t.val, (a / (n.factorial:ℝ)) * x^n := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le t.property.1]
      intro x hx
      have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans t.property.2⟩
      rw [show extend (prim n (constant a)) x = prim n (constant a) ⟨x,hx'⟩
        from extend_mem _ ⟨x,hx'⟩,ih]
      ring
    rw [he,intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega : n+1 ≠ 0),
      sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem prim_le (n : ℕ) (f : Curve) : ‖prim n f‖ ≤ ‖f‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prim_succ]
    exact (J_le _).trans ih

theorem endpointMoment_le (f : Curve) (n : ℕ) : ‖endpointMoment f n‖ ≤ ‖f‖ :=
  ((prim n f).norm_coe_le_norm 1).trans (prim_le n f)

variable {a d x : ℝ} {f : Curve}

def IntegralMode (x a d : ℝ) (f : Curve) :=
  f = constant a + J (constant d) + x • J (J f)

theorem IntegralMode.recursion (h : IntegralMode x a d f) (n : ℕ) :
    endpointMoment f n = a / (n.factorial:ℝ) + d / ((n+1).factorial:ℝ) +
      x * endpointMoment f (n+2) := by
  have he := congrArg (fun g => prim n g 1) h
  simpa only [map_add,map_smul,prim_J,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    smul_eq_mul,prim_constant,Set.Icc.coe_one,one_pow,mul_one,endpointMoment] using he

theorem IntegralMode.moments (h : IntegralMode x a d f) (hx : 0 ≤ x) (hx' : x < 1) (n : ℕ) :
    endpointMoment f n = a * Slab.series n x + d * Slab.series (n+1) x := by
  let R := fun j : ℕ => x^j * endpointMoment f (2*j+n)
  have ht : Tendsto R atTop (𝓝 0) := by
    have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one hx hx').mul_const ‖f‖
    rw [zero_mul] at hs
    refine squeeze_zero_norm (fun j => ?_) hs
    unfold R
    rw [norm_mul,Real.norm_eq_abs (x^j),abs_of_nonneg (pow_nonneg hx j)]
    exact mul_le_mul_of_nonneg_left (endpointMoment_le _ _) (pow_nonneg hx j)
  have he (j : ℕ) : a * Slab.term n x j + d * Slab.term (n+1) x j = R j - R (j+1) := by
    unfold R
    rw [h.recursion (2*j+n),show 2*(j+1)+n = 2*j+n+2 by omega,
      pow_succ,Slab.term,Slab.term,← Nat.add_assoc]
    ring
  have hs := (((Slab.summable_term hx n).hasSum.mul_left a).add
    ((Slab.summable_term hx (n+1)).hasSum.mul_left d)).tendsto_sum_nat
  simp_rw [he,sum_range_sub'] at hs
  have hr := tendsto_nhds_unique (tendsto_const_nhds (x := R 0) |>.sub ht) hs
  simpa only [R,pow_zero,mul_zero,zero_add,one_mul,sub_zero,Slab.series] using hr

end KS.SlabTime
