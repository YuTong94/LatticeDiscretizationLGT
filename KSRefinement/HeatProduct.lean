import KSRefinement.HeatStep

/-!
# Accumulated splitting error and the real integral kernel of the product

Each time step applies the free semigroup and then multiplies by
exp(-hV). Both operations are contractions in the uniform norm.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Real Set Topology Filter MeasureTheory Function
open KS.Kernel (comp power power_step continuous_power comp_action)

variable {N : ℕ} [NeZero N] {G a t s ε : ℝ} {hG : 0 < G}
  (B : Family N hG a) (P : Family N hG 0)

theorem telescope (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (h : ∀ f : CF N, ‖B.S t f - P.alternate a t f‖ ≤ ε * t * ‖f‖)
    (j : ℕ) (f : CF N) :
    ‖B.S (j*t) f - (P.alternate a t)^[j] f‖ ≤ ε * (j*t) * ‖f‖ := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul,B.semigroup (by positivity : 0 ≤ j*t) ht,
      ContinuousLinearMap.comp_apply,Function.iterate_succ_apply,← dist_eq_norm]
    apply (dist_triangle _ (B.S (j*t) (P.alternate a t f)) _).trans
    have hh := (B.dist_le (by positivity : 0 ≤ j*t) (B.S t f) (P.alternate a t f)).trans
      ((dist_eq_norm _ _).trans_le (h f))
    have h₁ := (ih (P.alternate a t f)).trans (mul_le_mul_of_nonneg_left
      (P.alternate_le a ht f) (by positivity))
    rw [← dist_eq_norm] at h₁
    linarith only [hh,h₁]

def electricStep (a t : ℝ) : SlabKernel N := fun U V => damp G a t U * P.k t U V

def product (a t : ℝ) (j : ℕ) := power (spatialHaar N) (P.electricStep a t) j

theorem step_continuous (a t : ℝ) : Continuous (uncurry (P.electricStep a t)) :=
  (show Continuous (fun p : Config N × Config N => damp G a t p.1) from
    (continuous_const.mul ((potential_cont G a).comp continuous_fst)).rexp).mul (P.continuous_k t)

theorem product_continuous (a t : ℝ) (j : ℕ) : Continuous (uncurry (P.product a t j)) := by
  letI := Projection.config_probability N
  exact continuous_power (P.step_continuous a t) _

theorem step_apply (a : ℝ) (ht : 0 < t) (f : CF N) (U : Config N) :
    P.alternate a t f U = ∫ V, (P.electricStep a t U V : ℂ) * f V ∂spatialHaar N := by
  rw [alternate_apply,P.action ht,← integral_const_mul]
  simp only [electricStep,Complex.ofReal_mul,P.real_k ht,mul_assoc]

theorem product_apply (a : ℝ) (ht : 0 < t) {j : ℕ} (hj : 0 < j) (f : CF N) (U : Config N) :
    (P.alternate a t)^[j] f U = ∫ V, (P.product a t j U V:ℂ) * f V ∂spatialHaar N := by
  letI := Projection.config_probability N
  induction j,hj using Nat.le_induction generalizing f with
  | base => exact P.step_apply a ht f U
  | succ j hj ih =>
    have hh := comp_action (μ := spatialHaar N) (P.product_continuous a t j)
      (P.step_continuous a t) (intCF f) U
    unfold product at hh
    rw [Function.iterate_succ_apply,ih,product,product,power_step hj,hh]
    simp only [P.step_apply _ ht]

theorem step_le (a : ℝ) (ht : 0 < t) (U V : Config N) :
    0 ≤ P.electricStep a t U V ∧ P.electricStep a t U V ≤ P.k t U V :=
  ⟨mul_nonneg (damp_pos _ _ _ _).le (P.nonnegative ht _ _),
    mul_le_of_le_one_left (P.nonnegative ht _ _) (damp_le hG ht.le U)⟩

theorem product_le (a : ℝ) (ht : 0 < t) {j : ℕ} (hj : 0 < j) (U V : Config N) :
    0 ≤ P.product a t j U V ∧ P.product a t j U V ≤ P.k (j*t) U V := by
  induction j,hj using Nat.le_induction generalizing U V with
  | base => simpa only [product,power,Nat.cast_one,one_mul] using P.step_le a ht U V
  | succ j hj ih =>
    rw [product,power_step hj,Nat.cast_succ,add_mul,one_mul,P.compose (by positivity : 0 < j*t) ht]
    have hi (K H : SlabKernel N) (hK : Continuous (uncurry K)) (hH : Continuous (uncurry H)) :
        Integrable (fun W => K U W * H W V) (spatialHaar N) :=
      ((hK.comp (continuous_const.prodMk continuous_id)).mul
        (hH.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    refine ⟨integral_nonneg (fun W => mul_nonneg (ih U W).1 (P.step_le a ht W V).1),?_⟩
    exact integral_mono (hi _ _ (P.product_continuous a t j) (P.step_continuous a t))
      (hi _ _ (P.continuous_k _) (P.continuous_k _)) (fun W =>
        mul_le_mul (ih U W).2 (P.step_le a ht W V).2 (P.step_le a ht W V).1
          (P.nonnegative (by positivity) _ _))

end KS.Hamiltonian.Poly.Family
