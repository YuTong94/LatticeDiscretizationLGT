import KSRefinement.AxialJet

/-!
# Calculus for ordered derivatives

The frequency counts the total length in a product, even for
noncommuting values. Composing with a fixed smooth function on a compact
range changes the prefactor and frequency by constants independent of
the path.
-/

noncomputable section
namespace KS.Axial.Jet
open Cover

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {A B a b : ℝ}

theorem map {f : Links → E} (hf : Jet n f A a) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    Jet n (fun U => L (f U)) A a := by
  induction n generalizing f A with
  | zero =>
    exact fun U => (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
      (hf.bound U))
  | succ n ih =>
    refine ⟨fun U => (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
      (hf.bound U)),fun e => ?_⟩
    have hh (U : Links) := L.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hf.derivative e U)
    have he : D e (fun U => L (f U)) = fun U => L (D e f U) :=
      funext fun U => (hh U).deriv
    refine ⟨fun U => (hh U).differentiableAt,?_⟩
    rw [he]
    exact ih (hf.2 e).2

theorem apply {L : Links → E →L[ℝ] F} {f : Links → E}
    (hL : Jet n L A a) (hf : Jet n f B b) :
    Jet n (fun U => L U (f U)) (A*B) (a+b) := by
  induction n generalizing f L A B with
  | zero =>
    exact fun U => ((L U).le_opNorm _).trans
      (mul_le_mul (hL.bound U) (hf.bound U) (norm_nonneg _) hL.nonneg)
  | succ n ih =>
    refine ⟨fun U => ((L U).le_opNorm _).trans
      (mul_le_mul (hL.bound U) (hf.bound U) (norm_nonneg _) hL.nonneg),fun e => ?_⟩
    have hh (U : Links) := (hL.derivative e U).clm_apply (hf.derivative e U)
    have he : D e (fun U => L U (f U)) =
        (fun U => D e L U (f U)) + fun U => L U (D e f U) := by
      funext U
      simpa only [turn_zero,Pi.add_apply] using! (hh U).deriv
    refine ⟨fun U => (hh U).differentiableAt,?_⟩
    rw [he,show A*B*(a+b) = A*a*B + A*(B*b) by ring]
    exact (ih (hL.2 e).2 hf.order).add (ih hL.order (hf.2 e).2)

theorem mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Links → R}
    (hf : Jet n f A a) (hg : Jet n g B b) : Jet n (fun U => f U * g U) (A*B) (a+b) :=
  (hf.map (ContinuousLinearMap.mul ℝ R) (ContinuousLinearMap.opNorm_mul_le _ _)).apply hg

theorem smooth (n : ℕ) (g : E → F) (hg : ContDiff ℝ n g) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : Links → E) (a : ℝ), 0 ≤ a → Jet n f 1 a →
      (∀ U, f U ∈ K) → Jet n (fun U => g (f U)) C ((n+1:ℝ)*a) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨B,h⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
    exact ⟨max 1 B,le_max_left _ _,fun f _ _ _ hr U =>
      (h _ (hr U)).trans (le_max_right _ _)⟩
  | succ n ih =>
    obtain ⟨B,h⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
    obtain ⟨A,ha,hh⟩ := ih (fderiv ℝ g) (hg.fderiv_right (by simp))
    refine ⟨max A B,ha.trans (le_max_left _ _),fun f a h₀ hf hr =>
      ⟨fun U => (h _ (hr U)).trans (le_max_right _ _),fun e => ?_⟩⟩
    have hder (U : Links) := (hg.differentiable (by simp) (f U)).hasFDerivAt
    have hcomp (U : Links) : HasDerivAt (fun t => g (f (turn e t U)))
        (fderiv ℝ g (f U) (D e f U)) 0 := by
      have hd := hder U
      have h' : HasFDerivAt g (fderiv ℝ g (f U)) (f (turn e 0 U)) := by rwa [turn_zero]
      exact h'.comp_hasDerivAt (0:ℝ) (hf.derivative e U)
    have he : D e (fun U => g (f U)) = fun U => fderiv ℝ g (f U) (D e f U) :=
      funext fun U => (hcomp U).deriv
    refine ⟨fun U => (hcomp U).differentiableAt,?_⟩
    rw [he]
    have hv := (hh f a h₀ hf.order hr).apply (hf.2 e).2
    apply hv.mono (by positivity)
    · rw [one_mul]
      refine mul_le_mul (le_max_left _ _) (le_mul_of_one_le_left h₀ ?_) h₀
        (zero_le_one.trans (ha.trans (le_max_left _ _)))
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    push_cast
    exact le_of_eq (by ring)

end KS.Axial.Jet
