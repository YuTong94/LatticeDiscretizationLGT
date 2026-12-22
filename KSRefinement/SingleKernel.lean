import KSRefinement.ElectricRotation
import KSRefinement.LinkProbability

/-!
# A single SU(2) heat kernel from the two-link torus

Integrate out the second bond of the free one-site lattice. The result
is continuous, positive, symmetric and invariant under simultaneous
left and right translations and inversion of both arguments.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy MeasureTheory Set Function

namespace Single

def both (u v : SU2) : Config 1 := fun _ i => if i = 0 then u else v
def pick (U : Config 1) : SU2 := U 0 0

@[simp] theorem pick_both (u v : SU2) : pick (both u v) = u := by simp [pick,both]

theorem pick_cont : Continuous pick :=
  (continuous_apply _).comp (continuous_apply _)

theorem both_cont : Continuous (uncurry both) := by
  refine continuous_pi fun x => continuous_pi fun i => ?_
  by_cases hi : i = 0
  · simpa [uncurry,both,hi] using (continuous_fst : Continuous (@Prod.fst SU2 SU2))
  simpa [uncurry,both,hi] using (continuous_snd : Continuous (@Prod.snd SU2 SU2))

theorem both_mul (a b c d : SU2) : both a b * both c d = both (a*c) (b*d) := by
  funext x i
  simp only [both,Pi.mul_apply]
  split <;> rfl

theorem both_haar : MeasurePreserving (uncurry both) (linkHaar.prod linkHaar) (spatialHaar 1) := by
  apply haar_preserving _ _ both_cont
  · intro U
    refine ⟨(U 0 0,U 0 1),?_⟩
    funext x i
    rw [Subsingleton.elim x 0]
    fin_cases i <;> rfl
  exact fun x y => (both_mul x.1 x.2 y.1 y.2).symm

def unitWave (f : C(SU2,ℂ)) : CF 1 := f.comp ⟨pick,pick_cont⟩

end Single
open Single

namespace Family
variable {G t : ℝ} {hG : 0 < G} (P : Family 1 hG 0)

def single (t : ℝ) (u v : SU2) := ∫ g, P.k t (both u 1) (both v g) ∂linkHaar

theorem continuous_single (t : ℝ) : Continuous (uncurry (P.single t)) := by
  let f := fun (p : SU2 × SU2) (g : SU2) => P.k t (both p.1 1) (both p.2 g)
  have h : Continuous (uncurry f) := (P.continuous_k t).comp
    ((both_cont.comp (continuous_fst.fst.prodMk continuous_const)).prodMk
      (both_cont.comp (continuous_fst.snd.prodMk continuous_snd)))
  simpa only [uncurry,single,f,Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := linkHaar) h isCompact_univ

theorem single_pos (ht : 0 < t) (u v : SU2) : 0 < P.single t u v := by
  have h : Continuous (fun g => P.k t (both u 1) (both v g)) :=
    (P.continuous_k t).comp (continuous_const.prodMk
      (both_cont.comp (continuous_const.prodMk continuous_id)))
  let := probability_haar linkHaar
  exact h.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun g => (P.strict ht _ _).le) (x := 1)
    (P.strict ht _ _).ne'

theorem single_symm (ht : 0 < t) (u v : SU2) : P.single t u v = P.single t v u := by
  unfold single
  rw [← integral_inv_eq_self (fun g => P.k t (both v 1) (both u g)) linkHaar]
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  have h := P.free_right ht (both 1 g⁻¹) (both v g) (both u 1)
  rw [P.symmetric ht (both v g)] at h
  simpa only [both_mul,mul_one,one_mul,mul_inv_cancel] using h.symm

theorem single_rotate (ht : 0 < t) (l r u v : SU2) :
    P.single t (l*u*r) (l*v*r) = P.single t u v := by
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  simpa only [both_mul,mul_one,one_mul] using
    P.free_rotate ht (both l 1) (both r 1) (both u 1) (both v g)

theorem single_inv (ht : 0 < t) (u v : SU2) :
    P.single t u⁻¹ v⁻¹ = P.single t u v := by
  rw [P.single_symm ht u v]
  simpa only [inv_mul_cancel,mul_inv_cancel,one_mul,mul_one,mul_assoc] using
    P.single_rotate ht u⁻¹ v⁻¹ v u

theorem single_action (ht : 0 < t) (u : SU2) (f : C(SU2,ℂ)) :
    P.S t (unitWave f) (both u 1) = ∫ v, (P.single t u v : ℂ) * f v ∂linkHaar := by
  let g := fun U => P.K t (both u 1,U) * unitWave f U
  have hc : Continuous g := ((P.K t).continuous.comp (continuous_const.prodMk
    continuous_id)).mul (unitWave f).continuous
  have he := integral_map (μ := linkHaar.prod linkHaar) both_haar.measurable.aemeasurable hc.aestronglyMeasurable
  rw [both_haar.map_eq,integral_prod (fun x => g (uncurry both x)) ((hc.comp both_cont).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))] at he
  rw [P.action ht]
  refine he.trans (integral_congr_ae (ae_of_all _ fun v => ?_))
  change (∫ w, P.K t (both u 1,both v w) * f (pick (both v w)) ∂linkHaar) =
    (P.single t u v : ℂ) * f v
  simp only [single,pick_both,integral_mul_const,← integral_complex_ofReal,P.real_k ht]

end Family
end KS.Hamiltonian.Poly
