import KSRefinement.SingleTensor

/-!
# Independence of the free link evolutions

Use a single bond law from a one-site lattice for every bond, in
every volume. Products have the right initial values and the
generator identities on all coordinate words.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Function MeasureTheory Set Single

variable {N : ℕ} [NeZero N] {G t : ℝ} {hG : 0 < G}
  (P : Family 1 hG 0) (B : Family N hG 0)

def independent (t : ℝ) : SlabKernel N := fun U V =>
  ∏ e : Link N, P.single t (U e.1 e.2) (V e.1 e.2)

attribute [local irreducible] single

theorem continuous_independent (t : ℝ) : Continuous (uncurry (P.independent (N := N) t)) := by
  unfold uncurry independent
  refine continuous_finsetProd (f := fun (e : Link N) (X : Config N × Config N) =>
    P.single t (X.1 e.1 e.2) (X.2 e.1 e.2)) Finset.univ fun e _ => ?_
  have hc : Continuous (fun X : Config N => X e.1 e.2) :=
    (continuous_apply _).comp (continuous_apply _)
  exact (P.continuous_single t).comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))

def tensorRow (U : Config N) (t : ℝ) : CF N :=
  ⟨fun V => (P.independent t U V : ℂ), Complex.continuous_ofReal.comp
    ((P.continuous_independent t).comp (continuous_const.prodMk continuous_id))⟩

def tensorFunctional (U : Config N) (t : ℝ) : CF N →L[ℂ] ℂ :=
  if t = 0 then ContinuousMap.evalCLM ℂ U else
    (avg N).comp (ContinuousLinearMap.mul ℂ (CF N) (P.tensorRow U t))

def singleValue (u : SU2) (f : C(SU2,ℂ)) (t : ℝ) := P.S t (unitWave f) (both u 1)

theorem tensor_integral (ht : 0 ≤ t) (U : Config N) (f : Link N → C(SU2,ℂ)) :
    P.tensorFunctional U t (tensor f) = ∏ e : Link N, P.singleValue (U e.1 e.2) (f e) t := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [tensorFunctional,singleValue,unitWave,tensor]
  rw [tensorFunctional,ite_eq_right ht.ne',ContinuousLinearMap.comp_apply,avg_eq]
  change (∫ V, (P.independent t U V : ℂ) * tensor f V ∂spatialHaar N) = _
  simp only [independent,tensor,ContinuousMap.coe_mk,Complex.ofReal_prod,
    ← Finset.prod_mul_distrib,singleValue,P.single_action ht]
  exact link_product_integral (fun e v => (P.single t (U e.1 e.2) v : ℂ) * f e v)

theorem tensor_replace (ht : 0 ≤ t) (U : Config N) (f : Link N → C(SU2,ℂ)) (e : Link N)
    (g : C(SU2,ℂ)) :
    P.tensorFunctional U t (tensor (update f e g)) =
      (∏ b ∈ Finset.univ.erase e, P.singleValue (U b.1 b.2) (f b) t) *
        P.singleValue (U e.1 e.2) g t := by
  rw [P.tensor_integral ht,← Finset.prod_erase_mul _ _ (Finset.mem_univ e),update_self]
  congr 1
  exact Finset.prod_congr rfl fun b hb => by rw [update_of_ne (Finset.mem_erase.mp hb).1]

theorem tensor_moments (U : Config N) : ElectricMoments G (P.tensorFunctional U) := by
  intro w t ht
  obtain ⟨f,hf,hw⟩ := tensor_word w
  have he : energyCF G w = ∑ e, tensor (update f e ((hf e).generator G)) := by
    apply DFunLike.coe_injective
    change electric G (wordCF w) = _
    rw [hw,tensor_energy G f hf]
  have hd := HasDerivWithinAt.fun_finsetProd (u := Finset.univ)
    (f := fun e : Link N => P.singleValue (U e.1 e.2) (f e))
    (f' := fun e => -P.singleValue (U e.1 e.2) ((hf e).generator G) t)
    (fun e _ => P.generator ((hf e).graph G) (both _ 1) ht)
  rw [hw,he,map_sum]
  apply (hd.congr (fun s hs => P.tensor_integral hs U f) (P.tensor_integral ht U f)).congr_deriv
  simp only [smul_eq_mul,mul_neg,Finset.sum_neg_distrib,P.tensor_replace ht]

theorem independent_action (ht : 0 ≤ t) (U : Config N) :
    P.tensorFunctional U t = B.functional U t := by
  apply (P.tensor_moments U).unique (B.moments U) _ ht
  ext g : 1
  simp [tensorFunctional,functional]

theorem free_product (ht : 0 < t) (U V : Config N) :
    B.k t U V = ∏ e : Link N, P.single t (U e.1 e.2) (V e.1 e.2) := by
  have he : (B.K t).curry U = P.tensorRow U t := by
    apply row_ext
    intro f
    have h := DFunLike.congr_fun (P.independent_action B ht.le U) f
    rw [tensorFunctional,ite_eq_right ht.ne',functional,B.at_pos ht] at h
    exact h.symm
  apply Complex.ofReal_injective
  rw [B.real_k ht]
  exact DFunLike.congr_fun he V

end KS.Hamiltonian.Poly.Family
