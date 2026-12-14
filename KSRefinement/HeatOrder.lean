import KSRefinement.RadialBounds

/-!
# Scalar comparison along the heat semigroup
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Real Set MeasureTheory

theorem along_mono {f g : ℝ → ℝ}
    (h : ∀ s, 0 ≤ s → HasDerivWithinAt f (g s) (Ici 0) s)
    (hg : ∀ s, 0 ≤ s → 0 ≤ g s) : MonotoneOn f (Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun _ hs => (h _ hs).continuousWithinAt)
    (fun _ hs => (h _ (interior_subset hs)).mono interior_subset)
    (fun _ hs => hg _ (interior_subset hs))

namespace Family
variable {N : ℕ} [NeZero N] {G a t r : ℝ} {hG : 0 < G}
  (B : Family N hG a) (Q : Family N hG 0) {f g : CF N}

theorem monotone (ht : 0 ≤ t) (h : ∀ U, (f U).re ≤ (g U).re) (U : Config N) :
    (B.S t f U).re ≤ (B.S t g U).re := by
  have he := B.positive ht (f := g-f) (fun V => by
    rw [ContinuousMap.sub_apply,Complex.sub_re]; exact sub_nonneg.mpr (h V)) U
  rwa [map_sub,ContinuousMap.sub_apply,Complex.sub_re,sub_nonneg] at he

theorem real_generator (hf : Graph G a f g) (U : Config N) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => (B.S s f U).re) (-(B.S t g U).re) (Ici 0) t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ (B.generator hf U ht)

theorem free_one (ht : 0 ≤ t) : Q.S t 1 = 1 := by
  have he : Graph G 0 (1 : CF N) 0 :=
    ⟨domain (one_mem 0),(electric_graph (one_mem 0) G).eq.trans (electric_const G 1)⟩
  ext U : 1
  have h (s : ℝ) (hs : s ∈ Ici (0:ℝ)) :
      HasDerivWithinAt (fun r => Q.S r 1 U) 0 (Ici 0) s := by
    simpa only [map_zero,ContinuousMap.zero_apply,neg_zero] using Q.generator he U hs
  have hh : Q.S t 1 U = Q.S 0 1 U := by
    refine (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero
      (fun _ hs => (h _ hs).differentiableWithinAt) ?_ ht left_mem_Ici
    intro s hs
    rw [(h s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ _ hs)]
    ext
    simp
  rwa [initial] at hh

theorem subsolution (ht : 0 ≤ t) (hf : Graph G a f g)
    (h : ∀ U, (g U).re ≤ r * (f U).re) (U : Config N) :
    exp (-t*r) * (f U).re ≤ (B.S t f U).re := by
  let y := fun s => (B.S s f U).re
  let z := fun s => (B.S s g U).re
  have hz (s : ℝ) (hs : 0 ≤ s) : z s ≤ r * y s := by
    have hh := B.monotone hs (f := g) (g := (r:ℂ) • f) (fun V => by
      simpa [Complex.mul_re] using h V) U
    simpa [z,y,Complex.mul_re] using hh
  have hd (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (fun w => exp (w*r)*y w)
        (exp (s*r)*r*y s + exp (s*r)*(-z s)) (Ici 0) s := by
    have hh := (((hasDerivAt_id' s).mul_const r).exp.hasDerivWithinAt).mul
      (B.real_generator hf U hs)
    simpa only [one_mul,y,z] using hh
  have hm := along_mono hd (fun s hs => by
    have hh := mul_le_mul_of_nonneg_left (hz s hs) (exp_pos (s*r)).le
    linarith only [hh])
  have he := hm left_mem_Ici ht ht
  simp only [y,initial,zero_mul,exp_zero,one_mul] at he
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  exact he

theorem action_real (ht : 0 < t) (f : CF N) (U : Config N) :
    (B.S t f U).re = ∫ V, B.k t U V * (f V).re ∂spatialHaar N := by
  rw [B.action ht]
  refine (integral_re (intCF ((B.K t).curry U * f))).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  change (B.K t (U,V) * f V).re = _
  rw [← B.real_k ht]
  simp [Complex.mul_re]

end Family
end KS.Hamiltonian.Poly
