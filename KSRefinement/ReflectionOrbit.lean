import KSRefinement.ReflectionFactors

/-!
# Splitting a product over reflection orbits

Terms supported on both halves get square root weights. This retains
boundary plaquettes without a separate choice of orbit representatives.
-/

noncomputable section
namespace KS.RP.Factors
open Function

variable {X I : Type} [TopologicalSpace X] [Fintype I] {C : Mirror X}

theorem orbit (f : I → X → ℝ) (σ : I → I) (side : I → Prop)
    (hs : Involutive σ) (hcover : ∀ i, side i ∨ side (σ i))
    (hc : ∀ i, Continuous (f i)) (hp : ∀ i x, 0 ≤ f i x)
    (hl : ∀ i, side i → ∀ x y, C.rel x y → f i x = f i y)
    (he : ∀ i x, f i (C.θ x) = f (σ i) x) :
    Factors C (fun x => ∏ i, f i x) := by
  classical
  let p (i : I) (x : X) := if side i then (if side (σ i) then √(f i x) else f i x) else 1
  have hf (i : I) : Continuous (p i) := by
    unfold p
    by_cases hi : side i
    · by_cases hj : side (σ i)
      · simp only [ite_eq_left hi,ite_eq_left hj]; exact (hc i).sqrt
      simp only [ite_eq_left hi,ite_eq_right hj]; exact hc i
    simp only [ite_eq_right hi]; exact continuous_const
  apply pair (f := fun x => ∏ i, p i x) (continuous_finsetProd _ fun i _ => hf i)
  · intro x y hxy
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : side i
    · simp only [p,hl i hi _ _ hxy]
    simp only [p,ite_eq_right hi]
  intro x
  rw [← Equiv.prod_comp (hs.toPerm σ) (fun i => p i (C.θ x)),← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change f i x = p i x * p (σ i) (C.θ x)
  by_cases hi : side i
  · by_cases hj : side (σ i)
    · simp only [p,hi,hj,hs i,he,ite_true,Real.mul_self_sqrt (hp i x)]
    simp only [p,hi,hj,hs i,ite_false,ite_true,mul_one]
  have hj := (hcover i).resolve_left hi
  simp only [p,hi,hj,hs i,he,ite_false,ite_true,one_mul]

end KS.RP.Factors
