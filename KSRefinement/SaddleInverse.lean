import KSRefinement.SaddleTest

/-!
# Inverting (G2) and recovering the gauge of the minimizing lift

For a homogeneous fine equation, test against the gradient of the
projected divergence itself. This removes the gauge penalty exactly.
-/

noncomputable section
namespace KS.Fiber
open scoped InnerProductSpace
open Real

abbrev Pair (N : ℕ) := Links N × Vector

variable {N : ℕ} {θ : Momentum} {a b : ℝ} {K : Links N →L[ℂ] Links N}

def saddle (θ : Momentum) (K : Links N →L[ℂ] Links N) : Pair N →L[ℂ] Pair N :=
  ((fixed θ K).coprod (Lstar N θ)).prod
    ((L N θ).comp (ContinuousLinearMap.fst ℂ _ _))

theorem saddle_apply (θ : Momentum) (K : Links N →L[ℂ] Links N) (p : Pair N) :
    saddle θ K p = (fixed θ K p.1 + Lstar N θ p.2,L N θ p.1) := rfl

namespace Quadratic
variable (q : Quadratic θ a b K) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)

include q hN hθ

theorem kernel {x : Links N} {z : Vector} (h : fixed θ K x + Lstar N θ z = 0)
    (hl : L N θ x = 0) : x = 0 ∧ z = 0 := by
  have hs := q.saddle_bound hN hθ x z
  rw [h,hl,norm_zero,norm_zero,add_zero,mul_zero] at hs
  have ht := (add_le_add_right (le_H1 θ x) ‖z‖).trans hs
  constructor
  · exact norm_eq_zero.mp (by linarith only [ht,norm_nonneg x,norm_nonneg z])
  exact norm_eq_zero.mp (by linarith only [ht,norm_nonneg x,norm_nonneg z])

theorem injective : Function.Injective (saddle θ K) := by
  intro p p' h
  have ht : saddle θ K (p-p') = 0 := by rw [map_sub,h,sub_self]
  have hh := q.kernel hN hθ (x := (p-p').1) (z := (p-p').2)
    (congrArg Prod.fst ht) (congrArg Prod.snd ht)
  exact sub_eq_zero.mp (Prod.ext hh.1 hh.2)

theorem bijective : Function.Bijective (saddle θ K) :=
  ⟨q.injective hN hθ,(LinearMap.injective_iff_surjective
    (f := (saddle θ K).toLinearMap)).mp (q.injective hN hθ)⟩

def system : Pair N ≃L[ℂ] Pair N :=
  (LinearEquiv.ofBijective (saddle θ K).toLinearMap (q.bijective hN hθ)).toContinuousLinearEquiv

def inverse : Pair N →L[ℂ] Pair N := (q.system hN hθ).symm.toContinuousLinearMap

theorem solve (p : Pair N) : saddle θ K (q.inverse hN hθ p) = p :=
  (q.system hN hθ).apply_symm_apply _

theorem unique (p : Pair N) : q.inverse hN hθ (saddle θ K p) = p :=
  (q.system hN hθ).symm_apply_apply _

theorem inverse_bound (p : Pair N) :
    H1 θ (q.inverse hN hθ p).1 + ‖(q.inverse hN hθ p).2‖ ≤ saddleCost a b * (‖p.1‖ + ‖p.2‖) := by
  have h := q.solve hN hθ p
  have ht := q.saddle_bound hN hθ (q.inverse hN hθ p).1 (q.inverse hN hθ p).2
  rw [saddle_apply,Prod.mk.injEq] at h
  rwa [h.1,h.2] at ht

theorem projected_zero {x : Links N} {z : Vector} (h : fixed θ K x + Lstar N θ z = 0) :
    P N θ (divergence N θ x) = 0 := by
  let v := P N θ (divergence N θ x)
  have hv : M N θ v = 0 := P_ker hN hθ _
  have h₁ := congrArg (fun y => ⟪grad N θ v,y⟫_ℂ) h
  change ⟪grad N θ v,(K x + grad N θ v) + Lstar N θ z⟫_ℂ = ⟪grad N θ v,0⟫_ℂ at h₁
  rw [inner_zero_right,inner_add_right,inner_add_right,← q.symm,q.gradient,
    inner_zero_left,zero_add,← link_adjoint,commute hN,hv,map_zero,inner_zero_left,add_zero] at h₁
  have hg := inner_self_eq_zero.mp h₁
  have hz : ⟪v,v⟫_ℂ = 0 := by
    change ⟪v,P N θ (divergence N θ x)⟫_ℂ = 0
    rw [P_orthogonal hv,← angular,hg,inner_zero_left]
  exact inner_self_eq_zero.mp hz

/-- The first component of the inverse at (0,B) is the Gaussian lift. -/
def lift : Vector →L[ℂ] Links N :=
  (ContinuousLinearMap.fst ℂ _ _).comp
    ((q.inverse hN hθ).comp (ContinuousLinearMap.inr ℂ _ _))

def multiplier : Vector →L[ℂ] Vector :=
  (ContinuousLinearMap.snd ℂ _ _).comp
    ((q.inverse hN hθ).comp (ContinuousLinearMap.inr ℂ _ _))

theorem constraints (B : Vector) :
    K (q.lift hN hθ B) + Lstar N θ (q.multiplier hN hθ B) = 0 ∧
    L N θ (q.lift hN hθ B) = B ∧ P N θ (divergence N θ (q.lift hN hθ B)) = 0 := by
  have h := q.solve hN hθ (0,B)
  have he : fixed θ K (q.lift hN hθ B) + Lstar N θ (q.multiplier hN hθ B) = 0 :=
    congrArg Prod.fst h
  have hz := q.projected_zero hN hθ he
  rw [fixed_apply,hz,map_zero,add_zero] at he
  exact ⟨he,congrArg Prod.snd h,hz⟩

theorem lift_bound (B : Vector) :
    H1 θ (q.lift hN hθ B) + ‖q.multiplier hN hθ B‖ ≤ saddleCost a b * ‖B‖ := by
  have h := q.inverse_bound hN hθ (0,B)
  simp only [norm_zero,zero_add] at h
  exact h

end Quadratic
end KS.Fiber
