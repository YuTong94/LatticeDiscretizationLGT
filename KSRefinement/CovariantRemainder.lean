import KSRefinement.CovariantSecond
import KSRefinement.CurvatureDerivative

/-!
# Quadratic forcing bounds through two covariant differences
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable {U : Config N} {X Y : Section N} {A B C K L J D E F Z : ℝ}

theorem Second.transport_twice (h : Second U (curv U) K L J) (i j : Fin 2) :
    Second U (WilsonHeat.up U i (WilsonHeat.up U j (curv U))) K (L+4*K^2) (J+12*K*L+32*K^3) :=
  ((h.up h.base j).up h.base i).mono le_rfl (le_of_eq (by ring)) (le_of_eq (by ring))

theorem Second.cross_curv (h : Second U (curv U) K L J) (i j : Fin 2) :
    Second U (cross U i j (curv U)) (2*K^2) (4*K*L+8*K^3)
      (4*K*J+4*L^2+44*K^2*L+72*K^4) := by
  have hp : Second U (curvatureAction U (curv U)) (2*K^2) (4*K*L+8*K^3)
      (4*K*J+4*L^2+44*K^2*L+72*K^4) :=
    ((h.mul (h.transport_twice 1 0) h.base.size).sub
      ((h.transport_twice 0 1).mul h h.base.size)).mono
        (le_of_eq (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring))
  have he (k : Fin 2) : Second U (cross U k k (curv U)) (2*K^2) (4*K*L+8*K^3)
      (4*K*J+4*L^2+44*K^2*L+72*K^4) := by
    rw [cross_diag]
    exact (Second.zero U).mono hp.base.nonneg hp.base.nonneg' (hp.slope 0).nonneg'
  fin_cases i <;> fin_cases j
  · exact he _
  · exact cross_xy U (curv U) ▸ hp
  · exact cross_yx U (curv U) ▸ hp.neg
  exact he _

theorem Second.fluxSum (h : Second U X K L J) (hk : First U (curv U) K L)
    (i j : Fin 2) :
    Second U ((WilsonHeat.down U i X - X) + (WilsonHeat.up U j X - X))
      (4*K) (4*L+4*K^2) (4*J+12*K*L+28*K^3) :=
  (((h.down hk i).sub h).add ((h.up hk j).sub h)).mono (le_of_eq (by ring))
    (le_of_eq (by ring)) (le_of_eq (by ring))

theorem Second.realTerm (h : Second U (curv U) K L J) (i : Fin 2) :
    Second U (line U i (curv U * star (curv U))) (4*K^2) (8*K*L+4*K^3)
      (8*K*J+8*L^2+28*K^2*L+28*K^4) := by
  have he := h.mul h.starred h.base.size
  rw [line_eq]
  exact (((he.up h.base i).sub he).add ((he.down h.base i).sub he)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring))

theorem Second.realSource (h : Second U (curv U) K L J) :
    Second U (realSource U (curv U)) (4*K^2) (8*K*L+4*K^3)
      (8*K*J+8*L^2+28*K^2*L+28*K^4) :=
  (((h.realTerm 0).add (h.realTerm 1)).smul (by norm_num : (0:ℝ) ≤ 1/2)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring))

theorem Second.source (h : Second U (curv U) K L J) :
    Second U (source U (curv U)) (12*K^2) (24*K*L+12*K^3)
      (24*K*J+24*L^2+84*K^2*L+92*K^4) :=
  ((h.realSource.add ((h.skew.fluxSum h.base 1 0).mul h h.base.size)).add
    (h.mul (h.skew.fluxSum h.base 0 1) h.base.size)).mono
      (le_of_eq (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring))

end KS.WilsonHeat
