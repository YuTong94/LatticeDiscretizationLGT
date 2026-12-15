import KSRefinement.CovariantSmoothing
import KSRefinement.CovariantEstimates
import KSRefinement.WilsonMaximum

/-!
# Smoothing of the first two covariant differences of lattice curvature
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable {U : Config N} {X Y : Section N} {A B C K L J D E F Z : ℝ}
variable (i j : Fin 2) (x : Vertex N)
open Set
variable {V : ℝ → Config N} {t a b r : ℝ} {s : Set ℝ} {P : ℝ → Section N}
variable {R : Fin 2 → Section N} {S : ℝ}
variable {u : ℝ}

def firstSource (K L : ℝ) := 28*K^3 + 38*K*L
def nextSource (K L : ℝ) := 44*L^2+244*K^2*L+268*K^4

def firstCost (K r : ℝ) := ceiling K (12*K^2) (28*K^3) / r

def secondCost (K L r : ℝ) := ceiling L (firstSource K L) (nextSource K L) / r

theorem firstCost_nn (hk : 0 ≤ K) (hr : 0 ≤ r) : 0 ≤ firstCost K r :=
  div_nonneg (zero_le_one.trans (ceiling_one hk (by positivity : 0 ≤ 12*K^2) _)) hr

theorem secondCost_nn (hk : 0 ≤ K) (hl : 0 ≤ L) (hr : 0 ≤ r) :
    0 ≤ secondCost K L r := by
  have he : 0 ≤ firstSource K L := by unfold firstSource; positivity
  exact div_nonneg (zero_le_one.trans (ceiling_one hl he _)) hr

theorem short.mono (hs : short C r) (hB : 0 ≤ B) (hBC : B ≤ C) : short B r := by
  refine ⟨hs.1,hs.2.1,le_trans (mul_le_mul_of_nonneg_right ?_ hs.1.le) hs.2.2⟩
  unfold forcingRate
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hBC 2) (by norm_num))

theorem regular_curvature (h : Motion V ((N:ℝ)^2) (Ici a) t) (hk : ‖curv (V t)‖ ≤ K) :
    RegularAt V (fun u (_ : Unit) => curv (V u)) K (12*K^2) (28*K^3) (38*K) a t () := by
  refine ⟨source (V t) (curv (V t)),source₁ (V t),h.heat,
    fun i => h.heat.plus_deriv i h,hk,bound_source hk,?_⟩
  intro L hl i
  have hh : First (V t) (curv (V t)) K L := ⟨hk,hl ()⟩
  exact hh.bound_source₁ i

theorem regular_slope (h : Motion V ((N:ℝ)^2) (Ici a) t)
    (hk : First (V t) (curv (V t)) K L) (i : Fin 2) :
    RegularAt V (fun u j => plus (V u) j (curv (V u))) L (firstSource K L)
      (nextSource K L) (46*K) a t i := by
  have hd := h.heat.plus_deriv i h
  refine ⟨source₁ (V t) i,source₂ (V t) i,hd,fun j => hd.plus_deriv j h,
    hk.slope i,hk.bound_source₁ i,?_⟩
  intro J hj j
  have hh : Second (V t) (curv (V t)) K L J := ⟨hk,fun l => ⟨hk.slope l,hj l⟩⟩
  exact hh.bound_source₂ i j

theorem Evolves.first (h : Evolves V ((N:ℝ)^2) a) (hk : 0 ≤ K)
    (hs : short (38*K) (b-a)) (hh : ∀ t ∈ Icc a b, ‖curv (V t)‖ ≤ K) :
    First (V b) (curv (V b)) K (firstCost K (b-a)) := by
  refine ⟨hh b (right_mem_Icc.mpr (sub_pos.mp hs.1).le),fun i => ?_⟩
  exact smoothing (f := fun u (_ : Unit) => curv (V u)) (V := V)
    (fun t ht _ => regular_curvature (h t ht.1) (hh t ht)) hk (by positivity) hs () i

theorem Evolves.second (h : Evolves V ((N:ℝ)^2) a) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hs : short (46*K) (b-a)) (hh : ∀ t ∈ Icc a b, First (V t) (curv (V t)) K L) :
    Second (V b) (curv (V b)) K L (secondCost K L (b-a)) := by
  have he : 0 ≤ firstSource K L := by unfold firstSource; positivity
  have hb := hh b (right_mem_Icc.mpr (sub_pos.mp hs.1).le)
  refine ⟨hb,fun i => ⟨hb.slope i,fun j => ?_⟩⟩
  exact smoothing (f := fun u i => plus (V u) i (curv (V u))) (V := V)
    (fun t ht i => regular_slope (h t ht.1) (hh t ht) i) hl he hs i j

end KS.WilsonHeat
