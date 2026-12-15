import KSRefinement.WilsonPower
import KSRefinement.WilsonConsistency

/-!
# A polynomial majorant for both covariant smoothing steps
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube Set
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K A B C E r t : ℝ} {n m : ℕ}

def bend (K : ℝ) := K^140

def smoothing (K : ℝ) := (K^300)⁻¹

def first (K : ℝ) := firstCost (bend K) (smoothing K)

def second (K : ℝ) := secondCost (bend K) (first K) (smoothing K)

def late (K : ℝ) := K^6000

namespace Power

theorem envelope {l : ℕ} (a : Power K n A) (b : Power K m B) (c : Power K l C) :
    Power K (1 + (max (max 1 (n*2) + 1) (max (1+m+n) (1+l*2) + 1) + 1))
      (WilsonHeat.ceiling A B C) := by
  have k := a.scale
  exact (k.constant 2).mul (((k.constant 1).add (a.pow 2)).add
    ((((k.constant 2).mul b).mul a).add ((k.constant 4).mul (c.pow 2))))

end Power

namespace Scale
variable (k : Scale K)
include k

theorem smoothing_short : WilsonHeat.short (46*bend K) (smoothing K) := by
  have hp := k.pos
  refine ⟨by unfold smoothing; positivity,inv_le_one_of_one_le₀ (one_le_pow₀ k.one),?_⟩
  have h := (k.constant 2).mul ((k.constant 2).add
    ((k.constant 4).mul (((k.constant 46).mul (k.power 140)).pow 2)))
  rw [smoothing,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact (h.raise (m := 300) (by decide)).le

theorem first_power : Power K 1150 (first K) := by
  have a := k.power 140
  have h := Power.envelope a ((k.constant 12).mul (a.pow 2)) ((k.constant 28).mul (a.pow 3))
  exact (h.div_inv 300).raise (by decide)

theorem second_power : Power K 4950 (second K) := by
  have a := k.power 140
  have b := k.first_power
  have h₁ := ((k.constant 28).mul (a.pow 3)).add (((k.constant 38).mul a).mul b)
  have h₂ := (((k.constant 44).mul (b.pow 2)).add (((k.constant 244).mul
    (a.pow 2)).mul b)).add ((k.constant 268).mul (a.pow 4))
  exact ((Power.envelope b h₁ h₂).div_inv 300).raise (by decide)

theorem rate_power : rateCost (bend K) (first K) (second K) ≤ late K := by
  have a := k.power 140
  have b := k.first_power
  have c := k.second_power
  have h := ((k.constant 2).mul (a.pow 2)).add ((k.constant 9).mul c)
  have g := (c.add (((k.constant 2).mul a).mul b)).add (h.add ((k.constant 2).mul c))
  exact (g.raise (m := 6000) (by decide)).le

theorem size_power (ht : 0 ≤ t) (ht' : t ≤ K) :
    Power K 1200 (spanSize (K^66) (first K) t) :=
  ((k.power 66).add (k.first_power.mul (k.base.below ht ht'))).raise (by decide)

theorem slope_power (ht : 0 ≤ t) (ht' : t ≤ K) :
    Power K 5000 (spanSlope (bend K) (first K) (second K) (K^66) (K^66) t) := by
  have h := k.size_power ht ht'
  have a := k.power 140
  have b := k.first_power
  have c := k.second_power
  have g := (c.add (((k.constant 2).mul a).mul b)).add (((k.constant 2).mul h).mul b)
  exact ((k.power 66).add (g.mul (k.base.below ht ht'))).raise (by decide)

end Scale
end KS.SpatialFlow.Local
