import KSRefinement.MatchConstants

/-!
# The common-time comparison (T2)

For all chosen levels with the stated separation, a single event
gives a bound for the six spatial components of every controlled
physical field. The decay exponent is 149/1000.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
open Spatial Finset
variable {d : Decay.KernelCost} {p q r : Fin R.J} {C D β : ℝ}
variable {h : Kernels hA k ρ} {E : Type} [Fintype E]
variable {u : R.Fields} {α : ℝ}

def Kernels.cutCap (h : Kernels hA k ρ) (C : ℝ) :=
  heatPrice h.cutCost*302 * ((2:ℝ)^k)^(1/2:ℝ) +
    heatPrice (h.pairHeatCost (1/2))*302 * ((2:ℝ)^k)^(1/2:ℝ) +
    errorCap S C * ((2:ℝ)^k)^(47/100:ℝ)

def Kernels.matchCap (h : Kernels hA k ρ) (D C : ℝ) :=
  h.cutCap C + retainedCost S * h.historyCap D C + h.cutCap C

theorem Kernels.matchCap_nn (h : Kernels hA k ρ) (hD : 0 ≤ D) (hC : 0 ≤ C) :
    0 ≤ h.matchCap D C := by
  have ha : 0 ≤ h.cutCap C := by
    have ha := heatPrice_pos h.cutCost
    have hb := heatPrice_pos (h.pairHeatCost (1/2))
    have he := errorCap_nn S hC
    unfold cutCap
    positivity
  have hh := add_nonneg (add_nonneg (retainedCap_nn S hD hC) h.drawLinear_nn) h.drawPair_nn
  exact add_nonneg (add_nonneg ha (mul_nonneg (retainedCost_nonneg S) hh)) ha

omit [NeZero T] in
theorem cutFactor_bound (R : Route N T n k) (h : Kernels hA k ρ) (C : ℝ) :
    R.cutFactor h R.order C ≤ h.cutCap C * R.amplitude := by
  have he (x : ℝ) :
      heatPrice x*R.order * ((2:ℝ)^k)^(1/2:ℝ) ≤
        heatPrice x*302 * ((2:ℝ)^k)^(1/2:ℝ) * R.amplitude :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left R.order_amplitude
      (heatPrice_pos x).le) (by positivity)).trans_eq (by ring)
  rw [cutFactor,Kernels.cutCap,add_mul,add_mul]
  refine add_le_add (add_le_add (he _) (he _)) ?_
  rw [residueFactor,R.amplitude_eq,errorCap]
  exact le_of_eq (by ring)

omit [NeZero T] in
theorem matchFactor_bound (R : Route N T n k) (h : Kernels hA k ρ)
    (hD : 0 ≤ D) (hC : 0 ≤ C) :
    R.matchFactor h R.order D C ≤ h.matchCap D C * R.amplitude := by
  rw [matchFactor,Kernels.matchCap,add_mul,add_mul]
  refine add_le_add (add_le_add (R.cutFactor_bound h C) ?_) (R.cutFactor_bound h C)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (R.historySize_bound h hD hC) (retainedCost_nonneg _)

theorem match_uniform_power (h : Kernels hA k ρ)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m)) (hi : i ≤ j) (hj : j ≤ R.J)
    (hy : 3*R.final ≤ level N (R.L j).i)
    (hz : Reconstruction.threshold (18*T/N) (1/2) 1 ≤ R.final)
    (hD : 0 ≤ D) (hC : 0 ≤ C) :
    WithFailure R.joint (121 * rare 1 R.final) (fun x => ∀ u : R.Fields,
      R.Controlled hA ρ D C u x → R.MatchAll i j u (h.matchCap D C * R.amplitude)) :=
  (match_all h hc hi hj hy hz D hC).imp fun _ hx _ hu =>
    (hx _ hu).weaken (R.matchFactor_bound h hD hC)

end KS.Tile.Route
