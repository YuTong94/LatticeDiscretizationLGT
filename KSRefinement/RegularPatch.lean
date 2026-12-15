import KSRefinement.PatchCoordinates
import KSRefinement.SliceDensity

/-!
# Localizing a Haar pushforward around a fixed output

A continuous cutoff in the input coordinates is identically one on
all retained preimages. Its only purpose is to allow continuous
extension in the rectified variables.
-/
noncomputable section
namespace KS.Cube
open Wilson MeasureTheory Set Metric Decay
open scoped ENNReal NNReal Matrix

variable {I J : Type} [Fintype I] [Fintype J] {d e : ℝ}

def innerCut {X : Type} [Fintype X] (d : ℝ) (z : X → ℝ) :=
  max 0 (min 1 (2 - 4 * ‖z‖ / d))

theorem innerCut_nonneg {X : Type} [Fintype X] (d : ℝ) (z : X → ℝ) :
    0 ≤ innerCut d z := le_max_left ..

theorem innerCut_one {X : Type} [Fintype X] {z : X → ℝ} (hd : 0 < d) (hx : ‖z‖ ≤ d/4) :
    innerCut d z = 1 := by
  have he : 4 * ‖z‖ / d ≤ 1 := (div_le_iff₀ hd).mpr (by linarith only [hx])
  rw [innerCut,min_eq_left (by linarith only [he]),max_eq_right zero_le_one]

def inputTest (A : I → SU2) (d : ℝ) (V : (I → SU2) → ℝ) (z : I × Fin 3 → ℝ) :=
  innerCut d z * (arrayJac d z * V (linksAt A z))

theorem input_test (h : LinkBox d) (A : I → SU2) {V : (I → SU2) → ℝ}
    (hc : Continuous V) (hv : ∀ u, 0 ≤ V u) : SliceTest d (inputTest A d V) := by
  have hh : Continuous (innerCut (X := I × Fin 3) d) := by
    unfold innerCut
    fun_prop
  refine ⟨hh.mul ((arrayJac_smooth d 0).continuous.mul (hc.comp (linksAt_continuous A))),
    fun z hz => mul_nonneg (innerCut_nonneg ..) (mul_nonneg (h.array_pos hz).le (hv _)),?_⟩
  intro z hz
  have he : 2 ≤ 4 * ‖z‖ / d := (le_div_iff₀ h.pos).mpr (by linarith only [hz])
  have hu : min 1 (2 - 4 * ‖z‖ / d) ≤ 0 :=
    (min_le_right ..).trans (sub_nonpos.mpr he)
  rw [inputTest,innerCut,max_eq_left hu,zero_mul]

def pushLaw (Q : (I → SU2) → J → SU2) (V : (I → SU2) → ℝ) :=
  Measure.map Q ((RP.Cut.law I).withDensity fun u => ENNReal.ofReal (V u))

def outputTest (B : J → SU2) (e : ℝ) (E : Set (J → SU2)) :=
  (ball (0 : J × Fin 3 → ℝ) e).indicator
    (fun a => E.indicator (fun _ => (1 : ℝ≥0∞)) (linksAt B a))

structure RegularPatch (Q : (I → SU2) → J → SU2) (A : I → SU2) (B : J → SU2)
    (H : Set (I → SU2)) (O : Set (J → SU2))
    (f : (I × Fin 3 → ℝ) → J × Fin 3 → ℝ) (d e : ℝ) : Prop where
  source : LinkBox d
  target : LinkBox e
  map : Measurable Q
  domain : IsOpen O
  center : B ∈ O
  near : O ⊆ arrayPatch e B
  reach : ∀ u ∈ H, Q u ∈ O → u ∈ arrayPatch d A ∧ ‖linkLog A u‖ ≤ d/4
  read : ∀ z, ‖z‖ < d → f z = linkLog B (Q (linksAt A z))
  write : ∀ z, ‖z‖ < d → linksAt B (f z) = Q (linksAt A z)

variable {Q : (I → SU2) → J → SU2} {A : I → SU2} {B : J → SU2}
  {H : Set (I → SU2)} {O E : Set (J → SU2)} {V : (I → SU2) → ℝ}
  {f : (I × Fin 3 → ℝ) → J × Fin 3 → ℝ}

namespace RegularPatch
variable (h : RegularPatch Q A B H O f d e)
include h

theorem source_integral (hc : Continuous V) (hs : ∀ u, u ∉ H → V u = 0)
    (hm : MeasurableSet E) (he : E ⊆ O) :
    pushLaw Q V E = ∫⁻ z in ball 0 d,
      ENNReal.ofReal (inputTest A d V z) * outputTest B e E (f z) := by
  have hp := h.map hm
  rw [pushLaw,Measure.map_apply h.map hm,withDensity_apply _ hp]
  let U := (Q ⁻¹' E).indicator (fun u => ENNReal.ofReal (V u))
  have hu : Measurable U := hc.measurable.ennreal_ofReal.indicator hp
  have h0 : (∫⁻ u in Q ⁻¹' E, ENNReal.ofReal (V u) ∂RP.Cut.law I) =
      ∫⁻ u in arrayPatch d A, U u ∂RP.Cut.law I := by
    rw [← lintegral_indicator hp,← lintegral_indicator (arrayPatch_open d A).measurableSet]
    apply lintegral_congr
    intro u
    by_cases hu' : u ∈ arrayPatch d A
    · rw [indicator_of_mem hu']
    rw [indicator_of_not_mem hu']
    by_cases huQ : u ∈ Q ⁻¹' E
    · have hn : u ∉ H := fun hh => hu' (h.reach u hh (he huQ)).1
      rw [indicator_of_mem huQ,hs _ hn,ENNReal.ofReal_zero]
    rw [indicator_of_not_mem huQ]
  rw [h0,h.source.array_integral A hu]
  refine setLIntegral_congr_fun measurableSet_ball (Filter.Eventually.of_forall fun z hz => ?_)
  have hx := mem_ball_zero_iff.mp hz
  unfold U outputTest
  by_cases hq : Q (linksAt A z) ∈ E
  · have hmem : f z ∈ ball 0 e := by
      rw [h.read z hx]
      exact mem_ball_zero_iff.mpr (h.target.log_lt (h.near (he hq)))
    rw [indicator_of_mem hmem,h.write z hx,indicator_of_mem hq,mul_one,
      indicator_of_mem (show linksAt A z ∈ Q ⁻¹' E from hq),inputTest]
    by_cases hg : linksAt A z ∈ H
    · have ht := (h.reach _ hg (he hq)).2
      rw [h.source.log_linksAt A hx] at ht
      rw [innerCut_one h.source.pos ht,one_mul,ENNReal.ofReal_mul (h.source.array_pos hx).le]
    rw [hs _ hg,mul_zero,mul_zero,ENNReal.ofReal_zero,mul_zero]
  rw [indicator_of_not_mem (show linksAt A z ∉ Q ⁻¹' E from hq),mul_zero]
  by_cases hm' : f z ∈ ball 0 e
  · rw [indicator_of_mem hm',h.write z hx,indicator_of_not_mem hq,mul_zero]
  rw [indicator_of_not_mem hm',mul_zero]

end RegularPatch
end KS.Cube
