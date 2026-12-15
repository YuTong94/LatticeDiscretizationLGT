import KSRefinement.ClassicalMorse
import KSRefinement.MorseFactor

/-!
# Classical Morse coordinates with radii independent of the periods
-/
noncomputable section
namespace KS.Flat
open Decay Axial Block Grid Metric Real
open scoped Classical Matrix

namespace MorseParameters

variable (d : MorseParameters)

def cost := morseCost d.G d.Q d.V
def domain := morseRadius d.a d.inverse d.cost
def image := morseImage d.domain d.inverse

theorem window : MorseWindow d.a d.inverse d.cost d.domain := by
  apply morse_window d.radius d.inverse_pos
  have hg := d.growth
  have hq := d.paired
  have hv := d.slope
  unfold cost morseCost
  positivity

theorem domain_pos : 0 < d.domain := d.window.positive

theorem image_pos : 0 < d.image := d.window.image_pos d.inverse_pos

end MorseParameters

/-- The forward determinant and energy identity are valid on the closed
ball. The inverse is smooth on the image of its interior, which contains
a fixed smaller open ball. -/
structure MorseCoordinates {I : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace I]
    (d : MorseParameters) (f : (I → ℝ) → ℝ) (x : I → ℝ) : Prop where
  injective : Set.InjOn (morseMap f x) (closedBall 0 d.domain)
  covers : ball (0:I → ℝ) d.image ⊆ morseMap f x '' ball 0 d.domain
  smooth : ∀ v, ‖v‖ ≤ d.domain → ∀ n : ℕ, ContDiffAt ℝ n (morseMap f x) v
  center : jacobian (morseMap f x) 0 = positiveRoot (hessian f x)
  change : ∀ v, ‖v‖ ≤ d.domain →
    let E := jacobian (morseMap f x) v - morseRoot f x 0
    Rows d.ρ (d.cost*‖v‖) E ∧ Rows d.ρ (d.cost*‖v‖) Eᵀ
  undo : ∀ v, ‖v‖ ≤ d.domain → inverseMorse f x d.domain (morseMap f x v) = v
  inverse : ∀ v, ‖v‖ < d.domain →
    let J := jacobian (morseMap f x) v
    HasFDerivAt (inverseMorse f x d.domain) (Matrix.toLin' J⁻¹).toContinuousLinearMap
      (morseMap f x v) ∧ ∀ n : ℕ, ContDiffAt ℝ n (inverseMorse f x d.domain) (morseMap f x v)
  inverse_rows : ∀ v, ‖v‖ ≤ d.domain →
    let J := jacobian (morseMap f x) v
    J*J⁻¹ = 1 ∧ J⁻¹*J = 1 ∧ Rows d.ρ (2*d.inverse) J⁻¹ ∧ Rows d.ρ (2*d.inverse) (J⁻¹)ᵀ
  energy : ∀ v, ‖v‖ ≤ d.domain → f (x+v)-f x = mass (morseMap f x v)/2
  determinant : ∀ v, ‖v‖ ≤ d.domain → 0 < morseDet f x v
  logarithm : ∀ v, ‖v‖ ≤ d.domain → log (morseDet f x v) =
    log (morseMatrix f x v).det/2 + log (1 + morseRemainder f x v).det
  small : ∀ v, ‖v‖ ≤ d.domain →
    Rows d.ρ (1/2) (morseRemainder f x v) ∧ Rows d.ρ (1/2) (morseRemainder f x v)ᵀ

theorem MorseData.coordinates {I : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace I]
    {d : MorseParameters} {f : (I → ℝ) → ℝ} {x : I → ℝ}
    (h : MorseData f x d.a d.η d.root d.inverse d.ρ d.G d.Q d.V) :
    MorseCoordinates d f x :=
  ⟨h.injective d.window,h.covers d.window,fun _ hv => h.forward_smooth (hv.trans_lt d.window.inside),
    h.at_center,fun _ hv => h.change (hv.trans_lt d.window.inside),fun _ => h.undo d.window,
    fun _ => h.inverse_derivative d.window,fun _ => h.inverse_rows d.window,
    fun v hv => h.energy v (hv.trans d.window.inside.le),fun _ => h.det_pos d.window,
    fun _ => h.log_factor d.window,fun _ => h.bracket d.window⟩

theorem classical_coordinates {S : Schedule} (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ d : MorseParameters, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Repeats N T B →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ d.c → Axial.Regular δ B → ∀ m,
        letI := fineMetric N T k
        let f := constrainedEnergy A m 0 B d.r
        ∃ x, d.Valid N T k B δ f x ∧ MorseCoordinates d f x := by
  obtain ⟨d,hd⟩ := classical_morse A hA k
  refine ⟨d,?_⟩
  intro N T _ _ B hp δ hδ hz hb m
  letI := fineMetric N T k
  obtain ⟨x,hx⟩ := hd N T B hp hδ hz hb m
  exact ⟨x,hx,hx.2.coordinates⟩

end KS.Flat
