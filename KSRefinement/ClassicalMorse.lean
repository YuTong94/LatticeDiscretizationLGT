import KSRefinement.MorseData
import KSRefinement.UniformRoot
import KSRefinement.ReferenceGap

/-!
# Uniform Morse data at the classical minimum

All constants are chosen before the periods, incoming ratio and
background, including the Lipschitz cost and paired inverse.
-/
noncomputable section
namespace KS.Flat
open Axial Block Grid Decay Metric Real
open scoped Matrix Classical

variable {S : Schedule} {N T k : ℕ} [NeZero N] [NeZero T]
  {f : (Source N T k → ℝ) → ℝ} {x : Source N T k → ℝ} {B : Links}
  {δ r C a b L η W U P V ρ G Q : ℝ}

theorem EnergyWell.morse_data (h : EnergyWell N T k B f r C δ a b L η W U x)
    (ha : 0 < a)
    (hr : RowControl (finePos N T k) (finePos N T k) (closedBall 0 (2*a)) η P V (hessian f))
    (hc : FineRootControl k η (U*(W/sqrt (b/2))) (W/sqrt (b/2)) ρ G Q) :
    letI := fineMetric N T k
    MorseData f x a η (U*(W/sqrt (b/2))) (W/sqrt (b/2)) ρ G Q V := by
  letI := fineMetric N T k
  have hf (v : Source N T k → ℝ) (hv : ‖v‖ ≤ a) : Functions η W b U (morseMatrix f x v) :=
    h.average v hv
  refine ⟨ha,h.minimum.interior.le,hc N T,h.smooth,
    ⟨2*P,morse_rows h.smooth h.minimum.interior.le
      ⟨hr.size,hr.slope,hr.bound,hr.change⟩⟩,
    fun v hv => (hf v hv).root.1,fun v hv => (hf v hv).root.2,?_⟩
  intro v hv
  rw [h.energy v hv,← (hf v hv).root.2,mass_square (hf v hv).root.1.pos]
  rfl

/-- The symbols in the original minimum and spectral estimates are
retained here so they can be used jointly with the new substitution. -/
structure MorseParameters where
  r : ℝ
  C : ℝ
  a : ℝ
  c : ℝ
  b : ℝ
  L : ℝ
  η : ℝ
  W : ℝ
  U : ℝ
  V : ℝ
  ρ : ℝ
  G : ℝ
  Q : ℝ
  hard : 0 < r
  bound : 0 < C
  radius : 0 < a
  tolerance : 0 < c
  gap : 0 < b
  size : 0 ≤ L
  rate : 0 < η
  numerator : 0 < W
  forward : 0 < U
  slope : 0 ≤ V
  decay : 0 < ρ
  growth : 0 < G
  paired : 0 < Q

namespace MorseParameters
variable (d : MorseParameters)

def inverse := d.W/sqrt (d.b/2)
def root := d.U*d.inverse

theorem inverse_pos : 0 < d.inverse :=
  div_pos d.numerator (sqrt_pos.mpr (half_pos d.gap))

theorem root_pos : 0 < d.root := mul_pos d.forward d.inverse_pos

def Valid (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) (δ : ℝ)
    (f : (Source N T k → ℝ) → ℝ) (x : Source N T k → ℝ) : Prop :=
  letI := fineMetric N T k
  EnergyWell N T k B f d.r d.C δ d.a d.b d.L d.η d.W d.U x ∧
    MorseData f x d.a d.η d.root d.inverse d.ρ d.G d.Q d.V

end MorseParameters

theorem classical_morse (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ d : MorseParameters, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Repeats N T B →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ d.c → Axial.Regular δ B → ∀ m,
        ∃ x, d.Valid N T k B δ (constrainedEnergy A m 0 B d.r) x := by
  obtain ⟨e,z,he,hz,hgap⟩ := classical_reference_gap A hA k
  obtain ⟨r,C,a,c,L,η,W,U,P,V,hr,hC,ha,hc,hL,hη,hW,hU,_,hV,hm⟩ :=
    uniform_minimum_rows A hA k he
  have hd : 0 < W/sqrt (e/4/2) := by positivity
  obtain ⟨ρ,G,Q,hρ,_,hG,hQ,hc'⟩ := fine_root_control k hη (mul_pos hU hd) hd
  let d : MorseParameters := ⟨r,C,a,min c z,e/4,L,η,W,U,V,ρ,G,Q,hr,hC,ha,
    lt_min hc hz,by positivity,hL,hη,hW,hU,hV,hρ,hG,hQ⟩
  refine ⟨d,?_⟩
  intro N T _ _ B hp δ hδ hδ' hB m
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hδ'
  obtain ⟨x,hx,hrow⟩ := hm N T B hp hδ h₁ hB m (t := 0) (by simp)
    (hgap N T B hp (hB.weaken h₂) m)
  exact ⟨x,hx,hx.morse_data ha hrow hc'⟩

end KS.Flat
