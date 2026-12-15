import KSRefinement.MorseJacobian
import KSRefinement.LevelDeterminant

/-!
# Choosing the uniform domain for the Morse diffeomorphism

We use the constant inverse at the center for the iteration, and
the moving inverse for the determinant factorization.
-/
noncomputable section
namespace KS.Flat
open Decay Metric Real
open scoped Matrix

def morseCost (G W V : ℝ) := G*(W*V) + G*(G*(W*V))

def morseRadius (a D J : ℝ) := min (a/2) (1/2/(D*J+1))

def morseImage (r D : ℝ) := r/(2*D)

structure MorseWindow (a D J r : ℝ) : Prop where
  positive : 0 < r
  inside : r < a
  small : D*(J*r) ≤ 1/2

variable {a D J r : ℝ}

theorem morse_window (ha : 0 < a) (hd : 0 < D) (hj : 0 ≤ J) :
    MorseWindow a D J (morseRadius a D J) := by
  have hp : 0 < D*J+1 := by positivity
  have hr : 0 < morseRadius a D J := lt_min (half_pos ha) (by positivity)
  refine ⟨hr,(min_le_left ..).trans_lt (half_lt_self ha),?_⟩
  have he := (le_div_iff₀ hp).mp (show morseRadius a D J ≤ 1/2/(D*J+1) from min_le_right ..)
  linarith

theorem MorseWindow.image_pos (h : MorseWindow a D J r) (hd : 0 < D) :
    0 < morseImage r D := div_pos h.positive (mul_pos zero_lt_two hd)

theorem morse_margin (hd : 0 < D)
    {t : ℝ} (ht : t < morseImage r D) : D*t < r/2 := by
  have he := (lt_div_iff₀ (mul_pos zero_lt_two hd)).mp ht
  linarith

variable {I : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace I]
  {x v : I → ℝ} {f : (I → ℝ) → ℝ} {η U ρ G W V : ℝ}

namespace MorseData
variable (h : MorseData f x a η U D ρ G W V)
include h

theorem cost_nonneg : 0 ≤ morseCost G W V := by
  have hg := h.control.volume
  have hw := h.control.cost
  have hv := h.slope
  unfold morseCost
  positivity

theorem window :
    MorseWindow a D (morseCost G W V) (morseRadius a D (morseCost G W V)) :=
  morse_window h.radius h.control.invSize h.cost_nonneg

theorem correction_bound (hv : ‖v‖ < a) :
    Rows ρ (morseCost G W V*‖v‖) (morseCorrection f x v) ∧
    Rows ρ (morseCost G W V*‖v‖) (morseCorrection f x v)ᵀ := by
  have ht : G*(G*(W*V*‖v‖)) ≤ morseCost G W V*‖v‖ := by
    have hl := mul_nonneg (mul_nonneg h.control.volume.le (mul_nonneg h.control.cost.le h.slope))
      (norm_nonneg v)
    unfold morseCost
    linarith
  exact ⟨(h.correction_rows hv).1.enlarge ht,(h.correction_rows hv).2.enlarge ht⟩

theorem change (hv : ‖v‖ < a) :
    let M := jacobian (morseMap f x) v - morseRoot f x 0
    Rows ρ (morseCost G W V*‖v‖) M ∧ Rows ρ (morseCost G W V*‖v‖) Mᵀ := by
  have hz : ‖(0:I → ℝ)‖ ≤ a := by simpa using h.radius.le
  have hs := h.root_rows hv.le hz
  rw [sub_zero] at hs
  have hb := h.correction_rows hv
  dsimp only
  rw [h.jacobian_eq hv,add_sub_right_comm,Matrix.transpose_add,Matrix.transpose_sub,
    transpose_posDef (h.roots v hv.le).pos,transpose_posDef (h.roots 0 hz).pos,
    show morseCost G W V*‖v‖ = G*(W*(V*‖v‖)) + G*(G*(W*V*‖v‖)) by unfold morseCost; ring]
  exact ⟨hs.add hb.1,hs.add hb.2⟩

theorem root_inverse {z : I → ℝ} (hz : ‖z‖ ≤ a) : Rows ρ D (morseRoot f x z)⁻¹ :=
  (h.roots z hz).inverse.restrict (by linarith [h.control.le,h.control.rate])

theorem normalized {z : I → ℝ} (hz : ‖z‖ ≤ a)
    (hw : MorseWindow a D (morseCost G W V) r) (hv : ‖v‖ ≤ r)
    {M : Matrix I I ℝ} (hm : Rows ρ (morseCost G W V*‖v‖) M)
    (ht : Rows ρ (morseCost G W V*‖v‖) Mᵀ) :
    Rows ρ (1/2) ((morseRoot f x z)⁻¹ * M) ∧ Rows ρ (1/2) ((morseRoot f x z)⁻¹ * M)ᵀ := by
  have hi := h.root_inverse hz
  have hr := h.control.rate.le
  have hd := h.control.invSize.le
  have hj := mul_nonneg h.cost_nonneg (norm_nonneg v)
  have hb := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv h.cost_nonneg) hd).trans hw.small
  rw [Matrix.transpose_mul,transpose_posDef (h.roots z hz).pos.inv]
  exact ⟨(hi.product hm hr hd hj).enlarge hb,
    (ht.product hi hr hj hd).enlarge ((mul_comm _ _).trans_le hb)⟩

theorem level (hw : MorseWindow a D (morseCost G W V) r) :
    LevelChart id (morseRoot f x 0) (morseRoot f x 0)⁻¹ (morseMap f x) r ρ := by
  have hz : ‖(0:I → ℝ)‖ ≤ a := by simpa using h.radius.le
  have hc (z : I → ℝ) (hz' : ‖z‖ ≤ r) :=
    h.normalized hz hw hz' (h.change (hz'.trans_lt hw.inside)).1
      (h.change (hz'.trans_lt hw.inside)).2
  exact ⟨(posDef_inverse (h.roots 0 hz).pos).1,hw.positive,h.control.rate,
    fun _ hy => h.forward_smooth (hy.trans_lt hw.inside),
    fun z hy => (hc z hy).1,fun z hy => (hc z hy).2⟩

end MorseData
end KS.Flat
