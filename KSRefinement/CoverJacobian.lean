import KSRefinement.UniformVariation

/-!
# Three uniform estimates on the unwrapped Jacobian

The section error can be made as small as desired. All three estimates
use the supremum norm on fields with arbitrary periods.
-/
noncomputable section
namespace KS.Flat
open Cover Cube Axial

attribute [local irreducible] InBox

def slopeField (k : ℕ) (p : Variables) := variation k p.1 p.2.1 p.2.2

theorem slope_cont (k : ℕ) : AtFlat (slopeField k) :=
  variation_cont (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
    (fun _ _ => rfl) k

theorem variation_size (k : ℕ) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ B X Y, Axial.Regular r B → InBox r X → InBox 1 Y →
      InBox M (variation k B X Y) := by
  have hc := slope_cont k
  have hm : Coherent k (2^k) (slopeField k) :=
    fun v p => variation_move k v p.1 p.2.1 p.2.2
  obtain ⟨A,ha,h⟩ := atFlat_bound hc
  obtain ⟨r,hr,hh⟩ := uniform_output hc hm h zero_lt_one
  exact ⟨r,A+1,hr,by positivity,hh⟩

def changeField (k : ℕ) (p : Variables) :=
  variation k p.1 p.2.1 p.2.2 - variation k p.1 0 p.2.2

theorem variation_change (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ B X Y, Axial.Regular r B → InBox r X → InBox 1 Y →
      InBox ε (variation k B X Y - variation k B 0 Y) := by
  have hc : AtFlat (changeField k) := by
    intro B hb Y
    unfold changeField
    exact (slope_cont k B hb Y).fun_sub
      (variation_cont (X := fun _ => 0) continuous_const (continuous_snd.comp continuous_snd)
        (fun _ _ => rfl) k B hb Y)
  have hm : Coherent k (2^k) (changeField k) := by
    intro v p
    simp only [relocate,changeField,variation_move]
    rw [← show moveBy ((2^k:ℕ) • v) 0 = 0 from rfl, variation_move]
    rfl
  simpa only [changeField] using uniform_zero hc hm (fun _ _ _ => sub_self _) hε

def defectField (k : ℕ) (p : Variables) :=
  variation k p.1 p.2.1 (twisted k p.1 p.2.2) - p.2.2

theorem section_error (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ B X Y, Axial.Regular r B → InBox r X → InBox 1 Y →
      InBox ε (variation k B X (twisted k B Y) - Y) := by
  have he : Continuous (fun p : Variables => (p.1,p.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have ht := (twisted_continuous k).comp he
  simp only [Function.comp_def] at ht
  have hc : AtFlat (defectField k) := by
    intro B hb Y
    unfold defectField
    exact (variation_cont (continuous_fst.comp continuous_snd) ht (fun _ _ => rfl) k B hb Y).fun_sub
      (continuous_snd.comp continuous_snd).continuousAt
  have hm : Coherent k 1 (defectField k) := by
    intro v p
    simp only [relocate,defectField,one_smul,twisted_move,variation_move]
    rfl
  have hz (B) (hb : Axial.Regular 0 B) (Y) : defectField k (B,0,Y) = 0 := by
    apply sub_eq_zero.mpr
    exact funext fun e => funext (variation_section hb k Y e)
  simpa only [defectField] using uniform_zero hc hm hz hε

end KS.Flat
