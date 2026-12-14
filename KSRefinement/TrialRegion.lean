import KSRefinement.TrialVolume
import KSRefinement.SliceEntropy

/-!
# Spatial scaling of the action estimates

The cutoff is fixed first. A single lower threshold on the spatial
side takes care of the scaled coupling and of the trial plaquettes.
-/

noncomputable section
namespace KS.Trial
open Grid Block Real

variable {N T : ℕ} [NeZero N] [NeZero T] {μ ρ : ℝ} {v : ℕ → Jets}

structure Region (δ : ℝ) (s : Set (SpaceTime N T)) : Prop where
  measurable : MeasurableSet s
  inside : tiny N T ⊆ s
  regular : ∀ U ∈ s, Axial.Regular δ (Grid.lift U)

namespace Control
variable (C : Control μ v)

def threshold (ρ : ℝ) := max 8 ρ / C.cutoff

def slope (ρ : ℝ) := C.rate / ρ

def ceiling (ρ : ℝ) := 96 * C.bound / ρ

def entropy (ρ : ℝ) := 24 + C.ceiling ρ

theorem slope_pos (hr : 0 < ρ) : 0 < C.slope ρ := div_pos C.good hr

theorem ceiling_nonneg (hr : 0 < ρ) : 0 ≤ C.ceiling ρ :=
  div_nonneg (mul_nonneg (by norm_num) C.nonneg) hr.le

theorem entropy_pos (hr : 0 < ρ) : 0 < C.entropy ρ :=
  add_pos_of_pos_of_nonneg (by norm_num) (C.ceiling_nonneg hr)

theorem fine (h : C.threshold ρ ≤ N) :
    ρ / N ≤ C.cutoff ∧ (8:ℝ) / N ≤ C.cutoff := by
  have ha := (div_le_iff₀ C.positive).mp h
  rw [mul_comm] at ha
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos N)),
    div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos N))]
  exact ⟨(le_max_right _ _).trans ha,(le_max_left _ _).trans ha⟩

theorem lower (hr : 0 < ρ) (h : C.threshold ρ ≤ N)
    (r : ℕ) {U : SpaceTime N T} (hu : Axial.Regular C.cutoff (Grid.lift U)) :
    C.slope ρ * N * W U ≤ action μ (ρ / N) U (v r) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have ht : 0 < ρ / N := by positivity
  apply (mul_le_mul_iff_of_pos_left ht).mp
  refine le_trans (le_of_eq ?_) (C.bounds r ht (C.fine h).1 U hu).1
  rw [slope]
  field_simp
  ring

theorem upper (hr : 0 < ρ) (h : C.threshold ρ ≤ N)
    (r : ℕ) {U : SpaceTime N T} (hu : U ∈ tiny N T) :
    action μ (ρ / N) U (v r) ≤ C.ceiling ρ * cells N T := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have ht : 0 < ρ / N := by positivity
  have hreg : Axial.Regular C.cutoff (Grid.lift U) :=
    fun x i j => (tiny_regular hu x i j).trans (C.fine h).2
  apply (mul_le_mul_iff_of_pos_left ht).mp
  refine (C.bounds r ht (C.fine h).1 U hreg).2.trans
    ((mul_le_mul_of_nonneg_left (tiny_energy hu) C.nonneg).trans ?_)
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (NeZero.pos N : 1 ≤ N)
  have hb := C.nonneg
  have hw := cells_nonneg N T
  rw [ceiling]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 96) hn
      (le_self_pow₀ h1 (by decide : (2:ℕ) ≠ 0))) hw) hb).trans_eq ?_
  field_simp
  ring

theorem pay (hr : 0 < ρ) (N T : ℕ) [NeZero N] :
    24 * cells N T * log (2+(N:ℝ)) + C.ceiling ρ * cells N T ≤
      C.entropy ρ * cells N T * log (2+(N:ℝ)) := by
  rw [entropy,add_mul,add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (mul_nonneg (C.ceiling_nonneg hr)
    (cells_nonneg _ _)) (Micro.log_floor N))

end Control
end KS.Trial
