import KSRefinement.TrialSlice

/-!
# The shell statement for the exact normalized mass in a grouped step
-/
noncomputable section
namespace KS
open Cube Wilson Grid Torus Trial Block Flat
open scoped Classical ENNReal NNReal

set_option synthInstance.maxSize 1024

namespace Flat

theorem source_card (N T k : ℕ) [NeZero N] [NeZero T] :
    (Fintype.card (Source N T k) : ℝ) ≤ 9 * volume (N*2^k) (T*2^k) := by
  have hs : Fintype.card (Fine N T k) ≤ Fintype.card (Bond (N*2^k) (T*2^k)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  change _ ≤ Fintype.card (Grid.Point (N*2^k) (T*2^k) × Fin 3) at hs
  rw [Fintype.card_prod,Grid.count,Fintype.card_fin] at hs
  change (Fintype.card (Fine N T k × Fin 3) : ℝ) ≤ _
  rw [Fintype.card_prod,Fintype.card_fin,volume]
  have he := Nat.mul_le_mul_right 3 hs
  refine (Nat.cast_le.mpr he).trans_eq ?_
  push_cast
  ring

theorem trial_card (N T : ℕ) [NeZero N] [NeZero T] {i j : ℕ} (hj : j ≤ i) :
    (Fintype.card (Source (N*2^j) (T*2^j) (i-j)) : ℝ) ≤ 9 * volume (N*2^i) (T*2^i) := by
  have he := source_card (N*2^j) (T*2^j) (i-j)
  apply he.trans_eq
  rw [side_factor N hj,side_factor T hj]

end Flat

namespace Tile

variable {N T i j : ℕ} [NeZero N] [NeZero T] {μ ρ b c z D δ ε ω : ℝ}
  {R : Radii (i-j)} {d : MorseParameters} {U : States N T j} {w : Jets}
  {E : States N T j → ℝ}

theorem slice_represents (hj : j ≤ i) (hm : 0 < μ) (hp : 0 < ρ)
    (ha : SliceBounds R d δ ε ω (2*d.inverse*Shell.radius z (localCoupling N ρ i)))
    (hc : 2*width N j c ≤ δ^2) (hu : U ∈ support _ _ (width N j c)) (hb : 2*width N i b = ε^2)
    {x : Source (N*2^j) (T*2^j) (i-j) → ℝ}
    {f : (Source (N*2^j) (T*2^j) (i-j) → ℝ) → ℝ}
    {v : ℕ → Shell.Row (Source (N*2^j) (T*2^j) (i-j)) → ℝ}
    (hf : d.Valid _ _ (i-j) (coarseField (readB U)) δ f x) (hE : E U = f x)
    (hx : CentralMargin (i-j) (readB U) d x ε) (hz : 0 < z)
    (hd : Shell.radius z (localCoupling N ρ i) ≤ d.image) (hr : R.C*z ≤ ω)
    (hv : Shell.Perturbation v 5 9 (Fintype.card (Source (N*2^j) (T*2^j) (i-j)) * D) D)
    (heq : ∀ y ∈ R.region (readB U) (width N i b) ω,
      Shell.potential v 5 (localCoupling N ρ i).toNNReal (centeredMorse f x y) =
      R.residual (readB U) d f x
        (trialFree _ _ (i-j) μ (localCoupling N ρ i) w) (localCoupling N ρ i) y) :
    Shell.Represents z D (9 * volume (N*2^i) (T*2^i)) (localCoupling N ρ i)
      (sliceMass N T μ ρ hj R b c w (R.normalization (N*2^j) (T*2^j) (localCoupling N ρ i)) E U)
      (Shell.loopCoeffs v) := by
  rw [sliceMass_eq]
  dsimp only
  rw [hE]
  obtain ⟨hV,hpos⟩ := trial_positive N T hj hm ρ w
  exact ha.represents_of_residual hc (readB_mem hu) hb hf hx hV hpos
    (localCoupling_pos hp N i) hz (trial_card N T hj) hd hr hv heq

end Tile
end KS
