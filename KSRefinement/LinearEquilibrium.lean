import KSRefinement.OrbitConstruction
import KSRefinement.EquilibriumCurvature

/-!
# First-order approximation of the stationary fine field

For a globally small background it can serve as its own comparison
field on every patch. This removes the exterior error in the linear
Euler estimate, uniformly in both periods and the incoming ratio.
-/
noncomputable section
namespace KS.Flat
open SlabTime
open scoped Matrix Classical
set_option synthInstance.maxSize 1024

theorem gaussLift_smul {M N T : ℕ} [NeZero N] [NeZero T] [NeZero M] {c : ℝ}
    (hc : Short c) (k : ℕ) (t : ℝ) (A : Target N T → ℝ) :
    gaussLift M k c (t • A) = t • gaussLift M k c A := by
  symm
  apply gaussLift_unique hc
  · rw [Matrix.mulVec_smul,gaussLift_constraint hc.1 (NeZero.pos M)]
  intro v hv
  rw [Matrix.mulVec_smul,dotProduct_smul,gaussLift_stationary hc k A v hv,smul_zero]

end KS.Flat

namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

open Cube Cover Asymptotics
variable {x : LogField} {ε δ : ℝ}

def absoluteMin (m : ℕ) (U : SpaceTime N T) :=
  absoluteField (lift U) (Q.minFree m U)

theorem linear_equilibrium (hA : A.Regular) (he : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ ∀ δ, 0 < δ → δ ≤ s →
    ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
    (∀ e, gap (lift U e) ≤ δ) →
      ‖Q.absoluteMin m U - gaussLift (2^m) k S.c (coarseAngles N T (lift U))‖ ≤ ε * δ := by
  obtain ⟨D,a,hd,ha,h₁⟩ := Q.equilibrium hA
  obtain ⟨C,η,hc,hη,h₂⟩ := patch_comparison A hA k
  let L := 4+4*D
  have hL : 0 < L := by unfold L; positivity
  let t := ε/(2*C*L)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨b,hb,h₃⟩ := h₂ t ht
  have h₄ : Tendsto (fun R : ℝ => exp (-η*R)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))
  obtain ⟨R,hR,hr⟩ := ((eventually_ge_atTop (0:ℝ)).and (h₄.eventually (gt_mem_nhds ht))).exists
  refine ⟨min (a/4) (b/L),by positivity,?_⟩
  intro δ hδ hs N T _ _ m U hu
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp hs
  have hU := chord_regular hu
  obtain ⟨w,hw⟩ := h₁ N T m U (by positivity) (by linarith only [h₅]) hU
  rw [readB,coarseField,(Torus.chart _ _).pack_read] at hw
  have h₇ : D * (4*δ) ≤ L*δ := by unfold L; nlinarith only [hδ]
  have h₈ : 4*δ ≤ L*δ := by unfold L; nlinarith only [mul_pos hd hδ]
  have hE : Equilibrium A m (lift U) (Q.minFree m U) w (L*δ) :=
    ⟨hw.size.trans h₇,hw.multiplier.trans h₇,hw.feasible,hw.stationary⟩
  have hh := hU.weaken h₈
  have hv : L*δ ≤ b := by rw [mul_comm]; exact (le_div_iff₀ hL).mp h₆
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε*δ)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  refine (h₃ N T hE (repeats U) (mul_pos hL hδ) hv hR hh hh
    (fun e => (hu e).trans ((by linarith only [hδ] : δ ≤ 4*δ).trans h₈)) i
    (fun _ _ => rfl)).trans ?_
  have hr' : exp (-η*R) ≤ t := le_of_lt hr
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl t) hr') hc.le) (mul_pos hL hδ).le).trans_eq ?_
  unfold t
  field_simp
  ring

end KS.Tile.ShellChart
