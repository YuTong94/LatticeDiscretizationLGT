import KSRefinement.StencilEvent

/-!
# Joint linear, quadratic and two-mesh estimates on the physical fields
-/
noncomputable section
namespace KS.SpatialFlow
open SpatialHeat
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N M m : ℕ} [NeZero N] [NeZero M] {u v t A B E : ℝ}
open Finset KS.Maximal
variable {I : Type} [Fintype I] {f : Data N}

def mismatch (m : ℕ) (t : ℝ) (f : Data N) (g : Data M) :=
  ‖P M t g - sample M N m (P N t f)‖

structure PairData (Q : Stencil N I) (Q' : Stencil M I)
    (m : ℕ) (f : Data N) (g : Data M) (A : ℝ) : Prop where
  aligned : N = M*m
  fine : Prepared Q f A
  coarse : Prepared Q' g A
  match_bound : mismatch m (mesh M^(1/10:ℝ)) f g ≤ A * mesh M^(149/1000:ℝ)

end KS.SpatialFlow

namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
open Spatial Finset Averaging SpatialHeat KS.Maximal
variable {h : Kernels hA k ρ} {m : ℕ} {η α u b : ℝ} {e : R.Readout j}
variable {f : R.Readout j} {a₁ a₂ : List (R.Plane j)}
variable {w : R.Fields} {C D : ℝ}
variable {B F H : ℝ} {I : Type} [Fintype I]
open SpatialFlow

omit [NeZero T] in
theorem MatchAll.bound (hw : R.MatchAll i j w B) (hB : 0 ≤ B) :
    mismatch (R.meshRatio i j) (R.matchTime j) (R.planeData i w) (R.planeData j w) ≤
      B * R.spacing j^(149/1000:ℝ) := by
  have := R.spacing_pos j
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => hw a.1 a.2

def Kernels.dataCost (h : Kernels hA k ρ) (D C B : ℝ) :=
  (1+B)*(3*h.stencilCost D C)

theorem Kernels.dataCost_one (h : Kernels hA k ρ) (hD : 0 ≤ D) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    1 ≤ h.dataCost D C B := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hB)
  (one_le_mul_of_one_le_of_one_le (by norm_num) (h.stencilCost_le hD hC).1)

def dataFailure (I : Type) [Fintype I] := 2*stencilFailure I + 121

theorem dataFailure_nn (I : Type) [Fintype I] : 0 ≤ dataFailure I := by
  unfold dataFailure stencilFailure
  positivity

theorem pair_data_uniform (h : Kernels hA k ρ)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m)) (hi : i ≤ j) (hj : j ≤ R.J)
    (hy : 3*R.final ≤ level N (R.L j).i)
    (hz : Reconstruction.threshold (18*T/N) (1/2) 1 ≤ R.final)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {Q : Stencil (R.width i) I} {Q' : Stencil (R.width j) I}
    (hQ : Q.Bounded B) (hQ' : Q'.Bounded B) :
    WithFailure R.joint (dataFailure I * rare 1 R.final) (fun x =>
      ∀ w : R.Fields, R.Controlled hA ρ D C w x →
        SpatialFlow.PairData Q Q' (R.meshRatio i j) (R.planeData i w) (R.planeData j w)
          (h.dataCost D C B * R.amplitude)) := by
  have hF := R.stencilCost_bound h hD hC
  have h₁ := prepared_uniform h hc (hi.trans hj) hF hC hB hQ
  have h₂ := prepared_uniform h hc hj hF hC hB hQ'
  have h₃ := match_uniform_power h hc hi hj hy hz hD hC
  refine (((h₁.and h₂).and h₃).weaken (by unfold dataFailure; exact le_of_eq (by ring))).imp ?_
  rintro x ⟨⟨hf,hg⟩,hw⟩ w he
  rw [Kernels.dataCost,mul_assoc,mul_assoc]
  refine ⟨width_factor hi hj,hf w he,hg w he,?_⟩
  have hh := (hF.enlarge hB).2.1
  have ht := hF.match_bound.trans (le_trans (by linarith only [hF.one]) hh)
  exact ((hw w he).weaken ht).bound (zero_le_one.trans (hF.enlarge hB).1)

end KS.Tile.Route
