import KSRefinement.HeatPhysicalProduct

/-!
# Cutting the true reconstruction at an arbitrary retained mesh

The difference from the prolonged retained field is tested after
heat evolution. The same event works for every time and every
controlled physical history above the given draw.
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
open Spatial Finset Averaging SpatialHeat KS.Maximal
variable {h : Kernels hA k ρ} {m : ℕ} {η α u b : ℝ} {e : R.Readout j}
variable {f : R.Readout j} {a₁ a₂ : List (R.Plane j)}
variable {w : R.Fields} {C D : ℝ}

def cutSize (R : Route N T n k) (h : Kernels hA k ρ) (m : ℕ) (C : ℝ) (l : ℕ) (U : ℝ) :=
  heatPrice h.cutCost*m * R.spacing l^(1/2:ℝ) / U^(101/100:ℝ) +
    heatPrice (h.pairHeatCost (1/2))*m * R.spacing l^(1/2:ℝ) / U^(51/100:ℝ) +
    R.residueSize S C l

def Readout.Cut (e : R.Readout j) (h : Kernels hA k ρ) (m : ℕ)
    (C : ℝ) (l : ℕ) (w : R.Fields) :=
  ∀ u ∈ Set.Icc (0:ℝ) 1,
    ‖heat (R.width j) u (e.pick (w j)) -
      heat (R.width j) u (e.pick (R.propagate S j l (w l)))‖ ≤
      R.cutSize h m C l (length (R.width j) u)

theorem Readout.cut_eq (e : R.Readout j) (hA : A.Regular) (ρ : ℝ)
    (hj : j ≤ l) (hl : l ≤ R.J) (w : R.Fields) (x : R.Inputs) (u : ℝ) :
    heat (R.width j) u (e.pick (w j)) -
        heat (R.width j) u (e.pick (R.propagate S j l (w l))) =
      heat (R.width j) u (e.pick (R.linearBand hA ρ j l x)) +
        heat (R.width j) u (e.pick (R.pairBand hA ρ j l x x)) +
          heat (R.width j) u (e.pick (R.residualBand hA ρ j l w x)) := by
  rw [split_field hA ρ hj hl w x]
  simp only [map_add]
  abel

theorem physical_cut_uniform (h : Kernels hA k ρ)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m)) (e : R.Readout j)
    (hj : j ≤ l) (hl : l ≤ R.J) (hm : 300 ≤ m) (D : ℝ) (hC : 0 ≤ C) :
    WithFailure R.joint (10*exp (-(m:ℝ))) (fun x =>
      ∀ w : R.Fields, R.Controlled hA ρ D C w x → e.Cut h m C l w) := by
  have hp := pair_uniform h hc e hl (η := 1/2) (by norm_num) le_rfl hm
  rw [show (1/2:ℝ)+1/100 = 51/100 by norm_num] at hp
  have hh := (cut_uniform h e hl hm).and hp
  refine (hh.weaken (by apply le_of_eq; ring)).imp ?_
  rintro x ⟨ha,hb⟩ w hw u hu
  rw [e.cut_eq hA ρ hj hl w x u,cutSize]
  have ht := length_pos (R.width j) hu.1
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [le_div_iff₀ (by positivity),mul_comm]
    exact ha.value hu
  · rw [le_div_iff₀ (by positivity),mul_comm]
    exact hb.value hu
  exact ((heat (R.width j) u).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (heat_contract _ hu.1)).trans
      ((e.pick_norm _).trans (hw.residual_le hC hl j)))

end KS.Tile.Route
