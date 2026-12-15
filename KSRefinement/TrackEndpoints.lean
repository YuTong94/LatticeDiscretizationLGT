import KSRefinement.TrackPulse
import KSRefinement.TrackSquareLimit

/-!
# Endpoint variations in a periodic logarithm field

The temporal gauge at the two ends of a spatial bond contributes
the signed difference of the two temporal logarithms.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real Filter Topology Set Finset Function Grid Smooth
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T M P : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {U W : SpaceTime N T} {V : SpaceTime M P}
  {z : Point N T} {y : Point M P}
  {c r s t A B C D R η : ℝ} {l n : ℕ}
open Tile Tile.ShellChart Decay
open Axial (LogField edgeL edgeL_le angles_small)
open SlabTime (Curve Short)
variable {i : ℕ} {x : LogField}
open NormedSpace

def startFrame (i : ℕ) (x : LogField) (t : ℝ) :=
  base ((cubeInput i (t • x)).1 0)

def endFrame (i : ℕ) (x : LogField) (t : ℝ) :=
  base (lastSlice (cubeInput i (t • x)) 0)

theorem bond_rate (x : LogField) (z : Point (i+1) (i+1)) (d : Fin 3) :
    LinearAt (fun t : ℝ => (oriented (cubeInput i (t • x)) z d : Quat)) 1
      (Cube.embed (logBond x z d)) := by
  have h (t : ℝ) : (oriented (cubeInput i (t • x)) z d : Quat) =
      NormedSpace.exp ℝ (t • Cube.embed (logBond x z d)) := by
    rw [cubeInput,Box.periodic,oriented_pack,sub_zero,Cube.rotate_val,← map_smul]
    rfl
  simp_rw [h]
  refine ⟨by rw [zero_smul,NormedSpace.exp_zero],?_⟩
  have hd := hasDerivAt_exp_smul_const (Cube.embed (logBond x z d)) (0:ℝ)
  rwa [zero_smul,NormedSpace.exp_zero,one_mul] at hd

theorem start_rate (i : ℕ) (x : LogField) :
    Varies (startFrame i x) (logX i x) := by
  intro e
  have h := bond_rate x ((0:ZMod (i+1)),e.1) e.2.succ
  simp only [Torus.oriented_space] at h
  exact h

theorem end_rate (i : ℕ) (x : LogField) :
    Varies (endFrame i x) (logY i x) := by
  intro e
  have h₁ := bond_rate x ((0:ZMod (i+1)),e.1) 0
  have h₂ := bond_rate x ((1:ZMod (i+1)),e.1) e.2.succ
  have h₃ := (bond_rate x ((0:ZMod (i+1)),e.1+axis e.2) 0).map starQ
  simp only [Torus.oriented_time,Torus.oriented_space] at h₁ h₂ h₃
  have hs : starQ 1 = 1 := star_one _
  have ht (v : Cube.Color) : starQ (Cube.embed v) = -Cube.embed v := Cube.embed_skew v
  rw [hs,ht] at h₃
  simp only [endFrame,base,lastSlice,Wilson.gauge,zero_add,logY,logEnd,map_sub,map_add,
    sub_eq_add_neg,map_neg]
  exact (h₁.mul_one h₂).mul_one h₃

theorem probe_limit_energy (hc : Short c) (hs : |c| < radius) (i : ℕ) (x : LogField) :
    Tendsto (fun t : ℝ => slabRoot c (cubeInput i (t • x)) 0 0 / t^2) (𝓝[≠] 0)
      (𝓝 (linearAction c (position (logX i x) (waves i c x)) (waves i c x) 0)) := by
  obtain ⟨hv,hq⟩ := (wave_maxwell hc x i).rates hs (start_rate i x) (end_rate i x)
  have hu : ∀ᶠ t : ℝ in 𝓝 0, Unit (move (rootSlice c i (t • x))) := by
    have h : Continuous (fun t : ℝ => ‖t • x‖) := by fun_prop
    filter_upwards [h.continuousAt.eventually (ge_mem_nhds
      (by simp only [zero_smul,norm_zero]; have := slabRadius_pos; positivity :
        ‖(0:ℝ) • x‖ < slabRadius/12))] with t ht
    exact (Window.solves (rootSlice_zone hs i ht).within).unit
  exact linear_limit (f := fun t : ℝ => rootSlice c i (t • x)) hv hq hu c 0

end KS.Microscopic.Path
