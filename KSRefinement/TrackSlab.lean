import KSRefinement.TrackSiteAction

/-!
# Site coefficients on the periodic spacetime grid

The temporal links identify the endpoint with the next slice in
the initial frame. This identity includes the last time interval.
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

def lastSlice (U : SpaceTime N T) (j : ZMod T) :=
  Wilson.gauge (U.2 j) (U.1 (j+1))

def sliceData (c : ℝ) (U : SpaceTime N T) (j : ZMod T) : Data N :=
  inputs (U.1 j) (lastSlice U j) c

def slabRoot (c : ℝ) (U : SpaceTime N T) (z : Point N T) (l : ℕ) :=
  density c l N z.2 (sliceData c U z.1)

def slabRadius := min (Axial.Chart.width/8) (radius/(2*(Axial.coordCost+1)))

theorem slabRadius_pos : 0 < slabRadius := by
  have := Axial.Chart.width_pos
  have := Axial.coordCost_nonneg
  have := radius_pos
  unfold slabRadius
  positivity

theorem slice_interior (h : Axial.Regular slabRadius (Grid.lift U)) (hc : |c| < radius)
    (j : ZMod T) : Interior (U.1 j) (lastSlice U j) c := by
  refine ⟨?_,hc⟩
  rintro ⟨x,i⟩ _
  let u := lastSlice U j x i * (U.1 j x i)⁻¹
  have hu : Axial.gap u ≤ slabRadius := by
    have he := h (site (j,x)) 0 i.succ
    simp only [Axial.face,Grid.lift,← Torus.next_site,project_site,Torus.next_space,
      Torus.next_time,Torus.oriented_time,Torus.oriented_space] at he
    exact he
  change u ∈ Cube.patch radius
  refine ⟨(hu.trans (min_le_left ..)).trans_lt (by linarith only [Axial.Chart.width_pos]),
    (Cube.angle_le u).trans_lt ?_⟩
  have h₁ := Axial.coordCost_nonneg
  have ht := (le_div_iff₀ (by positivity : (0:ℝ) < 2*(Axial.coordCost+1))).mp
    (show slabRadius ≤ _ from min_le_right _ _)
  exact (mul_le_mul_of_nonneg_left hu h₁).trans_lt
    (by nlinarith only [ht,slabRadius_pos,mul_nonneg h₁ slabRadius_pos.le])

theorem slice_zone (h : Axial.Regular slabRadius (Grid.lift U)) (hc : |c| < radius)
    (j : ZMod T) : Zone (1/1024) (sliceData c U j) :=
  (slice_interior h hc j).core.zone

theorem slab_balance (h : Axial.Regular slabRadius (Grid.lift U)) (hc : 0 < c)
    (hs : c < radius) (l : ℕ) :
    (WKB.Fields.energies c fields).total U l = ∑ z, slabRoot c U z l := by
  rw [Coefficients.total,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  exact (slice_interior h (by rwa [abs_of_pos hc] : |c| < radius) j).energy_sum hc l

omit [NeZero N] [NeZero T] in
theorem slice_gauge (g : Frames N T) (U : SpaceTime N T) (c : ℝ) (j : ZMod T) :
    sliceData c (spacetimeGauge g U) j = spinData (g j) (sliceData c U j) := by
  have he : lastSlice (spacetimeGauge g U) j = Wilson.gauge (g j) (lastSlice U j) := by
    funext x i
    simp only [lastSlice,spacetimeGauge,Wilson.gauge,Pi.mul_apply,Pi.inv_apply,mul_inv_rev]
    group
  rw [sliceData,he,sliceData,spin_inputs]
  rfl

theorem slab_gauge (hc : |c| < radius) (h : Axial.Regular slabRadius (Grid.lift U))
    {g : Axial.Frame} (hg : Period N T g) (hw : Grid.lift W = Axial.gauge g (Grid.lift U))
    (z : Point N T) (l : ℕ) : slabRoot c U z l = slabRoot c W z l := by
  have he : W = spacetimeGauge (Grid.restrict N T g) U :=
    Grid.lift_injective (by rw [hw,Grid.lift_gauge,extend_restrict hg])
  rw [he,slabRoot,slabRoot,slice_gauge]
  exact density_invariant c l z.2 (slice_zone h hc z.1).safe _

end KS.Microscopic.Path
