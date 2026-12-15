import KSRefinement.TrackSlab

/-!
# From spacetime boxes to matching endpoint data

The terminal link uses two temporal bonds and one spatial bond from
the next slice. Dropping one unit from the box gives agreement of both
endpoints. Small boxes use the uniform value estimate instead.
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
open Tile Decay

theorem oriented_agree (h : Box.Agrees z y R (Grid.lift U) (Grid.lift V))
    (d : ℤ) (a : Plane) (hd : ‖d‖ ≤ R) (ha : ‖a‖ ≤ R) (i : Fin 3) :
    oriented U (z.1 + d,advance z.2 a) i = oriented V (y.1 + d,advance y.2 a) i := by
  have hs : (Cover.size (Cover.point d a.1 a.2):ℝ) ≤ R := by
    rw [Prod.norm_def,max_le_iff] at ha
    rw [norm_offset] at hd
    rw [norm_offset,norm_offset] at ha
    exact (Nat.cast_le.mpr (Cover.point_le
      (Nat.le_max_left d.natAbs (max a.1.natAbs a.2.natAbs))
      ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..)))).trans
        (by simpa only [Nat.cast_max,max_le_iff] using And.intro hd ha)
  have he := h (Cover.point d a.1 a.2,i) hs
  change oriented U (Grid.project N T (site z + Cover.point d a.1 a.2)) i =
    oriented V (Grid.project M P (site y + Cover.point d a.1 a.2)) i at he
  rw [project_add,project_site,project_add,project_site] at he
  exact he

theorem slice_match (h : Box.Agrees z y R (Grid.lift U) (Grid.lift V))
    (hr : 1 ≤ R) (c : ℝ) :
    Match z.2 y.2 (R-1) (sliceData c U z.1) (sliceData c V y.1) := by
  have ht (a : Plane) (ha : ‖a‖ ≤ R) :
      U.2 z.1 (advance z.2 a) = V.2 y.1 (advance y.2 a) := by
    simpa only [Torus.oriented_time,Int.cast_zero,add_zero] using
      oriented_agree h 0 a (by rw [norm_zero]; linarith) ha 0
  refine ⟨?_,?_,rfl⟩
  · intro a ha i
    have he := oriented_agree h 0 a (by rw [norm_zero]; linarith) (by linarith) i.succ
    simp only [Torus.oriented_space,Int.cast_zero,add_zero] at he
    exact congrArg (fun x : SU2 => (x:Quat)) he
  intro a ha i
  have he := oriented_agree h 1 a (by simpa using hr) (by linarith) i.succ
  simp only [Torus.oriented_space,Int.cast_one] at he
  have ht' := ht (a+along i) ((norm_add_le ..).trans (by rw [along_norm]; linarith))
  rw [advance_add,advance_add,advance_along,advance_along] at ht'
  apply congrArg (fun x : SU2 => (x:Quat))
  change lastSlice U z.1 (advance z.2 a) i = lastSlice V y.1 (advance y.2 a) i
  rw [lastSlice,lastSlice,Wilson.gauge,Wilson.gauge,ht a (by linarith),he,ht']

theorem density_bounds (c : ℝ) (n J : ℕ) :
    ∃ η C, 0 < η ∧ 1 ≤ C ∧ ∀ l ≤ J,
      UniformOn (density c l) (1/1024) n C ∧ DecaysOn (density c l) (1/1024) η C := by
  have hr : Room (1/1024) := by constructor <;> norm_num
  induction J with
  | zero =>
    obtain ⟨η,C,hη,hc,h⟩ := (density_local c 0).common hr n
    exact ⟨η,C,hη,hc,fun l hl => by rw [Nat.eq_zero_of_le_zero hl]; exact h⟩
  | succ J ih =>
    obtain ⟨θ,A,hθ,ha,h⟩ := ih
    obtain ⟨η,B,hη,hb,hj,hv⟩ := (density_local c (J+1)).common hr n
    have hc : 1 ≤ max A B := ha.trans (le_max_left ..)
    refine ⟨min θ η,max A B,lt_min hθ hη,hc,?_⟩
    intro l hl
    rcases Nat.eq_or_lt_of_le hl with h'|h'
    · subst l
      exact ⟨hj.le (le_max_right ..),hv.relax (le_max_right ..) (zero_le_one.trans hc)
        (min_le_right ..)⟩
    obtain ⟨h₁,h₂⟩ := h l (Nat.le_of_lt_succ h')
    exact ⟨h₁.le (le_max_left ..),h₂.relax (le_max_left ..) (zero_le_one.trans hc)
      (min_le_left ..)⟩

theorem slab_decay (hc : |c| < radius) :
    ∃ a : KernelCost, ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P],
    ∀ (U : SpaceTime N T) (V : SpaceTime M P),
    Axial.Regular slabRadius (Grid.lift U) → Axial.Regular slabRadius (Grid.lift V) →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ), 0 ≤ R → Box.Fits N T R → Box.Fits M P R →
    Box.Agrees z y R (Grid.lift U) (Grid.lift V) → ∀ l ∈ range 6,
    |slabRoot c U z l - slabRoot c V y l| ≤ a.size * exp (-a.rate*R) := by
  obtain ⟨η,C,hη,hc',h⟩ := density_bounds c 0 6
  have hC := zero_le_one.trans hc'
  refine ⟨⟨η,2*C*exp η,hη,by positivity⟩,?_⟩
  intro N T M P _ _ _ _ U V hu hv z y R _ hz hy he l hl
  obtain ⟨hj,hd⟩ := h l (mem_range.mp hl).le
  have hp := slice_zone hu hc z.1
  have hq := slice_zone hv hc y.1
  change _ ≤ 2*C*exp η*exp (-η*R)
  rw [mul_assoc,← exp_add,show η + -η*R = -η*(R-1) by ring]
  by_cases hR : 1 ≤ R
  · have hf : Fits N M (R-1) := Or.inr ⟨by linarith only [hz.1],by linarith only [hy.1]⟩
    exact (hd hp hq (sub_nonneg.mpr hR) hf (slice_match he hR c)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)
  have ha : |slabRoot c U z l| ≤ C := by
    rw [← Real.norm_eq_abs]; exact (hj hp z.2).value
  have hb : |slabRoot c V y l| ≤ C := by
    rw [← Real.norm_eq_abs]; exact (hj hq y.2).value
  exact (abs_sub _ _).trans ((add_le_add ha hb).trans ((two_mul C).symm.le.trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hη.le) (by linarith))))))

end KS.Microscopic.Path
