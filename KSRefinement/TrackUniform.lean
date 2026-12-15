import KSRefinement.TrackFaceDecay

/-!
# Uniform microscopic heat test for the solved characteristic

The duration threshold and constants are common to every spatial
period. To identify the microscopic trial law one now needs the
rooted Taylor identification of the six explicit energies.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Filter Topology Set Real Finset Metric Function Decay Smooth
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N M : ℕ} [NeZero N] [NeZero M] {x z : Vertex N} {y w : Vertex M}
  {p : Data N} {q : Data M} {R r s t A B C D η θ β : ℝ} {n k : ℕ}
  {e l : Link N} {i : Fin 2} {j : Fin 3}
variable {a b : Plane}
variable {F G : SiteFn}

def siteFace : SiteFn := fun _ _ x => faceTerm x

theorem face_local : Local siteFace := by
  constructor
  · intro r _ n
    exact ⟨max 1 (faceTermCost n),le_max_left ..,fun _ _ _ hp x =>
      (hp.within.faceTerm_jet n x).mono (le_max_right ..)⟩
  intro r _
  refine ⟨pathRate,256*planeCost,pathRate_pos,by linarith only [planeCost_lower],?_⟩
  intro N M _ _ x y p q R hp hq hR _ hm
  exact hm.correction_change hp.within hq.within hR

theorem face_regular : RegularSites siteFace :=
  fun _ _ x _ hp n => (hp.domain.faceTerm_jet n x).smooth

theorem correction_columns : ∃ C, 1 ≤ C ∧
    ∀ (N : ℕ) [NeZero N], Columns (phaseCorrection (N := N)) C := by
  obtain ⟨C,hc,hh⟩ := face_local.core_columns face_regular
  refine ⟨C,hc,?_⟩
  intro N _ p hp e
  have he : phaseCorrection =ᶠ[𝓝 p] sumSites siteFace N :=
    hp.safe.domain.eventually.mono fun _ hv => hv.correction_sum
  refine (hh N hp e).congr ?_
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  rw [column,column,Filter.EventuallyEq.fderiv_eq hy]

theorem estimates : ∃ C, AllPeriods C := by
  obtain ⟨A,ha,hA⟩ := correction_columns
  obtain ⟨B,_,hB⟩ := normalized_finite 4
  exact ⟨max A B,fun N _ => ⟨ha.trans (le_max_left ..),
    fun _ hp e => (hA N hp e).mono (le_max_left ..),
    fun n hn _ hp e => (hB N n hn hp e).mono (le_max_right ..)⟩⟩

theorem uniform_test : ∃ d D : ℝ, Cube.LinkBox d ∧ 0 ≤ D ∧
    ∀ (N : ℕ) [NeZero N] (U : Config N) (c : ℝ), c ≤ radius →
      (fields U).Bounds U 4 D d c (phaseSlope U) (coeffSlope U) := by
  obtain ⟨C,h⟩ := estimates
  obtain ⟨d,hd,hw⟩ := small_box
  exact ⟨d,8*C,hw,by linarith only [(h 1).lower],fun N _ U _ ht => (h N).test U hd ht⟩

theorem uniform : ∃ d D : ℝ, Cube.LinkBox d ∧ 0 ≤ D ∧
    ∀ (N T : ℕ) [NeZero N] [NeZero T] (P : PhysicalParameters N), P.aspect T ≤ radius →
      WKB.Uniform P T d D (mesh N) := by
  obtain ⟨C,h⟩ := estimates
  obtain ⟨d,hd,hw⟩ := small_box
  exact ⟨d,8*C,hw,by linarith only [(h 1).lower],fun _ T _ _ P ht => h.uniform P T hd ht⟩

open Tile Trial Block in
theorem start_of_identification :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {N T : ℕ} [NeZero N] [NeZero T] {P : PhysicalParameters N}
      {μ : ℝ} {v : Jets}, P.aspect T ≤ c₀ → 0 < μ →
        WKB.Identified P T μ v (mesh N) → Start P T μ v := by
  obtain ⟨C,h⟩ := estimates
  exact h.start

end KS.Microscopic.Path
