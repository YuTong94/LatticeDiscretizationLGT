import KSRefinement.TileEnergy

/-!
# Periodic tilings at the retained dyadic levels

A level i ≥ 5 gives side counts divisible by 32 even if the original
side counts have odd factors. The tilings use cubes of side 8. Each
supercell has eight tiles, and all supercell counts are even.
-/

noncomputable section
namespace KS.Tile
open Grid Cover Binary Trial Axial Chessboard

def phase : Fin 8 ≃ Phase :=
  (Fintype.equivFinOfCardEq (by simp [Phase,Child,Fintype.card_fun])).symm

structure Layout (N T : ℕ) where
  i : ℕ
  high : 5 ≤ i

namespace Layout
variable {N T : ℕ} (L : Layout N T)

def space := N*2^(L.i-5)
def time := T*2^(L.i-5)

theorem sides (M : ℕ) : M*2^L.i = M*2^(L.i-5)*4*8 := by
  rw [mul_assoc,show 4*8 = (2:ℕ)^5 by decide,mul_assoc,← pow_add,Nat.sub_add_cancel L.high]

theorem width : N*2^L.i = L.space*4*8 := L.sides _
theorem height : T*2^L.i = L.time*4*8 := L.sides _

abbrev Tiles := Point (L.space*4) (L.time*4)
abbrev Cells := Point (L.space*2) (L.time*2)
def m := (L.time*2)*(L.space*2)*(L.space*2)

instance [NeZero N] : NeZero L.space := by unfold space; infer_instance
instance [NeZero T] : NeZero L.time := by unfold time; infer_instance

variable [NeZero N] [NeZero T]

theorem card_tiles : Fintype.card L.Tiles = 8*L.m := by
  rw [Grid.count,m]
  ring

theorem card_cells : Fintype.card L.Cells = L.m := Grid.count _ _

theorem positive : 0 < L.m := by rw [← L.card_cells]; exact Fintype.card_pos

def index : Fin (8*L.m) ≃ L.Tiles := (Fintype.equivFinOfCardEq L.card_tiles).symm
def cellIndex : Fin L.m ≃ L.Cells := (Fintype.equivFinOfCardEq L.card_cells).symm

def V (n : ℕ) (U : States N T n) := lift (endpoint N T n L.i U)

theorem V_eq {n : ℕ} (h : L.i ≤ n) (U : States N T n) :
    L.V n U = raw^[n-L.i] (lift U) := lift_endpoint h U

omit [NeZero N] [NeZero T] in
theorem periodic (n : ℕ) (U : States N T n) : Repeats (L.space*4*8) (L.time*4*8) (L.V n U) := by
  rw [← L.width,← L.height]
  exact repeats _

set_option synthInstance.maxSize 512 in
theorem measurable_V (n : ℕ) : Measurable (L.V n) :=
  continuous_lift.measurable.comp (measurable_endpoint _ _ _ _)

def event (n : ℕ) (d : ℝ) (a : Fin 8) (j : Fin (8*L.m)) : Set (States N T n) :=
  L.V n ⁻¹' bad d (corner (phase a) (L.index j))

def regular (n : ℕ) (d : ℝ) : Set (States N T n) := L.V n ⁻¹' good d

theorem event_measurable (n : ℕ) (d : ℝ) (a : Fin 8) (j : Fin (8*L.m)) :
    MeasurableSet (L.event n d a j) := (L.measurable_V n) (measurable_bad _ _)

theorem regular_measurable (n : ℕ) (d : ℝ) :
    MeasurableSet (L.regular n d) := (L.measurable_V n) (measurable_good _)

theorem all_measurable (n : ℕ) (d : ℝ) (a : Fin 8) :
    MeasurableSet (allTiles (L.event n d a)) := by
  simp only [allTiles,Set.setOf_forall]
  exact MeasurableSet.iInter (L.event_measurable n d a)

theorem failure (n : ℕ) {d : ℝ} (hd : 0 < d) :
    (L.regular n d)ᶜ = ⋃ a, ⋃ j, L.event n d a j := by
  ext U
  simp only [regular,Set.mem_compl_iff,Set.mem_preimage,event,Set.mem_iUnion]
  rw [cover_iff hd (L.periodic n U)]
  constructor
  · rintro ⟨a,z,hz⟩
    obtain ⟨b,rfl⟩ := phase.surjective a
    obtain ⟨t,rfl⟩ := L.index.surjective z
    exact ⟨b,t,hz⟩
  rintro ⟨b,t,ht⟩
  exact ⟨phase b,L.index t,ht⟩

theorem energy (n : ℕ) (d : ℝ) (a : Fin 8) (U : States N T n)
    (h : U ∈ allTiles (L.event n d a)) :
    d * ((8*L.m : ℕ):ℝ) ≤ W (endpoint N T n L.i U) := by
  have hh (z : L.Tiles) : L.V n U ∈ bad d (corner (phase a) z) := by
    obtain ⟨j,rfl⟩ := L.index.surjective z
    exact h j
  have hh' := disseminated (L.periodic n U) hh
  rw [L.card_tiles] at hh'
  change d * _ ≤ totalCost (N*2^L.i) (T*2^L.i) (L.V n U)
  simp only [L.width,L.height]
  exact hh'

omit [NeZero N] [NeZero T] in
theorem vertices : N*2^L.i * (N*2^L.i) * (T*2^L.i) = 8^3 * (8*L.m) := by
  rw [L.width,L.height,m]
  ring

end Layout
end KS.Tile
