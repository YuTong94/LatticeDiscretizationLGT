import KSRefinement.GaugeIntervals

/-!
# Minimal cells in the periodic skeleton

Every vertex lies in the relative interior of its minimal cell.
On the boundary the dimension drops. Every lattice edge is contained
in the minimal cell of one of its endpoints, because consecutive
integers cannot both be cuts of a row.
-/
noncomputable section
namespace KS.Gauge
open Wilson Cover Axial
open scoped Classical NNReal
variable {m K : ℕ} {a b x y z w : Site} {s A B δ : ℝ}

structure Tiling where
  row : Fin 3 → Row

namespace Tiling

variable (D : Tiling)

def offset (z : Site) : Site := fun i => (D.row i).offset (z i)
def origin (z : Site) := z - D.offset z
def span (z : Site) : Site := fun i => (D.row i).span (z i)

def active (z : Site) := Finset.univ.filter fun i => 0 < D.span z i
def dim (z : Site) := (D.active z).card

theorem dim_le (z : Site) : D.dim z ≤ 3 :=
  (Finset.card_le_univ _).trans (by simp)

theorem mem_active {i : Fin 3} : i ∈ D.active z ↔ 0 < D.span z i := by
  simp [active]

theorem shape (hd : ∀ i, ((D.row i).ℓ:ℝ) = s) (z : Site) : Shape s (D.span z) := by
  intro i
  rw [← hd i]
  rcases (D.row i).position (z i) with h|h
  · exact Or.inl h.1
  refine Or.inr ⟨Int.cast_le.mpr h.1,?_⟩
  unfold span
  exact_mod_cast h.2.1

theorem offset_mem (z : Site) : D.offset z ∈ Set.Icc 0 (D.span z) := by
  constructor <;> intro i <;> simp only [Pi.zero_apply,offset,span] <;>
    rcases (D.row i).position (z i) with h|h <;> omega

theorem base (z : Site) : D.origin z + D.offset z = z := sub_add_cancel ..

theorem location (hx : x ∈ Set.Icc 0 (D.span z)) (i : Fin 3) :
    D.span (D.origin z + x) i = 0 ∧ D.offset (D.origin z + x) i = 0 ∧
      (x i = 0 ∨ x i = D.span z i) ∨
    D.span (D.origin z + x) i = D.span z i ∧ D.offset (D.origin z + x) i = x i ∧
      0 < x i ∧ x i < D.span z i :=
  (D.row i).on_side (z i) (hx.1 i) (hx.2 i)

theorem dim_rim (hx : x ∈ rim (D.span z)) : D.dim (D.origin z + x) < D.dim z := by
  apply Finset.card_lt_card
  obtain ⟨h,i,hi,hi'⟩ := hx
  constructor
  · intro j hj
    rw [D.mem_active] at hj ⊢
    rcases D.location h j with hh|hh <;> omega
  intro hle
  have hj := (D.mem_active).mp (hle ((D.mem_active).mpr hi))
  rcases D.location h i with hh|hh <;> omega

theorem interior (hx : x ∈ Set.Icc 0 (D.span z)) (hh : x ∉ rim (D.span z)) :
    D.origin (D.origin z + x) = D.origin z ∧ D.offset (D.origin z + x) = x ∧
      D.span (D.origin z + x) = D.span z := by
  have he (i : Fin 3) : D.offset (D.origin z + x) i = x i ∧
      D.span (D.origin z + x) i = D.span z i := by
    rcases D.location hx i with h|h
    · have hi : ¬ 0 < D.span z i := fun hi => hh ⟨hx,i,hi,h.2.2⟩
      have hl : 0 ≤ x i := hx.1 i
      have hu : x i ≤ D.span z i := hx.2 i
      omega
    exact ⟨h.2.1,h.1⟩
  have ho := funext fun i => (he i).1
  exact ⟨by rw [origin,ho,add_sub_cancel_right],ho,funext fun i => (he i).2⟩

theorem dim_eq (h : D.span z = D.span y) : D.dim z = D.dim y := by
  rw [dim,dim,active,active,h]

theorem step_forward {i : Fin 3} (hi : D.offset z i ≠ 0) :
    step (D.offset z) i ∈ Set.Icc 0 (D.span z) := by
  have hn : D.offset z i + 1 ≤ D.span z i := by
    unfold offset at hi
    unfold offset span
    rcases (D.row i).position (z i) with h|h <;> omega
  obtain ⟨hl,hu⟩ := D.offset_mem z
  constructor <;> intro j <;> simp only [step,Pi.add_apply,Pi.single_apply,Pi.zero_apply]
  · have h : 0 ≤ D.offset z j := hl j
    split <;> omega
  split
  · subst j; exact hn
  simpa using hu j

theorem step_backward {i : Fin 3} (hi : D.offset z i ≠ 0) :
    D.offset z - Pi.single i 1 ∈ Set.Icc 0 (D.span z) := by
  have hn : 1 ≤ D.offset z i := by
    have h : 0 ≤ D.offset z i := (D.offset_mem z).1 i
    omega
  obtain ⟨hl,hu⟩ := D.offset_mem z
  constructor <;> intro j <;> simp only [Pi.sub_apply,Pi.single_apply,Pi.zero_apply]
  · split
    · subst j; omega
    simpa using hl j
  have h : D.offset z j ≤ D.span z j := hu j
  split <;> omega

theorem contains_edge (x : Site) (i : Fin 3) :
    ∃ z, (z = x ∨ z = step x i) ∧ 0 < D.dim z ∧
      ∃ y ∈ Set.Icc 0 (D.span z), step y i ∈ Set.Icc 0 (D.span z) ∧ D.origin z + y = x := by
  have hd (z) (hi : D.offset z i ≠ 0) : 0 < D.dim z := by
    apply Finset.card_pos.mpr
    refine ⟨i,(D.mem_active).mpr ?_⟩
    have hl : 0 ≤ D.offset z i := (D.offset_mem z).1 i
    have hu : D.offset z i ≤ D.span z i := (D.offset_mem z).2 i
    omega
  by_cases h : D.offset x i = 0
  · have h' : D.offset (step x i) i ≠ 0 := by
      simpa only [offset,step,Pi.add_apply,Pi.single_eq_same] using
        (D.row i).separated (x i) h
    refine ⟨step x i,Or.inr rfl,hd _ h',_,D.step_backward h',?_,?_⟩
    · simp only [step,sub_add_cancel]
      exact D.offset_mem _
    rw [← add_sub_assoc,D.base,step,add_sub_cancel_right]
  exact ⟨x,Or.inl rfl,hd x h,_,D.offset_mem _,D.step_forward h,D.base _⟩

end Tiling
end KS.Gauge
