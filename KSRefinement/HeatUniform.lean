import KSRefinement.WithFailure

/-!
# A single exceptional set for all spatial sites and heat times
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson NormedSpace Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
variable {N : ℕ} [NeZero N] {u v t : ℝ}


abbrev Direction := Option (Fin 2 × Bool)

def direction (N : ℕ) : Direction → List (Vertex N)
  | none => []
  | some (i,true) => [axis i]
  | some (i,false) => [-axis i]

omit [NeZero N] in
theorem direction_valid (N : ℕ) (i : Direction) :
    Steps (direction N i) ∧ (direction N i).length ≤ 1 := by
  rcases i with _|⟨j,_|_⟩
  · exact ⟨Steps.nil,Nat.zero_le _⟩
  · exact ⟨Steps.nil.cons (step_neg _),le_rfl⟩
  exact ⟨Steps.nil.cons (step_axis _),le_rfl⟩

omit [NeZero N] in
theorem direction_cover {l : List (Vertex N)} (hl : Steps l) (hd : l.length ≤ 1) :
    ∃ i, direction N i = l := by
  rcases l with _|⟨a,_|⟨b,l⟩⟩
  · exact ⟨none,rfl⟩
  · obtain ⟨i,h|h⟩ := hl a (by simp)
    · exact ⟨some (i,true),by rw [h]; rfl⟩
    exact ⟨some (i,false),by rw [h]; rfl⟩
  simp at hd

def Control (f : Field N) (α M : ℝ) :=
  ∀ l : List (Vertex N), Steps l → l.length ≤ 1 → ∀ u ∈ Set.Icc (0:ℝ) 1,
    length N u ^ (α+l.length) * ‖evolve l u f‖ ≤ M

theorem Control.value {f : Field N} {α M : ℝ} (h : Control f α M)
    (hu : u ∈ Set.Icc (0:ℝ) 1) : length N u ^ α * ‖heat N u f‖ ≤ M := by
  simpa only [List.length_nil,Nat.cast_zero,add_zero,evolve_nil] using h [] Steps.nil
    (by simp) u hu

theorem Control.gradient {f : Field N} {α M : ℝ} (h : Control f α M)
    {a : Vertex N} (ha : step a) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    length N u ^ (α+1) * ‖diff a (heat N u f)‖ ≤ M := by
  simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_one,evolve_cons,evolve_nil,
    ContinuousLinearMap.mul_apply] using h [a] (Steps.nil.cons ha) le_rfl u hu

end KS.SpatialHeat

namespace KS.Tile.Route
open SpatialHeat Maximal Real
variable {N T n j k m : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {e : R.Readout j} {F : R.Inputs → R.Conn j} {α b M : ℝ}

theorem Readout.Tests.uniform (h : e.Tests F m α b) (hm : 300 ≤ m) (hc : Continuous F)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hp : 0 < M) (hb : 8192*fiveCost*b ≤ M) :
    WithFailure R.joint (5*exp (-(m:ℝ)))
      (fun x => Control (e.pick (F x)) (α+1/100) M) := by
  have hi (i : Direction) := (h.maximum hm hc ha ha' (direction_valid (R.width j) i).1
    (direction_valid _ _).2).outside (e.maximum_continuous hc ha _) hp (by linarith only [hb])
  have hall := WithFailure.all hi
  rw [show Fintype.card Direction = 5 by decide,Nat.cast_ofNat] at hall
  refine hall.imp ?_
  intro x hx l hl hd u hu
  obtain ⟨i,rfl⟩ := direction_cover hl hd
  rw [add_right_comm α]
  exact (e.maximum_le F ha _ hu x).trans (hx i)

end KS.Tile.Route
