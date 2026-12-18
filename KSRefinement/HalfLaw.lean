import KSRefinement.TorusCut

/-!
# Reflection input at a vertex plane of the original fine torus

For any finite family of measurable events supported on a closed
half, the matrix of reflected intersections is a limit of Gram
matrices. The auxiliary spaces and measures can depend on the plane,
the family and the approximation index. The hypothesis is stated
before choosing any blocking, cutoff or tile events.
-/

noncomputable section
namespace KS
open Axial Cover Grid Binary MeasureTheory Filter Topology

namespace Plane
variable {N T : ℕ} (P : Plane)

def zone (N T : ℕ) : Set Site :=
  {x | ∃ q : ℤ, 0 ≤ x P.dir-P.atCoord-(Grid.length N T P.dir:ℤ)*q ∧
    2*(x P.dir-P.atCoord-(Grid.length N T P.dir:ℤ)*q) ≤ (Grid.length N T P.dir:ℤ)}

def Supported (A : Set (SpaceTime N T)) :=
  ∀ U V : SpaceTime N T, Agree (P.zone N T) (lift U) (lift V) → (U ∈ A ↔ V ∈ A)

structure Gram (μ : Measure (SpaceTime N T)) {I : Type} (A : I → Set (SpaceTime N T)) where
  X : ℕ → Type
  [meas : ∀ k, MeasurableSpace (X k)]
  ν : ∀ k, Measure (X k)
  f : ∀ k, I → X k → ℝ
  integrable : ∀ k i j, Integrable (fun x => f k i x * f k j x) (ν k)
  limit : ∀ i j, Tendsto (fun k => ∫ x, f k i x * f k j x ∂ν k)
    atTop (𝓝 (μ.real (A i ∩ P.onGrid ⁻¹' A j)))

attribute [instance] Gram.meas

def Positive (μ : Measure (SpaceTime N T)) : Prop :=
  ∀ P : Plane, ∀ {I : Type} [Fintype I] (A : I → Set (SpaceTime N T)),
    (∀ i, MeasurableSet (A i)) → (∀ i, P.Supported (A i)) → Nonempty (P.Gram μ A)

end Plane
namespace Reflection.Faces.Cut
open scoped Classical

variable {N T : ℕ} {I : Type} {G : Faces I} (C : G.Cut)
  (E : I → Bool → Set (SpaceTime N T))

def halfEvent (w : I → Bool) : Set (SpaceTime N T) :=
  {U | ∀ i, C.side i = true → U ∈ E i (w i)}

theorem split_eq (P : Plane) (he : ∀ i, C.side i = true → ∀ b, P.onGrid ⁻¹' E i b = E (C.mirror i) b)
    (w : I → Bool) :
    C.halfEvent E (C.left w) ∩ P.onGrid ⁻¹' C.halfEvent E (C.right w) =
      {U | ∀ i, U ∈ E i (w i)} := by
  have hh (U : SpaceTime N T) (i : I) (hi : C.side i = true) (b : Bool) :
      P.onGrid U ∈ E i b ↔ U ∈ E (C.mirror i) b :=
    Set.ext_iff.mp (he i hi b) U
  ext U
  simp only [halfEvent,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_preimage]
  constructor
  · rintro ⟨hl,hr⟩ i
    cases h : C.side i
    · have hi : C.side (C.mirror i) = true := by rw [C.flip,h]; rfl
      have hx := (hh U _ hi _).mp (hr _ hi)
      simpa only [right,ite_eq_left hi,C.invol] using hx
    simpa only [left,ite_eq_left h] using hl i h
  intro h
  constructor
  · intro i hi
    rw [left,ite_eq_left hi]
    exact h _
  intro i hi
  rw [right,ite_eq_left hi,hh U i hi]
  exact h _

variable [Fintype I]

theorem half_measurable (hm : ∀ i b, MeasurableSet (E i b)) (w : I → Bool) :
    MeasurableSet (C.halfEvent E w) := by
  simp only [halfEvent,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hm i _

omit [Fintype I] in
theorem half_supported (P : Plane) (hs : ∀ i, C.side i = true → ∀ b, P.Supported (E i b))
    (w : I → Bool) : P.Supported (C.halfEvent E w) := by
  intro U V h
  exact ⟨fun hu i hi => (hs i hi _ U V h).mp (hu i hi),
    fun hv i hi => (hs i hi _ U V h).mpr (hv i hi)⟩

theorem kernel {μ : Measure (SpaceTime N T)} (hμ : Plane.Positive μ)
    (P : Plane) (hm : ∀ i b, MeasurableSet (E i b))
    (hs : ∀ i, C.side i = true → ∀ b, P.Supported (E i b))
    (he : ∀ i, C.side i = true → ∀ b, P.onGrid ⁻¹' E i b = E (C.mirror i) b) :
    Nonempty (C.Kernel (fun w => μ.real {U | ∀ i, U ∈ E i (w i)})) := by
  obtain ⟨H⟩ := hμ P (C.halfEvent E) (C.half_measurable E hm) (C.half_supported E P hs)
  refine ⟨⟨H.X,H.ν,H.f,fun k w => H.integrable _ _ _,fun w => ?_⟩⟩
  rw [← C.split_eq E P he]
  exact H.limit _ _

end Reflection.Faces.Cut
end KS
