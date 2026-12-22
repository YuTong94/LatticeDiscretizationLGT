import KSRefinement.PlacedPlane

/-!
# A chessboard estimate for local events in a periodic tiling

A pair of event families can be used as the two labels. Each family
must fit the same closed cubes and transform correctly under their
face reflections. The labels may depend on different blocking levels.
-/

noncomputable section
namespace KS.Torus
open Grid Cover Binary MeasureTheory Reflection

variable {N T M L s : ℕ} {v : Site}

/-- The events on different tiles are reflected copies. -/
structure Pattern (v : Site) (s : ℕ) (A : Point M L → Set (SpaceTime N T)) : Prop where
  measurable : ∀ z, MeasurableSet (A z)
  depends : ∀ z U V, Agree (Tile.cube (v+s • site z) 0 s) (lift U) (lift V) →
    (U ∈ A z ↔ V ∈ A z)
  copies : ∀ (P : Plane) z, (P.placed v s).onGrid ⁻¹' A z = A (P.send 1 z)

theorem trivial_pattern (v : Site) (s : ℕ) :
    Pattern v s (fun _ : Point M L => (Set.univ : Set (SpaceTime N T))) :=
  ⟨fun _ => MeasurableSet.univ,fun _ _ _ _ => Iff.rfl,fun _ _ => rfl⟩

variable [NeZero M] [NeZero L] {I : Type} [Fintype I] {μ : Measure (SpaceTime N T)}

theorem patterns (hμ : Plane.Positive μ) (h : EvenSizes M L)
    (hn : N = M*s) (ht : T = L*s) (e : I ≃ Point M L)
    (A : Bool → Point M L → Set (SpaceTime N T)) (ha : ∀ b, Pattern v s (A b)) :
    Board (fun w : I → Bool => μ.real {U | ∀ i, U ∈ A (w i) (e i)}) := by
  apply board e h
  intro P
  apply (cut e P h).kernel (fun i b => A b (e i)) hμ (P.placed v s)
  · exact fun i b => (ha b).measurable _
  · intro i hi b U V hUV
    exact (ha b).depends _ _ _ (hUV.mono (into_zone h hn ht v P hi))
  intro i _ b
  rw [(ha b).copies]
  simp [cut,Plane.perm]

theorem pair (hμ : Plane.Positive μ) (h : EvenSizes M L)
    (hn : N = M*s) (ht : T = L*s) (e : I ≃ Point M L)
    {A B : Point M L → Set (SpaceTime N T)} (ha : Pattern v s A) (hb : Pattern v s B) :
    Board (fun w : I → Bool => μ.real {U | ∀ i, U ∈ (if w i then B (e i) else A (e i))}) := by
  let D := fun b : Bool => if b then B else A
  have hd (b) : Pattern v s (D b) := by cases b; exact ha; exact hb
  simpa only [D,ite_apply] using patterns hμ h hn ht e D hd

theorem single (hμ : Plane.Positive μ) (h : EvenSizes M L)
    (hn : N = M*s) (ht : T = L*s) (e : I ≃ Point M L)
    {A : Point M L → Set (SpaceTime N T)} (ha : Pattern v s A) :
    Board (fun w : I → Bool => μ.real {U | ∀ i, w i = true → U ∈ A (e i)}) := by
  have hh := pair hμ h hn ht e (trivial_pattern v s) ha
  convert hh using 1
  funext w
  congr 1
  ext U
  simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun i => by cases hw : w i <;> simp

end KS.Torus
