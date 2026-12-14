import KSRefinement.LinkReflection

/-!
# Reindexing compact link groups before cutting

A chart gives names to the individual coordinates. No assumption
of independence is needed beyond normalized product Haar measure.
-/

noncomputable section
namespace KS.RP
open Wilson MeasureTheory Function

structure Chart (X I : Type) [TopologicalSpace X] [Group X] where
  read : X → I → SU2
  pack : (I → SU2) → X
  cont : Continuous read
  cont_back : Continuous pack
  read_pack : ∀ U, read (pack U) = U
  pack_read : ∀ U, pack (read U) = U
  mul : ∀ U V, read (U * V) = read U * read V

namespace Chart
variable {X I : Type} [TopologicalSpace X] [Group X] (E : Chart X I)

theorem inj : Injective E.read := LeftInverse.injective E.pack_read

theorem mul_pack (U V : I → SU2) : E.pack (U*V) = E.pack U * E.pack V := by
  apply E.inj
  rw [E.mul,E.read_pack,E.read_pack,E.read_pack]

def mirror (C : Cut I) : Mirror X where
  θ x := E.pack (C.reflect (E.read x))
  cont := E.cont_back.comp (C.cont_reflect.comp E.cont)
  rel x y := C.mirror.rel (E.read x) (E.read y)
  refl _ := C.mirror.refl _

theorem read_reflect (C : Cut I) (x : X) :
    E.read ((E.mirror C).θ x) = C.reflect (E.read x) := E.read_pack _

variable [Fintype I] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  [IsTopologicalGroup X] [SecondCountableTopology X] (μ : Measure X)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

omit [SecondCountableTopology X] in
theorem read_preserves : MeasurePreserving E.read μ (Cut.law I) :=
  haar_preserving _ _ E.cont (fun U => ⟨_,E.read_pack U⟩) E.mul

omit [SecondCountableTopology X] in
theorem pack_preserves : MeasurePreserving E.pack (Cut.law I) μ :=
  haar_preserving _ _ E.cont_back (fun U => ⟨_,E.pack_read U⟩) E.mul_pack

def glue (C : Cut I) : Glue (E.mirror C) μ where
  fill b u := E.pack (C.fill (E.read b) (E.read u))
  fill_cont := E.cont_back.comp (C.cont_fill.comp
    ((E.cont.comp continuous_fst).prodMk (E.cont.comp continuous_snd)))
  sew p := E.pack (C.sew (E.read p.1,E.read p.2.1,E.read p.2.2))
  preserves := (E.pack_preserves μ).comp (C.glue.preserves.comp
    ((E.read_preserves μ).prod ((E.read_preserves μ).prod (E.read_preserves μ))))
  left b u v := by
    change C.mirror.rel (E.read (E.pack _)) (E.read (E.pack _))
    rw [E.read_pack,E.read_pack]
    exact C.sew_left _ _ _
  right b u v := by
    change C.mirror.rel (E.read ((E.mirror C).θ (E.pack _))) (E.read (E.pack _))
    rw [E.read_reflect,E.read_pack,E.read_pack]
    exact C.sew_right _ _ _

end Chart
end KS.RP
