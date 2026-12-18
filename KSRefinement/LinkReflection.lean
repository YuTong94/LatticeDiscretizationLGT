import KSRefinement.ReflectionGlue

/-!
# Cutting an array of independent Haar links

Reflection permutes oriented edges and inverts those parallel to
the normal. Every edge belonging to both closed halves is fixed
pointwise with its orientation.
-/

noncomputable section
namespace KS.RP
open Wilson MeasureTheory Function
open scoped Classical

structure Cut (I : Type) where
  σ : I → I
  twice : Involutive σ
  rev : I → Prop
  back : ∀ i, rev (σ i) ↔ rev i
  side : I → Prop
  boundary : ∀ i, side i → side (σ i) → σ i = i ∧ ¬rev i

namespace Cut
variable {I : Type} (C : Cut I)

def flip (i : I) (u : SU2) := if C.rev i then u⁻¹ else u

def reflect (U : I → SU2) (i : I) := C.flip i (U (C.σ i))

theorem flip_twice (i : I) (u : SU2) : C.flip i (C.flip (C.σ i) u) = u := by
  by_cases h : C.rev i <;> simp [flip,C.back,h]

theorem twice_reflect (U : I → SU2) : C.reflect (C.reflect U) = U := by
  funext i
  simp only [reflect,C.twice i,C.flip_twice]

theorem cont_flip (i : I) : Continuous (C.flip i) := by
  unfold flip
  by_cases h : C.rev i
  · simp only [h,ite_true]; exact continuous_inv
  simp only [h,ite_false]; exact continuous_id

theorem cont_reflect : Continuous C.reflect :=
  continuous_pi fun i => (C.cont_flip i).comp (continuous_apply _)

def mirror : Mirror (I → SU2) where
  θ := C.reflect
  cont := C.cont_reflect
  rel U V := ∀ i, C.side i → U i = V i
  refl _ _ _ := rfl

def fill (b u : I → SU2) (i : I) := if C.side (C.σ i) then b i else u i

def join (p : (I → SU2) × (I → SU2) × (I → SU2)) (i : I) :=
  if C.side i then C.fill p.1 p.2.1 i else p.2.2 i

def sew (p : (I → SU2) × (I → SU2) × (I → SU2)) :=
  C.join (p.1,p.2.1,C.reflect p.2.2)

theorem sew_left (b u v : I → SU2) : C.mirror.rel (C.sew (b,u,v)) (C.fill b u) := by
  intro i hi
  exact ite_eq_left hi

theorem sew_right (b u v : I → SU2) :
    C.mirror.rel (C.reflect (C.sew (b,u,v))) (C.fill b v) := by
  intro i hi
  by_cases h : C.side (C.σ i)
  · obtain ⟨he,hr⟩ := C.boundary i hi h
    simp only [reflect,he,flip,ite_eq_right hr,sew,join,fill,ite_eq_left hi]
  simp only [reflect,sew,join,ite_eq_right h,C.twice i,C.flip_twice,fill]

theorem cont_fill : Continuous (uncurry C.fill) := by
  refine continuous_pi fun i => ?_
  by_cases h : C.side (C.σ i)
  · simp only [uncurry,fill,ite_eq_left h]; exact (continuous_apply _).comp continuous_fst
  simp only [uncurry,fill,ite_eq_right h]; exact (continuous_apply _).comp continuous_snd

theorem cont_join : Continuous C.join := by
  refine continuous_pi fun i => ?_
  by_cases h : C.side i
  · simp only [join,ite_eq_left h]
    exact (continuous_apply i).comp (C.cont_fill.comp
      (continuous_fst.prodMk continuous_snd.fst))
  simp only [join,ite_eq_right h]
  exact (continuous_apply _).comp continuous_snd.snd

variable [Fintype I]

def law (I : Type) [Fintype I] := Measure.pi (fun _ : I => linkHaar)

instance prob : IsProbabilityMeasure (law I) := Measure.pi.instIsProbabilityMeasure _

instance left : (law I).IsMulLeftInvariant := by unfold law; infer_instance

theorem reflect_preserves : MeasurePreserving C.reflect (law I) (law I) := by
  have hp : MeasurePreserving (fun U : I → SU2 => U ∘ C.σ) (law I) (law I) := by
    apply haar_preserving _ _ (continuous_pi fun i => continuous_apply _)
    · intro U
      exact ⟨U ∘ C.σ,funext fun i => congrArg U (C.twice i)⟩
    exact fun _ _ => rfl
  have hi (i : I) : MeasurePreserving (C.flip i) linkHaar linkHaar := by
    unfold flip
    by_cases h : C.rev i
    · simp only [ite_eq_left h]; exact ⟨measurable_inv,Measure.map_inv_eq_self linkHaar⟩
    simp only [ite_eq_right h]; exact MeasurePreserving.id _
  exact (measurePreserving_pi _ _ hi).comp hp

set_option synthInstance.maxSize 1024 in
theorem join_preserves : MeasurePreserving C.join
    ((law I).prod ((law I).prod (law I))) (law I) := by
  apply haar_preserving _ _ C.cont_join
  · intro U
    exact ⟨(U,U,U),funext fun i => by simp [join,fill]⟩
  intro x y
  funext i
  simp only [join,fill,Prod.fst_mul,Prod.snd_mul,Pi.mul_apply]
  split_ifs <;> rfl

def glue : Glue C.mirror (law I) where
  fill := C.fill
  fill_cont := C.cont_fill
  sew := C.sew
  preserves := C.join_preserves.comp ((MeasurePreserving.id _).prod
    ((MeasurePreserving.id _).prod C.reflect_preserves))
  left := C.sew_left
  right := C.sew_right

end Cut
end KS.RP
