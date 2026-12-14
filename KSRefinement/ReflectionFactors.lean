import KSRefinement.LinkProbability

/-!
# Compact integral representations for reflected products

A positive-side function is allowed to depend on all separating
links. An auxiliary probability space keeps track of variables
already integrated out. Products use independent auxiliary variables.
-/

noncomputable section
namespace KS.RP
open MeasureTheory Function

structure Law where
  X : Type
  [top : TopologicalSpace X]
  [meas : MeasurableSpace X]
  [borel : BorelSpace X]
  [compact : CompactSpace X]
  [second : SecondCountableTopology X]
  [t2 : T2Space X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]

attribute [instance] Law.top Law.meas Law.borel Law.compact Law.second Law.t2 Law.prob

def Law.prod (A B : Law) : Law where
  X := A.X × B.X
  μ := A.μ.prod B.μ

def Law.point : Law where
  X := Unit
  μ := Measure.dirac ()

structure Mirror (X : Type) [TopologicalSpace X] where
  θ : X → X
  cont : Continuous θ
  rel : X → X → Prop
  refl : ∀ x, rel x x

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Mirror.prod (C : Mirror X) (D : Mirror Y) : Mirror (X × Y) where
  θ p := (C.θ p.1,D.θ p.2)
  cont := (C.cont.comp continuous_fst).prodMk (D.cont.comp continuous_snd)
  rel p q := C.rel p.1 q.1 ∧ D.rel p.2 q.2
  refl _ := ⟨C.refl _,D.refl _⟩

structure Factor (C : Mirror X) (F : X → ℝ) where
  A : Law
  f : X → A.X → ℝ
  cont : Continuous (uncurry f)
  local_eq : ∀ x y, C.rel x y → ∀ a, f x a = f y a
  eq : ∀ x, F x = ∫ a, f x a * f (C.θ x) a ∂A.μ

def Factors (C : Mirror X) (F : X → ℝ) := Nonempty (Factor C F)

namespace Factors
variable {C : Mirror X} {D : Mirror Y} {F H : X → ℝ}

theorem pair {f : X → ℝ} (hc : Continuous f) (hl : ∀ x y, C.rel x y → f x = f y)
    (he : ∀ x, F x = f x * f (C.θ x)) : Factors C F := by
  refine ⟨⟨Law.point,fun x _ => f x,hc.comp continuous_fst,fun x y h _ => hl x y h,?_⟩⟩
  intro x
  simp [he,Measure.real_def]

theorem one (C : Mirror X) : Factors C (fun _ => 1) :=
  pair (f := fun _ => 1) continuous_const (fun _ _ _ => rfl) (fun _ => (one_mul _).symm)

theorem comp (h : Factors C F) {g : Y → X} (hc : Continuous g)
    (hl : ∀ x y, D.rel x y → C.rel (g x) (g y)) (he : ∀ x, g (D.θ x) = C.θ (g x)) :
    Factors D (fun x => F (g x)) := by
  obtain ⟨A⟩ := h
  refine ⟨⟨A.A,fun x => A.f (g x),A.cont.comp
    ((hc.comp continuous_fst).prodMk continuous_snd),fun x y h => A.local_eq _ _ (hl x y h),?_⟩⟩
  intro x
  simp only [A.eq,he]

theorem mul (h : Factors C F) (k : Factors C H) : Factors C (fun x => F x * H x) := by
  obtain ⟨A⟩ := h
  obtain ⟨B⟩ := k
  let Z := A.A.prod B.A
  let f : X → Z.X → ℝ := fun x z => A.f x z.1 * B.f x z.2
  have hc : Continuous (uncurry f) :=
    (A.cont.comp (continuous_fst.prodMk continuous_snd.fst)).mul
      (B.cont.comp (continuous_fst.prodMk continuous_snd.snd))
  refine ⟨⟨Z,f,hc,fun x y h z => congrArg₂ (· * ·) (A.local_eq _ _ h _) (B.local_eq _ _ h _),?_⟩⟩
  intro x
  rw [A.eq,B.eq,← integral_prod_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun _ => mul_mul_mul_comm _ _ _ _)

theorem product {I : Type} (s : Finset I) {f : I → X → ℝ} (h : ∀ i, Factors C (f i)) :
    Factors C (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one C
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

end Factors
end KS.RP
