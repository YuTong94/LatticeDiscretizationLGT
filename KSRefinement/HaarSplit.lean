import KSRefinement.LinkReflection

/-!
# Independent Haar links after choosing a random frame

Use one product draw for the distinguished edges and a second draw
for the remaining edges. Conditional left and right translations of
the second draw preserve its law. This proves the joint statement,
retaining the original values on all the distinguished edges.
-/
noncomputable section
namespace KS.HaarSplit
open Wilson MeasureTheory RP.Cut
open scoped Classical

variable {I : Type} (D : I → Prop)
abbrev ArrayOn (I : Type) := I → SU2

def mix (p : ArrayOn I × ArrayOn I) (i : I) := if D i then p.1 i else p.2 i
theorem cont_mix : Continuous (mix D) := by
  refine continuous_pi fun i => ?_
  by_cases h : D i
  · simp only [mix,ite_eq_left h]
    exact (continuous_apply i).comp continuous_fst
  simp only [mix,ite_eq_right h]
  exact (continuous_apply i).comp continuous_snd

def update (L R : ArrayOn I → ArrayOn I) (x : ArrayOn I) :=
  mix D (x,L x * x * R x)

theorem cont_update {L R : ArrayOn I → ArrayOn I} (hl : Continuous L) (hr : Continuous R) :
    Continuous (update D L R) :=
  (cont_mix D).comp (continuous_id.prodMk ((hl.mul continuous_id).mul hr))

variable [Fintype I]

set_option synthInstance.maxSize 1024 in
theorem mix_preserves : MeasurePreserving (mix D) ((law I).prod (law I)) (law I) := by
  apply haar_preserving _ _ (cont_mix D)
  · intro x
    exact ⟨(x,x),funext fun i => by simp [mix]⟩
  intro x y
  funext i
  simp only [mix,Prod.fst_mul,Prod.snd_mul,Pi.mul_apply]
  split <;> rfl

theorem update_preserves {L R : ArrayOn I → ArrayOn I} (hl : Continuous L) (hr : Continuous R)
    (hd : ∀ x y, (∀ i, D i → x i = y i) → L x = L y ∧ R x = R y) :
    MeasurePreserving (update D L R) (law I) (law I) := by
  let g := fun x y : ArrayOn I => L x * y * R x
  have hc : Continuous (Function.uncurry g) :=
    ((hl.comp continuous_fst).mul continuous_snd).mul (hr.comp continuous_fst)
  have hg (x : ArrayOn I) : MeasurePreserving (g x) (law I) (law I) := by
    have ht (i : I) : MeasurePreserving (fun y => L x i * y * R x i) linkHaar linkHaar :=
      (measurePreserving_mul_right linkHaar (R x i)).comp
        (measurePreserving_mul_left linkHaar (L x i))
    exact measurePreserving_pi _ _ ht
  have hp := (MeasurePreserving.id (law I)).skew_product (g := g) hc.measurable
    (ae_of_all (law I) fun x => (hg x).map_eq)
  have he : update D L R ∘ mix D = mix D ∘ fun p => (p.1,g p.1 p.2) := by
    funext p i
    obtain ⟨ha,hb⟩ := hd (mix D p) p.1 (fun j h => ite_eq_left h)
    simp only [Function.comp_apply,update,g,ha,hb,mix,Pi.mul_apply]
    split <;> rfl
  refine ⟨(cont_update D hl hr).measurable,?_⟩
  rw [← (mix_preserves D).map_eq,Measure.map_map (cont_update D hl hr).measurable
    (mix_preserves D).measurable,he]
  exact ((mix_preserves D).comp hp).map_eq.trans (mix_preserves D).map_eq.symm

def free (x : ArrayOn I) (i : {j // ¬D j}) := x i

theorem free_preserves : MeasurePreserving (free D) (law I) (law {j // ¬D j}) := by
  apply haar_preserving _ _ (continuous_pi fun i => continuous_apply _)
  · intro x
    exact ⟨fun i => if h : D i then 1 else x ⟨i,h⟩,funext fun i => by simp [i.2]⟩
  exact fun _ _ => rfl


def combine (p : ({j // D j} → SU2) × ({j // ¬ D j} → SU2)) (i : I) :=
  if h : D i then p.1 ⟨i,h⟩ else p.2 ⟨i,h⟩

omit [Fintype I] in
theorem free_combine (p : ({j // D j} → SU2) × ({j // ¬ D j} → SU2)) :
    free D (combine D p) = p.2 := by
  funext i
  simp only [free,combine,dite_eq_right i.2]

omit [Fintype I] in
theorem cont_combine : Continuous (combine D) := by
  refine continuous_pi fun i => ?_
  by_cases h : D i
  · simp only [combine,dite_eq_left h]
    exact (continuous_apply _).comp continuous_fst
  simp only [combine,dite_eq_right h]
  exact (continuous_apply _).comp continuous_snd

set_option synthInstance.maxSize 1024 in
theorem combine_preserves : MeasurePreserving (combine D)
    ((law {i // D i}).prod (law {i // ¬D i})) (law I) := by
  apply haar_preserving _ _ (cont_combine D)
  · intro x
    refine ⟨(fun i => x i,fun i => x i),?_⟩
    funext i
    simp [combine]
  intro x y
  funext i
  simp only [combine,Prod.fst_mul,Prod.snd_mul,Pi.mul_apply]
  split <;> rfl

omit [Fintype I] in
theorem undo {L R : ArrayOn I → ArrayOn I}
    (hd : ∀ x y, (∀ i, D i → x i = y i) → L x = L y ∧ R x = R y)
    (x : ArrayOn I) : update D L R (update D L⁻¹ R⁻¹ x) = x := by
  obtain ⟨ha,hb⟩ := hd (update D L⁻¹ R⁻¹ x) x (fun i hi => ite_eq_left hi)
  rw [update,ha,hb]
  funext i
  simp only [update,mix,Pi.mul_apply,Pi.inv_apply]
  split
  · rfl
  group


end KS.HaarSplit
