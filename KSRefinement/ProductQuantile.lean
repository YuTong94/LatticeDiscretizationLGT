import KSRefinement.TriangularMap

/-!
# A dimension-independent triangular coupling

The only regularity of the weight is a multiplicative bound in the
sum of coordinate distances. All dimensions include the empty product.
-/
noncomputable section
namespace KS.Quantile
open MeasureTheory ProbabilityTheory Shell Real
open scoped NNReal

def distance {J : Type} [Fintype J] (x y : Row J) := ∑ i, |x i - y i|

def Close {J : Type} (d : ℝ) (x y : Row J) := ∀ i, |y i - x i| ≤ d

structure Regular {A J : Type} [MeasurableSpace A] [Fintype J]
    (p : A → Row J → ℝ) (D : ℝ) : Prop where
  positive : Positive (Function.uncurry p)
  ratio : ∀ a x y, p a x ≤ exp (D * distance x y) * p a y

variable {A J : Type} [MeasurableSpace A] [Fintype J] {t : ℝ≥0}
    {D d : ℝ} {n : ℕ}

def join (n : ℕ) : ℝ × Row (Fin n) ≃ᵐ Row (Fin (n+1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm

theorem join_zero (x : ℝ × Row (Fin n)) : join n x 0 = x.1 := by
  simp [join,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

theorem join_succ (x : ℝ × Row (Fin n)) (i : Fin n) : join n x i.succ = x.2 i := by
  simp [join,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

theorem join_distance (x y : ℝ × Row (Fin n)) :
    distance (join n x) (join n y) = |x.1-y.1| + distance x.2 y.2 := by
  simp [distance,Fin.sum_univ_succ,join_zero,join_succ]

theorem join_preserves (n : ℕ) (t : ℝ≥0) : MeasurePreserving (join n)
    ((gaussianReal 0 t).prod (law (Fin n) t)) (law (Fin (n+1)) t) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 t) 0).symm

variable {p : A → Row (Fin (n+1)) → ℝ}

def tailWeight (p : A → Row (Fin (n+1)) → ℝ) (a : A × ℝ) (y : Row (Fin n)) :=
  p a.1 (join n (a.2,y))

theorem Regular.tail (h : Regular p D) : Regular (tailWeight p) D := by
  constructor
  · have hm : Measurable (fun z : (A × ℝ) × Row (Fin n) =>
        (z.1.1,join n (z.1.2,z.2))) := by fun_prop
    exact h.positive.comp hm
  · intro a x y
    simpa [tailWeight,join_distance] using h.ratio a.1 (join n (a.2,x)) (join n (a.2,y))

theorem Regular.head (h : Regular p D) (t : ℝ≥0) (a : A) :
    RatioBound (fun x => ∫ y, tailWeight p (a,x) y ∂law (Fin n) t) D := by
  intro x y
  have hi (r : ℝ) := (h.tail.positive.section_at (a,r)).integrable (law (Fin n) t)
  rw [← integral_const_mul]
  apply integral_mono (hi x) ((hi y).const_mul _)
  intro z
  have hz : distance z z = 0 := by simp [distance]
  simpa [tailWeight,join_distance,hz] using
    h.ratio a (join n (x,z)) (join n (y,z))

theorem draw_fin (ht : t ≠ 0) (hd : 0 ≤ D) (n : ℕ)
    {A : Type} [MeasurableSpace A] {p : A → Row (Fin n) → ℝ} (h : Regular p D) :
    Draw (law (Fin n) t) p (Close (D*t)) := by
  induction n generalizing A with
  | zero =>
    exact Draw.trivial h.positive fun _ i => Fin.elim0 i
  | succ n ih =>
    refine Draw.equiv (S := fun x y => |y.1-x.1| ≤ D*t ∧ Close (D*t) x.2 y.2)
      (join n) (join_preserves n t) h.positive ?_ ?_
    · intro x y hxy i
      cases i using Fin.cases with
      | zero => simpa only [join_zero] using hxy.1
      | succ i => simpa only [join_succ] using hxy.2 i
    refine Draw.prod (μ := gaussianReal 0 t) (ν := law (Fin n) t)
      (q := fun a => p a ∘ join n) (R := fun x y => |y-x| ≤ D*t)
      (S := Close (D*t)) ?_ ?_ (ih h.tail)
    · exact h.positive.comp (measurable_fst.prodMk ((join n).measurable.comp measurable_snd))
    · exact Draw.scalar (p := fun a x => ∫ y, tailWeight p (a,x) y ∂law (Fin n) t)
        (h.tail.positive.marginal (law (Fin n) t)) (h.head t) ht hd

theorem draw {p : A → Row J → ℝ} (ht : t ≠ 0) (hd : 0 ≤ D) (h : Regular p D) :
    Draw (law J t) p (Close (D*t)) := by
  let e := (Fintype.equivFin J).symm
  let w := MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e
  have he (x : Row (Fin (Fintype.card J))) (i) : w x (e i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply e _ _
  refine Draw.equiv (S := Close (D*t)) w
    (measurePreserving_piCongrLeft (fun _ : J => gaussianReal 0 t) e)
    h.positive ?_ (draw_fin ht hd _ ?_)
  · intro x y hc i
    obtain ⟨i,rfl⟩ := e.surjective i
    simpa only [he] using hc i
  · refine ⟨h.positive.comp (measurable_fst.prodMk (w.measurable.comp measurable_snd)),?_⟩
    intro a x y
    have hd' : distance (w x) (w y) = distance x y := by
      unfold distance
      rw [← e.sum_comp]
      simp_rw [he]
    simpa only [hd'] using! h.ratio a (w x) (w y)

end KS.Quantile
