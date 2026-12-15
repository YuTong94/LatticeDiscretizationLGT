import KSRefinement.RefreshCoordinate

/-!
# Failure probability as the normal inputs are revealed

Coordinates are revealed from the largest index down. The first j
coordinates are integrated out. Every sample admitting no successful
completion already has failure probability one.
-/
noncomputable section
namespace KS.Transport
open MeasureTheory ProbabilityTheory Set Function
open scoped Classical
variable {J : ℕ} {X : Fin J → Type} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
  {E : Set (∀ i, X i)} {j : ℕ} {x : ∀ i, X i}

def viable (E : Set (∀ i, X i)) (j : ℕ) (x : ∀ i, X i) :=
  ∃ y ∉ E, ∀ i : Fin J, j ≤ i.val → y i = x i

omit [∀ i, MeasurableSpace (X i)] in
theorem viable_zero : viable E 0 x ↔ x ∉ E := by
  constructor
  · rintro ⟨y,hy,he⟩
    rwa [← show y = x from funext fun i => he i (Nat.zero_le _)]
  exact fun h => ⟨x,h,fun _ _ => rfl⟩

omit [∀ i, MeasurableSpace (X i)] in
theorem viable_extend (hj : j < J) (z : X ⟨j,hj⟩)
    (h : viable E j (update x ⟨j,hj⟩ z)) : viable E (j+1) x := by
  obtain ⟨y,hy,he⟩ := h
  refine ⟨y,hy,fun i hi => ?_⟩
  rw [he i (by omega),update_of_ne (by intro h; subst i; simp at hi)]

def remaining (E : Set (∀ i, X i)) : ℕ → (∀ i, X i) → ℝ
  | 0 => E.indicator (fun _ => 1)
  | j+1 => if hj : j < J then refresh μ ⟨j,hj⟩ (remaining E j) else remaining E j

theorem remaining_score (hE : MeasurableSet E) (j : ℕ) :
    Score (remaining μ E j) := by
  induction j with
  | zero => exact Score.event hE
  | succ j ih =>
    rw [remaining]
    split
    · exact ih.refresh μ _
    exact ih

theorem remaining_one (hj : j ≤ J) (h : ¬viable E j x) : remaining μ E j x = 1 := by
  induction j generalizing x with
  | zero =>
    rw [remaining,indicator_of_mem (not_not.mp (mt viable_zero.mpr h))]
  | succ j ih =>
    have hj' : j < J := hj
    have he (z : X ⟨j,hj'⟩) : remaining μ E j (update x ⟨j,hj'⟩ z) = 1 :=
      ih (by omega) (mt (viable_extend hj' z) h)
    rw [remaining,dif_pos hj',refresh]
    simp only [he,integral_const,measureReal_univ_eq_one,one_smul]

theorem remaining_integral (hE : MeasurableSet E) (j : ℕ) :
    (∫ x, remaining μ E j x ∂Measure.pi μ) = (Measure.pi μ).real E := by
  induction j with
  | zero => exact integral_indicator_one (μ := Measure.pi μ) hE
  | succ j ih =>
    rw [remaining]
    split
    · exact ((remaining_score μ hE j).refresh_integral μ _).trans ih
    exact ih

end KS.Transport
