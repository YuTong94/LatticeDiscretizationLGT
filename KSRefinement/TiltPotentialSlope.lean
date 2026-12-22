import KSRefinement.TiltSmallSlope
import KSRefinement.ClippedPolynomial

/-!
# The shrinking-box draw for the actual chart

The constants are chosen before the volume, incoming ratio and background.
The only volume correction in the displacement estimate comes from
comparing the background to cubic tori.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)


open Real Shell Reconstruction MeasureTheory ProbabilityTheory

theorem potential_slope (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ d₀ D H : ℝ, ∃ η : ℝ, 0 < d₀ ∧ 0 ≤ D ∧ 0 ≤ H ∧ 0 < η ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ColorInvariant S.μ (A.atRatio m) →
      ∀ (U : SpaceTime N T) d, 0 ≤ d → d ≤ d₀ → (∀ e, gap (lift U e) ≤ d) →
      Q.bounded m U D ∧ ∀ t : ℝ≥0, (t:ℝ) ≤ 1 → ∀ R : ℝ, 0 ≤ R → Box.Fits N T R →
      ∀ e, |partialD e (Shell.potential (Q.tilt m U) 5 t) 0| ≤ H*(d + exp (-η*R)) := by
  obtain ⟨s,D,hs,hD,h⟩ := Q.uniform_perturbation hA ha
  obtain ⟨a,C,η,ha',hc,hη,hv⟩ := Q.small_slope hA ha
  refine ⟨min a (s/4),D,5*C,η,by positivity,hD,by positivity,hη,?_⟩
  intro N T _ _ m hcolor U d hd hd' hu
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  have hf := h N T m U ((chord_regular hu).weaken (by linarith))
  refine ⟨hf,?_⟩
  intro t ht R hR hr e
  rw [hf.partial_eq,Shell.potential]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (g := fun _ => C*(d+exp (-η*R))) ?_).trans_eq
  · simp [mul_assoc]
  intro j _
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)^j)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ t.val_nonneg ht)).trans
    (hv N T m hcolor U d hd hd₁ hu j e R hR hr)

theorem chart_draw (hA : A.Regular) (ha : Q.R.Adequate) {c : ℝ} (hc : 0 < c) :
    ∃ d₀ τ L η : ℝ, 0 < d₀ ∧ 0 < τ ∧ 0 ≤ L ∧ 0 < η ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ColorInvariant S.μ (A.atRatio m) →
      ∀ (U : SpaceTime N T) d, 0 ≤ d → d ≤ d₀ → (∀ e, gap (lift U e) ≤ d) →
      ∀ t : ℝ≥0, t ≠ 0 → (t:ℝ) ≤ τ → ∀ R : ℝ, 0 ≤ R → Box.Fits N T R →
      ∀ (X K : Type) [MeasurableSpace X] [Fintype K] (M : Measure X) s b
        (g : Row (Source N T k) → X),
      Overlap M t (Shell.potential (Q.tilt m U) 5 t) s (b : Set (Row K)) g →
      Shell.box (Source N T k) (Shell.radius c t) ⊆ s → Shell.box K c ⊆ b →
      0 < M.real Set.univ ∧ ∃ F : Row (Source N T k) → Row (Source N T k), Measurable F ∧
        Comparison.tv (cond M Set.univ) ((normals _).map (g ∘ F)) ≤ clipFee (Source N T k) c t ∧
        (∀ z, ‖F z - √(t:ℝ) • z‖ ≤ L*(d + exp (-η*R) + Shell.radius c t)*t) ∧
        ∀ z ∈ Shell.box _ (Shell.cutoff c t), F z ∈ Shell.box _ (Shell.radius c t) ∧ F z ∈ s := by
  obtain ⟨a,D,H,η,ha',hD,hH,hη,hv⟩ := Q.potential_slope hA ha
  obtain ⟨τ,hτ,h⟩ := uniform_draw hD hc
  refine ⟨a,min τ 1,H+5*D,η,ha',by positivity,by positivity,hη,?_⟩
  intro N T _ _ m hcolor U d hd hd' hu t ht ht' R hR hr X K _ _ M s b g ho hi hj
  obtain ⟨hf,hg⟩ := hv N T m hcolor U d hd hd' hu
  obtain ⟨ht₁,ht₂⟩ := le_min_iff.mp ht'
  exact h t ht ht₁ _ _ _ hf X K M s b g ho hi hj _ H (by positivity) hH (hg t ht₂ R hR hr)

end KS.Tile.ShellChart
