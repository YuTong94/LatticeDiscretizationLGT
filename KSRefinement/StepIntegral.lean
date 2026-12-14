import KSRefinement.StepCost

/-!
# The actual one-step transfer from exact fiber integrals

An event identity for the unnormalized regular pushforward suffices.
The input requires neither bounds on its log density nor normalization
of the disintegration. Integrability follows by domination.
-/
noncomputable section
namespace KS
open MeasureTheory Real Trial Trial.Segment Block Transport

namespace Transport
variable {X : Type} [MeasurableSpace X] {μ ν ρ : Measure X}
  {ε a : ℝ} {f g : X → ℝ} {s : Set X}

theorem Ratio.of_event_integral
    (hf : AEStronglyMeasurable (s.indicator f) ρ)
    (he : ∀ e, MeasurableSet e → μ.real e = ∫ x in e, s.indicator f x ∂ρ)
    (hg : Density ν ρ (s.indicator fun x => exp (g x)))
    (h : ∀ x ∈ s, 0 < f x ∧ |log (f x) - g x - a| ≤ ε) :
    Ratio ε μ ν := by
  have hn := Set.indicator_nonneg (s := s) (f := f) (fun x hx => (h x hx).1.le)
  have hb : LogError ε (s.indicator f) (s.indicator fun x => exp (g x)) := by
    refine indicator_error (a := a) fun x hx => ?_
    rw [log_exp]
    exact ⟨(h x hx).1,exp_pos _,(h x hx).2⟩
  refine Density.comparison ⟨hn,?_,he⟩ hg hb
  obtain ⟨b,_,hb⟩ := hb
  apply ((hg.integrable.const_mul b).const_mul (exp ε)).mono' hf
  exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hn x)]; exact hb.upper x

end Transport

namespace Tile
variable {N T i j r k : ℕ} [NeZero N] [NeZero T] {μ ρ b c z D V H A τ B : ℝ}
  {v : ℕ → Jets}

def factorized {X : Type} (s : Set X) (L t : ℝ) (E M : X → ℝ) :=
  s.indicator fun U => exp (L - E U/t) * M U

structure StepData (N T i j r : ℕ) [NeZero N] [NeZero T]
    (μ ρ : ℝ) (v : ℕ → Jets) (b c z D V H : ℝ) where
  L : ℝ
  minimum : States N T j → ℝ
  mass : States N T j → ℝ
  coeffs : States N T j → ℕ → ℝ
  constant : Grid.Point (N*2^j) (T*2^j) → ℕ → ℝ
  measurable : AEStronglyMeasurable
    (factorized (support _ _ (width N j c)) L (localCoupling N ρ i) minimum mass)
    (base N T j)
  disintegrate : ∀ e, MeasurableSet e →
    (forward N T i j (width N j c) (Trial.raw N T μ ρ i (width N i b) (v r))).real e =
      ∫ U in e, factorized (support _ _ (width N j c)) L
        (localCoupling N ρ i) minimum mass U ∂base N T j
  shell : ∀ U ∈ support (N*2^j) (T*2^j) (width N j c),
    Shell.Represents z D (V * volume (N*2^i) (T*2^i))
      (localCoupling N ρ i) (mass U) (coeffs U)
  rooted : ∀ U ∈ support (N*2^j) (T*2^j) (width N j c),
    Localized μ (localCoupling N ρ j) H (v (r+(i-j))) U
      (Shell.rescaleEnergy (localCoupling N ρ i) (localCoupling N ρ j)
        (minimum U) (coeffs U)) constant

theorem StepData.integrate (h : StepData N T i j r μ ρ v b c z D V H)
    (hA : Shell.FifthBound z D A τ) (ha : 0 < A) (hm : 0 < μ) (hr : 0 < ρ)
    (hh : 0 ≤ H) (hb : 0 ≤ B) (hv : JetBound (v (r+(i-j))) B) (hi : i ≤ j+k)
    (ht : localCoupling N ρ i ≤ τ) (hu : localCoupling N ρ j ≤ 1) :
    Tile.integrate N T i j r μ ρ v b c (groupedCost N T k ρ A V H B) := by
  let t := localCoupling N ρ i
  let u := localCoupling N ρ j
  let a := h.L - ∑ z, seriesValue u (h.constant z)
  have ht' := localCoupling_pos hr N i
  have hu' := localCoupling_pos hr N j
  refine Ratio.of_event_integral (a := a) h.measurable h.disintegrate
    (raw_density N T hm ρ j _ _) fun U hU => ?_
  obtain ⟨hp,he⟩ := (h.shell U hU).effective hA ha ht' ht hu' (h.minimum U) h.L
  have hs := (h.rooted U hU).action_error hm hu' hu hh hb hv
  refine ⟨hp,le_trans ?_ ((add_le_add he hs).trans (grouped_residual N T hr hh hb hi A V))⟩
  refine le_trans (le_of_eq ?_) (abs_sub _ _)
  unfold a u logDensity localCoupling
  congr 1
  ring

end Tile
end KS
