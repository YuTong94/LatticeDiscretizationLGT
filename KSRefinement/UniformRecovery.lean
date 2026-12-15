import KSRefinement.DrawScale

/-!
# A common variance threshold and error for the physical reconstruction

The quantile draw can be chosen separately at each input and frame.
The estimate is an assertion about the law of the fine representative.
-/
noncomputable section
namespace KS.Tile
open Flat Axial Grid Trial Block Cube Wilson MeasureTheory ProbabilityTheory
open scoped Classical Matrix ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m i j : ℕ} [NeZero N] [NeZero T]
  {U : States N T j} {Q : ShellChart A k}
  {b c δ ε t z ρ d₀ s τ L : ℝ}

namespace ShellChart

def Recovery {M P : ℕ} [NeZero M] [NeZero P] {X : Type} [MeasurableSpace X]
    (Q : ShellChart A k) (m : ℕ) (U : SpaceTime M P) (ν : Measure X)
    (r : X → Fine M P k → SU2) (t z d₀ L : ℝ) :=
  ∀ g : Frame, Period M P g → ∀ W : SpaceTime M P, lift W = Axial.gauge g (lift U) →
    ∀ d : ℝ, 0 ≤ d → d ≤ d₀ → (∀ e, gap (lift W e) ≤ d) →
    Q.near W ∧ Q.Restored m W t z (L * (d + t^(49/100:ℝ)) * t) (ν.map (carried M P k g ∘ r))

theorem Restored.enlarge {M P : ℕ} [NeZero M] [NeZero P] {W : SpaceTime M P}
    {ν : Measure (SpaceTime (M*2^k) (P*2^k))} {D D' : ℝ}
    (h : Q.Restored m W t z D ν) (he : D ≤ D') : Q.Restored m W t z D' ν := by
  obtain ⟨F,hF,h₀,h₁,h₂⟩ := h
  exact ⟨F,hF,h₀,fun x => (h₁ x).trans he,h₂⟩

def StepBound (Q : ShellChart A k) (N : ℕ) [NeZero N] (ρ z s τ d₀ L : ℝ) :=
  ∀ (i j T : ℕ) [NeZero T], i ≤ j + S.k → ∀ m, ColorInvariant S.μ (A.atRatio m) →
  ∀ U : States N T j, ∀ b c δ ε : ℝ,
    let t := localCoupling N ρ i
    t ≤ τ → δ ≤ s → ε ≤ s → U ∈ Trial.support _ _ c →
    (∀ W ∈ Trial.support (N*2^j) (T*2^j) c, Q.Window m W b t c z δ ε) →
    ∀ (X : Type) [MeasurableSpace X] (ν : Measure X) (r : X → Fine (N*2^j) (T*2^j) k → SU2),
    Measurable r → (0 < (Q.freeLaw m U b t).real Set.univ →
      ν.map r = cond (Q.freeLaw m U b t) Set.univ) →
    Q.Recovery m U ν r t z d₀ L

theorem step_bound (Q : ShellChart A k) (N : ℕ) [NeZero N] (hA : A.Regular)
    (ha : Q.R.Adequate) (hr : 0 < ρ) (hz : 0 < z) :
    ∃ s τ d₀ L : ℝ, 0 < s ∧ 0 < τ ∧ 0 < d₀ ∧ 0 ≤ L ∧
      Q.StepBound N ρ z s τ d₀ L := by
  obtain ⟨s,hs,hpair⟩ := Q.gauge_pair_radius
  obtain ⟨a,τ,L,η,ha',hτ,hL,hη,h⟩ := Q.physical_draw hA ha hz
  refine ⟨s,min τ 1,a,drawCost N S.k ρ η L z,hs,by positivity,ha',
    drawCost_nonneg _ _ hr hη hL hz,?_⟩
  intro i j T _ hi m hcolor U b c δ ε t ht hd he hu hw X _ ν r hmeas hv g hg W hW d hd₀ hd₁ hgap
  obtain ⟨ht₁,ht₂⟩ := le_min_iff.mp ht
  have hwin := hw W ((gauge_support hW c).mpr hu)
  have hp := hpair _ _ m hcolor U W g hg hW b c δ ε hwin.pos hd hwin.scales.fine he
    hwin.coarse hwin.fine.le hu
  have hg' := h _ _ m hcolor W d hd₀ hd₁ hgap b t c δ ε (localCoupling_pos hr N i) ht₁
    hwin _ (drawRadius_pos j).le (drawRadius_fits N T j)
  exact ⟨hp.left.right,(hp.transfer hmeas hv hg').enlarge
    (drawCost_le hr hη hL hz hi hd₀ ht₂)⟩

theorem StepBound.weaken {s' τ' d₀' L' : ℝ} (h : Q.StepBound N ρ z s τ d₀ L)
    (hs : s' ≤ s) (ht : τ' ≤ τ) (ha : d₀' ≤ d₀) (hl : L ≤ L') (hr : 0 < ρ) :
    Q.StepBound N ρ z s' τ' d₀' L' := by
  intro i j T _ hi m hcolor U b c δ ε t ht' hd he hu hw X _ ν r hm hv g hg W hW d hd₀ hd₁ hgap
  obtain ⟨hh,hg'⟩ := h i j T hi m hcolor U b c δ ε (ht'.trans ht) (hd.trans hs) (he.trans hs)
    hu hw X ν r hm hv g hg W hW d hd₀ (hd₁.trans ha) hgap
  have hp : 0 < t := localCoupling_pos hr N i
  exact ⟨hh,hg'.enlarge (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl
    (by positivity)) hp.le)⟩

end ShellChart
end KS.Tile
