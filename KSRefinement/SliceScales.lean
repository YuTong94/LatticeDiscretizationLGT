import KSRefinement.ShellScale

/-!
# Common shell radii for every permitted grouped step

Choose one smooth cutoff for each grouping length. A single positive
shell constant works for both input thresholds and all sufficiently
fine pairs of levels of bounded separation.
-/
noncomputable section
namespace KS.Tile
open Real Filter Topology Trial Flat
open scoped Classical

variable {N i j k : ℕ} [NeZero N] {ρ b c z : ℝ} {R : Radii k} {d : MorseParameters}

structure SliceRadii {k : ℕ} (R : Radii k) (d : MorseParameters) where
  σ : ℝ
  ω : ℝ
  κ : ℝ
  u : ℝ
  small : 0 < σ
  normal : 0 < ω
  factor : 0 < κ
  cutoff : 0 < u
  bounds : ∀ {δ ε ℓ : ℝ}, 0 ≤ δ → δ ≤ σ → 0 < ε → ε ≤ σ → 0 < ℓ → ℓ ≤ κ*ε →
    TrimBounds R d δ ε ω ℓ u

def sliceRadii (R : Radii k) (d : MorseParameters) : SliceRadii R d := Classical.choice (by
  obtain ⟨σ,ω,κ,u,hσ,hω,hκ,hu,h⟩ := trim_bounds R d
  exact ⟨⟨σ,ω,κ,u,hσ,hω,hκ,hu,h⟩⟩)

namespace SliceRadii

def Fits (P : SliceRadii R d) (N i j : ℕ) (ρ b c z : ℝ) :=
  TrimBounds R d (chordScale N j c) (chordScale N i b) P.ω
    (2*d.inverse*Shell.radius z (localCoupling N ρ i)) P.u ∧
  Shell.radius z (localCoupling N ρ i) ≤ d.image ∧ R.C*z ≤ P.ω

variable (P : SliceRadii R d)

theorem admissible (hr : 0 < ρ) (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ ∀ z, 0 < z → z ≤ a →
      2*d.inverse*z ≤ P.κ * shellScale ρ c ∧ R.C*z ≤ P.ω := by
  obtain ⟨p,hp,hf⟩ := small_multiple (2*d.inverse) (mul_pos P.factor (shellScale_pos hr hc))
  obtain ⟨q,hq,hg⟩ := small_multiple R.C P.normal
  refine ⟨min p q,lt_min hp hq,fun z hz ha => ?_⟩
  exact ⟨(hf z hz.le (ha.trans (min_le_left ..))).le,(hg z hz.le (ha.trans (min_le_right ..))).le⟩

theorem fits (hr : 0 < ρ) (hc : 0 < c) (hb : c ≤ b) (hz : 0 < z)
    (ha : 2*d.inverse*z ≤ P.κ * shellScale ρ c ∧ R.C*z ≤ P.ω)
    (hi : chordScale N i b ≤ P.σ) (hj : chordScale N j c ≤ P.σ)
    (hd : Shell.radius z (localCoupling N ρ i) ≤ d.image) :
    P.Fits N i j ρ b c z := by
  have ht := localCoupling_pos hr N i
  have hp := (chordScale_pos N j hc).le
  have he := hc.trans_le hb
  have hu := d.inverse_pos
  refine ⟨P.bounds hp hj (chordScale_pos N i he) hi (by unfold Shell.radius; positivity) ?_,hd,ha.2⟩
  rw [chordScale_eq N i hr he,Shell.radius,Shell.radius,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha.1.trans
    (mul_le_mul_of_nonneg_left (shellScale_mono hr hb) P.factor.le)) (by positivity)

theorem eventually_fits (N : ℕ) [NeZero N] (hr : 0 < ρ) (hc : 0 < c) (hb : c ≤ b)
    (hz : 0 < z) (ha : 2*d.inverse*z ≤ P.κ * shellScale ρ c ∧ R.C*z ≤ P.ω) :
    ∃ n : ℕ, ∀ i j, n ≤ j → j ≤ i → ∀ q, q = b ∨ q = c → P.Fits N i j ρ q c z := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    (((chordScale_zero N b).eventually (ge_mem_nhds P.small)).and
    (((chordScale_zero N c).eventually (ge_mem_nhds P.small)).and
      (shell_small N ρ z d.image_pos)))
  refine ⟨n,?_⟩
  intro i j hj hji
  obtain ⟨h₁,h₂,h₃⟩ := hn i (hj.trans hji)
  have hj' := (hn j hj).2.1
  rintro q (rfl|rfl)
  · exact P.fits hr hc hb hz ha h₁ hj' h₃
  exact P.fits hr hc le_rfl hz ha h₂ hj' h₃

end SliceRadii

theorem common_shell (N : ℕ) [NeZero N] (k : ℕ) {R : ∀ s, Radii s}
    {d : ℕ → MorseParameters} (P : ∀ s, SliceRadii (R s) (d s))
    (hr : 0 < ρ) (hc : 0 < c) (hb : c ≤ b) :
    ∃ z : ℝ, 0 < z ∧ ∃ n : ℕ, ∀ i j, n ≤ j → j ≤ i → i-j ≤ k →
      ∀ q, q = b ∨ q = c → (P (i-j)).Fits N i j ρ q c z := by
  choose a ha h using fun s => (P s).admissible hr hc
  let K := Finset.range (k+1)
  have hn : K.Nonempty := ⟨k,Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  let z := K.inf' hn a
  have hz : 0 < z := (Finset.lt_inf'_iff hn).mpr fun s _ => ha s
  have he (s : ℕ) : ∃ n : ℕ, s ≤ k → ∀ i j, n ≤ j → j ≤ i →
      ∀ q, q = b ∨ q = c → (P s).Fits N i j ρ q c z := by
    by_cases hs : s ≤ k
    · have hm := h s z hz (Finset.inf'_le a (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)))
      obtain ⟨n,h₀⟩ := (P s).eventually_fits N hr hc hb hz hm
      exact ⟨n,fun _ => h₀⟩
    exact ⟨0,fun ht => (hs ht).elim⟩
  choose n h₀ using he
  refine ⟨z,hz,K.sup n,?_⟩
  intro i j hj hji hs
  have hm : i-j ∈ K := Finset.mem_range.mpr (Nat.lt_succ_of_le hs)
  exact h₀ (i-j) hs i j ((Finset.le_sup (f := n) hm).trans hj) hji

end KS.Tile
