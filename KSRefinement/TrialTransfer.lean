import KSRefinement.TrialLaw

/-!
# Uniform comparison of normalized trial actions on a common grid

The common support may vary arbitrarily with the cutoff pair. This
estimate includes normalization and every retained vertex. It concerns
the trial laws before the errors of the true conditional block integrals.
-/

noncomputable section
namespace KS.Trial
open MeasureTheory Iteration Real

variable {N T : ℕ} [NeZero N] [NeZero T] {ρ : ℝ} {S : Block.Schedule}
  (P : Block.System S)

def exponent (N n i : ℕ) := 4*level N i - (level N n - level N i)/8

theorem uniform_regular (F : Block.Interaction S) (hf : F.Regular) (N T : ℕ) [NeZero N] [NeZero T] (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m i, n ≤ m → Grouped S.k n i → ∀ U : States N T i,
      |logDensity S.μ ρ i U (F.atRatio (n-i)) -
        logDensity S.μ ρ i U (F.atRatio (m-i))| ≤ C * exp (exponent N n i) := by
  obtain ⟨C,hc,h⟩ := F.uniform_ratio hf
  let A := volumeCost N T S.positive ρ
  have ha : 0 ≤ A := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (cost_nonneg _ hρ)
  refine ⟨(A+1)*C,by positivity,fun n m i hm hg U => ?_⟩
  obtain ⟨l,hl⟩ := hg
  have h₀ : S.k*l = n-i := by omega
  have h₁ : m-n+S.k*l = m-i := by omega
  have hh (d) := h d (m-n) l
  rw [h₁,h₀] at hh
  refine (sensitivity S.positive hρ i U _ _ hh).trans ?_
  have hs : (0:ℝ) < S.G.s := Nat.cast_pos.mpr S.G.scale
  have he : Rooted.rate S.s ^ l = exp (-(level N n-level N i)/8) := by
    change ((S.s:ℝ)^(-(1/8:ℝ)))^l = _
    have hs' : (0:ℝ) < S.s := hs
    rw [grouped_power hs'.le,Real.rpow_def_of_pos (pow_pos hs' _),log_pow,
      Block.Schedule.s,Nat.cast_pow,Nat.cast_ofNat,depth_level N hl]
    congr 1
    ring
  rw [he,exponent,sub_eq_add_neg (4*level N i),exp_add,neg_div]
  exact (le_of_eq (by ring : A * exp (4*level N i) *
    (C * exp (-((level N n - level N i)/8))) = A * C *
      (exp (4*level N i) * exp (-((level N n - level N i)/8))))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          hc.le) (by positivity))

theorem uniform (N T : ℕ) [NeZero N] [NeZero T] (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m i, n ≤ m → Grouped S.k n i → ∀ U : States N T i,
      |logDensity S.μ ρ i U (P.interaction.atRatio (n-i)) -
        logDensity S.μ ρ i U (P.interaction.atRatio (m-i))| ≤ C * exp (exponent N n i) :=
  uniform_regular P.interaction P.regular N T hρ

theorem transfer (N T : ℕ) [NeZero N] [NeZero T] (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m i, n ≤ m → Grouped S.k n i →
      ∀ s : Set (States N T i), MeasurableSet s → 0 < base N T i s →
      Comparison.tv (law S.μ ρ i s (P.interaction.atRatio (n-i)))
        (law S.μ ρ i s (P.interaction.atRatio (m-i))) ≤ C * exp (exponent N n i) := by
  obtain ⟨C,hc,h⟩ := uniform P N T hρ
  refine ⟨4*C,by positivity,fun n m i hm hg s hs hp => ?_⟩
  have hh := h n m i hm hg
  obtain ⟨hl,hL⟩ := prob S.positive ρ i hs hp (P.interaction.atRatio (n-i))
  obtain ⟨hr,hR⟩ := prob S.positive ρ i hs hp (P.interaction.atRatio (m-i))
  rw [mul_assoc]
  refine Transport.LogError.tv_le ?_ (by positivity) hL hR
  refine ⟨1,one_pos,fun u => ?_,fun u => ?_⟩
  · by_cases hu : u ∈ s
    · rw [weight,weight,Set.indicator_of_mem hu,Set.indicator_of_mem hu,one_mul,← exp_add]
      exact exp_le_exp.mpr (sub_le_iff_le_add.mp (abs_le.mp (hh u)).2)
    simp [weight,hu]
  by_cases hu : u ∈ s
  · rw [weight,weight,Set.indicator_of_mem hu,Set.indicator_of_mem hu,one_mul,← exp_add]
    exact exp_le_exp.mpr (by linarith only [(abs_le.mp (hh u)).1])
  simp [weight,hu]


/-- The first intermediate grid can be chosen before the second cutoff
or the common support is specified. This is the array contribution to
the power 31/512 in (Q1). -/
theorem rounded (N T : ℕ) [NeZero N] [NeZero T] (hρ : 0 < ρ) (K D : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∃ i j,
      Grouped S.k n i ∧ Grouped S.k i j ∧
      Scales (level N n) (level N i) (level N j) K D ∧
      ∀ m ≥ n, ∀ s : Set (States N T i), MeasurableSet s → 0 < base N T i s →
      Comparison.tv (law S.μ ρ i s (P.interaction.atRatio (n-i)))
        (law S.μ ρ i s (P.interaction.atRatio (m-i))) ≤ C * exp (-level N n)^(31/512:ℝ) := by
  obtain ⟨C,hc,h⟩ := transfer P N T hρ
  refine ⟨C * exp (33/8 * S.k * log 2),by positivity,?_⟩
  filter_upwards [choose_scales_rounded N S.k S.steps K D hK] with n hn
  obtain ⟨i,j,hi,hj,hs,hu⟩ := hn
  refine ⟨i,j,hi,hj,hs,fun m hm s he hp => (h n m i hm hi s he hp).trans ?_⟩
  rw [mul_assoc,← Real.exp_mul,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply exp_le_exp.mpr
  unfold exponent
  linarith only [hu]

end KS.Trial
