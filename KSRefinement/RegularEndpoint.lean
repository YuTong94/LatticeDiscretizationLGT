import KSRefinement.LikelihoodMoment

/-!
# Equation (R) at one endpoint

The retained support is exactly the open plaquette event used in the
tile construction. Only the likelihood comparison of the actual
restricted pushforward with the trial density remains an input.
-/

noncomputable section
namespace KS.Trial
open Grid Real Block MeasureTheory Tile Binary

def support (N T : ℕ) (d : ℝ) : Set (SpaceTime N T) := Grid.lift ⁻¹' Tile.good d

variable {N T : ℕ} [NeZero N] [NeZero T] {d δ μ ρ : ℝ} {v : ℕ → Jets}

theorem support_measurable (N T : ℕ) [NeZero N] [NeZero T] (d : ℝ) :
    MeasurableSet (support N T d) := by
  letI : BorelSpace (SpaceTime N T) := borel _ _
  exact continuous_lift.measurable (measurable_good _)

theorem support_region (hn : 0 < δ) (hs : 32 / (N:ℝ)^2 < d) (hd : 2*d ≤ δ^2) :
    Region δ (support N T d) := by
  refine ⟨support_measurable _ _ _,?_,?_⟩
  · intro U hu x i j
    have h := pow_le_pow_left₀ (Axial.gap_nonneg _) (tiny_regular hu x i j) 2
    rw [Axial.gap_sq,div_pow,div_eq_mul_inv] at h
    rw [div_eq_mul_inv] at hs
    linarith only [h,hs]
  intro U hu x i j
  apply le_of_sq_le_sq _ hn.le
  rw [Axial.gap_sq]
  exact (mul_le_mul_of_nonneg_left (hu x i j).le zero_le_two).trans hd

variable {n : ℕ} {ξ : Measure (States N T n)} {G : Set (States N T n)}
    {ε A c : ℝ} {L : Layout N T}

def Matched (ξ : Measure (States N T n)) (G : Set (States N T n))
    (L : Layout N T) (μ ρ : ℝ) (w : Jets) (d ε : ℝ) :=
  Transport.Endpoint ξ G (endpoint N T n L.i) (base N T L.i)
    (weight μ ρ L.i (support _ _ d) w) ε

theorem Matched.of_shell (S : ShellApprox (States N T L.i) A (level N L.i)) {w : Jets}
    (hs : S.trial = weight μ ρ L.i (support _ _ d) w)
    (h : ξ G ≠ 0 → Comparison.NormalizedDensity
      ((ProbabilityTheory.cond ξ G).map (endpoint N T n L.i)) (base N T L.i) S.density) :
    Matched ξ G L μ ρ w d (A/2 * exp (-2*level N L.i)) := by
  intro hg
  exact ⟨S.density,h hg,hs ▸ S.error⟩

namespace Control
variable (C : Control μ v)

def budget (D : ℕ) (hr : 0 < ρ) (hc : 0 < c) (ha : 0 ≤ A) : Budget :=
  ⟨D,C.slope ρ,C.entropy ρ + A,c,C.slope_pos hr,add_pos_of_pos_of_nonneg (C.entropy_pos hr) ha,hc⟩

omit [NeZero N] [NeZero T] in
theorem sites (L : Layout N T) :
    cells (N*2^L.i) (T*2^L.i) = (8:ℝ)^3 * ((8*L.m:ℕ):ℝ) := by
  rw [← Nat.cast_ofNat (n := 8) (R := ℝ),← Nat.cast_pow,← Nat.cast_mul,← L.vertices,cells]
  push_cast
  ring

theorem payment (D : ℕ) (hr : 0 < ρ) (hc : 0 < c) (ha : 0 ≤ A)
    (L : Layout N T) (he : 2*ε ≤ A) :
    2*ε + C.entropy ρ * cells (N*2^L.i) (T*2^L.i) * log (2+L.side) ≤
    (C.budget D hr hc ha).Payment L.side (8*L.m) := by
  have hn : 1 ≤ cells (N*2^L.i) (T*2^L.i) := by
    rw [cells]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (NeZero.pos (T*2^L.i)))
        (by exact_mod_cast (NeZero.pos (N*2^L.i)))) (by exact_mod_cast (NeZero.pos (N*2^L.i)))
  have hl : 1 ≤ log (2+L.side) := Micro.log_floor _
  rw [Budget.Payment,← sites,budget]
  simp only [add_mul]
  rw [add_comm]
  exact add_le_add le_rfl (he.trans ((le_mul_of_one_le_right ha hn).trans
    (le_mul_of_one_le_right (mul_nonneg ha (zero_le_one.trans hn)) hl)))

theorem regular_moment [IsProbabilityMeasure ξ] (D : ℕ) (hm : 0 < μ) (hr : 0 < ρ)
    (hc : 0 < c) (ha : 0 ≤ A) (he : 2*ε ≤ A) (h : C.threshold ρ ≤ L.side)
    (hs : 32/L.side^2 < d) (hd : 2*d ≤ C.cutoff^2)
    (hξ : Matched ξ G L μ ρ (v (n-L.i)) d ε) :
    L.Moment ξ (C.budget D hr hc ha) G := by
  letI : BorelSpace (States N T L.i) := borel _ _
  have hreg : Region C.cutoff (support (N*2^L.i) (T*2^L.i) d) :=
    support_region C.positive hs hd
  have hp : 0 < base N T L.i (support _ _ d) :=
    (tiny_pos _ _).trans_le (measure_mono hreg.inside)
  obtain ⟨hprob,hden⟩ := prob hm ρ L.i hreg.measurable hp (v (n-L.i))
  have hF : Continuous (fun U : States N T L.i => exp (C.slope ρ * L.side * W U)) :=
    (continuous_const.mul Layout.continuous_W).rexp
  exact (Transport.Endpoint.moment hξ (measurable_endpoint _ _ _ _) hden
    (fun _ => (exp_pos _).le) hF.measurable (hF.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (C.trial_moment hm hr h hreg _)).trans
        (exp_le_exp.mpr (C.payment D hr hc ha L he))

end Control
end KS.Trial
