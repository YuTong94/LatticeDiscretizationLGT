import KSRefinement.Reconstruction
import KSRefinement.Rate

/-!
# Uniform Gaussian maximum and stopping costs in Section 8

The log inverse terminal mesh is z, so S = exp(-z). The number J of
finer levels is arbitrary and the ratios may vary from step to step.
There is a single threshold for z, independent of the finest spacing
and J. No independence of the normal coordinates is needed for the
maximum estimate. Their laws refer to the unrestricted sample space.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Finset
namespace KS.Reconstruction

/-- The clipping and maximum bounds have a cubic site count and exponent 1/100. -/
def levelCost (A d r : ℝ) : ℝ := A / r ^ 3 * exp (-d * r ^ (-1/100:ℝ))

/-- Keep half the exponential rate after absorbing the volume prefactor. -/
def strongTail (d z : ℝ) : ℝ := exp (-(d / 2) * exp (z / 100))

/-- A sufficient explicit threshold, far from optimal. -/
def threshold (A d c : ℝ) :=
  max 1 (200 * (max (log (max 1 A) + 800) c / (d / 2)))

private theorem threshold_bound {A d c x : ℝ} (hd : 0 < d) (hx : threshold A d c ≤ x) :
    1 ≤ x ∧ max (log (max 1 A) + 800) c ≤ d / 2 * exp (x / 200) := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  refine ⟨h₁, ?_⟩
  rw [mul_comm (d / 2), ← div_le_iff₀ (by linarith : 0 < d/2)]
  linarith [Real.add_one_le_exp (x/200)]

theorem strongTail_le {A d c z : ℝ} (hd : 0 < d) (hz : threshold A d c ≤ z) :
    strongTail d z ≤ KS.rare c z := by
  have h := (le_max_right _ _).trans (threshold_bound hd hz).2
  have he := mul_le_mul_of_nonneg_right h (exp_pos (z/200)).le
  rw [mul_assoc, ← exp_add, show z/200 + z/200 = z/100 by ring] at he
  exact exp_le_exp.mpr (by linarith)

theorem absorb_volume {A d c r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hx : threshold A d c ≤ -log r) :
    levelCost A d r ≤ r * strongTail d (-log r) := by
  let x := -log r
  have hrx : r = exp (-x) := by simp [x, exp_log hr]
  have hd' := threshold_bound hd hx
  have h0 : 0 < max 1 A := zero_lt_one.trans_le (le_max_left ..)
  have h₁ : log (max 1 A) + 800 ≤ d/2 * exp (x/200) :=
    (le_max_left _ _).trans hd'.2
  have h₂ := mul_le_mul_of_nonneg_right h₁ (exp_pos (x/200)).le
  rw [mul_assoc (d/2), ← exp_add, show x/200+x/200 = x/100 by ring] at h₂
  have hx₁ : 1 ≤ x := hd'.1
  have h₃ := le_mul_of_one_le_right (log_nonneg (show 1 ≤ max 1 A from le_max_left ..))
    (one_le_exp (show 0 ≤ x / 200 by linarith))
  have h₄ : log (max 1 A) + 4*x ≤ d/2 * exp (x / 100) := by
    linarith [Real.add_one_le_exp (x/200)]
  have hpow : r ^ (-1/100:ℝ) = exp (x/100) := by
    rw [Real.rpow_def_of_pos hr]
    congr 1
    dsimp [x]
    ring
  unfold levelCost
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_right (1:ℝ) A) (pow_nonneg hr.le 3)) (exp_pos _).le).trans ?_
  change _ ≤ r * strongTail d x
  rw [hpow, hrx, strongTail, ← Real.exp_log h0, ← Real.exp_natCast_mul,
    ← exp_sub, ← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  push_cast
  linarith

/-- Level numbers count from the coarsest end of the history. -/
structure Grid (z : ℝ) (J : ℕ) where
  r : Fin J → ℝ
  pos : ∀ j, 0 < r j
  dyadic : ∀ j, r j ≤ exp (-z) * (1/2:ℝ) ^ j.val

variable {z : ℝ} {J : ℕ}

def Grid.ofSteps (r : ℕ → ℝ) (h : ∀ j, j < J → 0 < r j)
    (start : r 0 ≤ exp (-z)) (step : ∀ j, j+1 < J → 2*r (j+1) ≤ r j) :
    Grid z J where
  r j := r j.val
  pos j := h j.val j.isLt
  dyadic j := by
    obtain ⟨j,hj⟩ := j
    change r j ≤ exp (-z) * (1/2:ℝ)^j
    induction j with
    | zero => simpa using start
    | succ k ih =>
      rw [pow_succ]
      linarith [ih (by omega), step k hj]

theorem Grid.mesh_le (G : Grid z J) (j : Fin J) : G.r j ≤ exp (-z) :=
  (G.dyadic j).trans (mul_le_of_le_one_right (exp_pos _).le
    (pow_le_one₀ (by norm_num) (by norm_num)))

theorem Grid.log_le (G : Grid z J) (j : Fin J) : z ≤ -log (G.r j) := by
  have h := Real.log_le_log (G.pos j) (G.mesh_le j)
  rw [Real.log_exp] at h
  linarith

theorem Grid.sum_mesh (G : Grid z J) (hz : 1 ≤ z) : ∑ j, G.r j ≤ 1 := by
  refine (sum_le_sum (fun j _ => G.dyadic j)).trans ?_
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => (1/2:ℝ)^j),
    Real.exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  have hpow := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) J
  linarith [geom_sum_mul (1/2:ℝ) J, Real.add_one_le_exp z]

/-- This estimate also applies to any clipping cost with the same envelope. -/
theorem Grid.sum_cost (G : Grid z J) {A d c : ℝ} (hd : 0 < d) (hz : threshold A d c ≤ z) :
    ∑ j, levelCost A d (G.r j) ≤ strongTail d z := by
  have hz₁ := (threshold_bound hd hz).1
  calc
    _ ≤ ∑ j, G.r j * strongTail d z := by
      refine sum_le_sum fun j _ => ?_
      refine (absorb_volume hd (G.pos j) (hz.trans (G.log_le j))).trans ?_
      apply mul_le_mul_of_nonneg_left _ (G.pos j).le
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (exp_le_exp.mpr (by linarith [G.log_le j])) (by linarith))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (exp_pos _).le (G.sum_mesh hz₁)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V c : ℝ}

/-- The coordinate bound comes from the number of spacetime vertices.
Both the displayed Gaussian law and the grid bound hold before any stopping. -/
structure Coordinates (μ : Measure Ω) (V z : ℝ) (J : ℕ) where
  grid : Grid z J
  N : Fin J → ℕ
  M : Fin J → ℕ
  coarse : ∀ j, M j ≤ N j
  volume : ∀ j, (N j : ℝ) ≤ V / (grid.r j)^3
  ξ : ∀ j, Fin (coordinateCount (N j) (M j)) → Ω → ℝ
  normal : ∀ j i, μ.map (ξ j i) = gaussianReal 0 1

namespace Coordinates

def bad (D : Coordinates μ V z J) (j : Fin J) :=
  {ω | ∃ i, (D.grid.r j)^(-1/200:ℝ) ≤ |D.ξ j i ω|}

def overflow (D : Coordinates μ V z J) := ⋃ j, D.bad j

theorem below (D : Coordinates μ V z J) {ω : Ω} (h : ω ∉ D.overflow) :
    ∀ j i, |D.ξ j i ω| < (D.grid.r j)^(-1/200:ℝ) := by
  intro j i
  exact lt_of_not_ge fun hi => h (Set.mem_iUnion.mpr ⟨j,i,hi⟩)

variable [IsProbabilityMeasure μ]

theorem bad_bound (D : Coordinates μ V z J) (j : Fin J) :
    μ.real (D.bad j) ≤ levelCost (18*V) (1/2) (D.grid.r j) := by
  have h := level_failure_le (μ := μ) (D.coarse j) (Fintype.card_fin _)
    (D.ξ j) (D.normal j) (D.grid.pos j)
  refine h.trans ?_
  rw [levelCost, mul_div_assoc, show ∀ x : ℝ, -x/2 = -(1/2:ℝ)*x by intro x; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (D.volume j) (by norm_num))
    (exp_pos _).le

/-- Uniform even when J increases as the terminal mesh shrinks. -/
theorem overflow_strong (D : Coordinates μ V z J) (hz : threshold (18*V) (1/2) c ≤ z) :
    μ.real D.overflow ≤ strongTail (1/2) z :=
  (measureReal_iUnion_fintype_le D.bad).trans
    ((sum_le_sum fun j _ => D.bad_bound j).trans (D.grid.sum_cost (by norm_num) hz))

theorem overflow_le (D : Coordinates μ V z J) (hz : threshold (18*V) (1/2) c ≤ z) :
    μ.real D.overflow ≤ KS.rare c z :=
  (D.overflow_strong hz).trans (strongTail_le (by norm_num) hz)

end Coordinates

/-- The bound counts only failures while the coupling is still active.
An estimate conditional on every surviving history implies the displayed
inequality by integration. No conditioning is imposed on earlier normals. -/
structure Stopping (μ : Measure Ω) (J : ℕ) where
  active : Fin J → Set Ω
  failure : Fin J → Set Ω
  ε : Fin J → ℝ
  nonneg : ∀ j, 0 ≤ ε j
  stopped : ∀ j, μ.real (active j ∩ failure j) ≤ ε j * μ.real (active j)

def Stopping.exception (P : Stopping μ J) := ⋃ j, P.active j ∩ P.failure j

variable [IsProbabilityMeasure μ]

theorem Stopping.bound (P : Stopping μ J) :
    μ.real P.exception ≤ ∑ j, P.ε j :=
  (measureReal_iUnion_fintype_le _).trans (sum_le_sum fun j _ =>
    (P.stopped j).trans (mul_le_of_le_one_right (P.nonneg j) measureReal_le_one))

/-- The additional event may contain failures of heat estimates or
reconstruction. It is charged only once, on the joint probability space. -/
theorem success_tail (D : Coordinates μ V z J) (P : Stopping μ J)
    (hz : threshold (18*V) (1/2) c ≤ z)
    (other success : Set Ω)
    (works : ∀ ω ∉ other, (∀ j, ω ∈ P.active j → ω ∉ P.failure j) →
      (∀ j i, |D.ξ j i ω| < (D.grid.r j)^(-1/200:ℝ)) → ω ∈ success) :
    μ.real successᶜ ≤ KS.rare c z + μ.real other + ∑ j, P.ε j := by
  have hsub : successᶜ ⊆ (D.overflow ∪ other) ∪ P.exception := by
    intro ω hω
    by_contra h
    have ha : ω ∉ D.overflow := fun hw => h (.inl (.inl hw))
    have hb : ω ∉ other := fun hw => h (.inl (.inr hw))
    have hc : ∀ j, ω ∈ P.active j → ω ∉ P.failure j :=
      fun j hj hfail => h (.inr (Set.mem_iUnion.mpr ⟨j,hj,hfail⟩))
    exact hω (works ω hb hc (D.below ha))
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  exact add_le_add ((measureReal_union_le _ _).trans (add_le_add (D.overflow_le hz) le_rfl)) P.bound

/-- If the clipping errors have a cubic volume prefactor, their
entire sum costs just one further exceptional probability. -/
theorem success_rare (D : Coordinates μ V z J) (P : Stopping μ J)
    {A d B : ℝ} (hd : 0 < d) (hz : max (threshold (18*V) (1/2) c) (threshold A d c) ≤ z)
    (clip : ∀ j, P.ε j ≤ levelCost A d (D.grid.r j))
    (other success : Set Ω) (hother : μ.real other ≤ B * KS.rare c z)
    (works : ∀ ω ∉ other, (∀ j, ω ∈ P.active j → ω ∉ P.failure j) →
      (∀ j i, |D.ξ j i ω| < (D.grid.r j)^(-1/200:ℝ)) → ω ∈ success) :
    μ.real successᶜ ≤ (B + 2) * KS.rare c z := by
  obtain ⟨hz₁,hz₂⟩ := max_le_iff.mp hz
  have hc := (sum_le_sum (fun j _ => clip j)).trans
    ((D.grid.sum_cost hd hz₂).trans (strongTail_le hd hz₂))
  exact (success_tail D P hz₁ other success works).trans (by linarith)

/-! ## Joint-law constructors and passage to the trial marginal -/

/-- Stage and coordinate of a standard normal in the unrestricted product. -/
abbrev Input (N M : Fin J → ℕ) := Σ j, Fin (coordinateCount (N j) (M j))

/-- Verify all coordinate marginal laws from a single product Gaussian
marginal on the coupling space. No stopped coordinate is thrown away. -/
def Coordinates.ofJointGaussian (G : Grid z J)
    (N M : Fin J → ℕ) (coarse : ∀ j, M j ≤ N j)
    (volume : ∀ j, (N j : ℝ) ≤ V / (G.r j)^3)
    (ψ : Ω → Input N M → ℝ) (hψ : Measurable ψ)
    (law : μ.map ψ = normals (Input N M)) : Coordinates μ V z J where
  grid := G
  N := N
  M := M
  coarse := coarse
  volume := volume
  ξ j i ω := ψ ω ⟨j,i⟩
  normal j i := by
    let a : Input N M := ⟨j,i⟩
    change μ.map ((fun f : Input N M → ℝ => f a) ∘ ψ) = _
    rw [← Measure.map_map (measurable_pi_apply a) hψ, law]
    exact coordinate_law a

/-- Integrate the one-step bound against the distribution of the live
history. The conditional estimate is needed only while active. -/
def Stopping.ofConditional (live fail : Fin J → Set Ω) (ε : Fin J → ℝ)
    (prob : Fin J → Ω → ℝ) (hε : ∀ j, 0 ≤ ε j)
    (hmeas : ∀ j, MeasurableSet (live j))
    (hint : ∀ j, IntegrableOn (prob j) (live j) μ)
    (disintegrate : ∀ j, μ.real (live j ∩ fail j) = ∫ ω in live j, prob j ω ∂μ)
    (localBound : ∀ j ω, ω ∈ live j → prob j ω ≤ ε j) : Stopping μ J where
  active := live
  failure := fail
  ε := ε
  nonneg := hε
  stopped j := by
    rw [disintegrate]
    have h := setIntegral_mono_on (hint j) (integrable_const (μ := μ) (ε j)).integrableOn
      (hmeas j) (localBound j)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h
    exact h

/-- A coupling may have additional randomness beyond the history carried
by the trial law. Push the successful estimate back to this marginal. -/
theorem success_rare_map {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (proj : Ω → X) (hproj : Measurable proj) (law : μ.map proj = ν)
    (D : Coordinates μ V z J) (P : Stopping μ J)
    {A d B : ℝ} (hd : 0 < d) (hz : max (threshold (18*V) (1/2) c) (threshold A d c) ≤ z)
    (clip : ∀ j, P.ε j ≤ levelCost A d (D.grid.r j))
    (other : Set Ω) (success : Set X) (hs : MeasurableSet success)
    (hother : μ.real other ≤ B * KS.rare c z)
    (works : ∀ ω ∉ other, (∀ j, ω ∈ P.active j → ω ∉ P.failure j) →
      (∀ j i, |D.ξ j i ω| < (D.grid.r j)^(-1/200:ℝ)) → proj ω ∈ success) :
    ν.real successᶜ ≤ (B + 2) * KS.rare c z := by
  rw [← law, Measure.real_def, Measure.map_apply hproj hs.compl, Set.preimage_compl]
  exact success_rare D P hd hz clip other (proj ⁻¹' success) hother works

end KS.Reconstruction
