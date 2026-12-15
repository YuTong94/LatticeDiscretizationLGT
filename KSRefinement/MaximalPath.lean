import KSRefinement.MaximalGrowth

/-!
# A deterministic bound over the interval

The auxiliary denominator is extended constantly to negative times.
Only its values on the closed unit interval enter the estimate.
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}
open SpatialHeat Filter
variable {N : ℕ} [NeZero N] {p t u : ℝ}

def squared (N : ℕ) (t : ℝ) := max t 0 + mesh N ^ 2

theorem squared_pos (N : ℕ) [NeZero N] (t : ℝ) : 0 < squared N t := by
  have := mesh_pos N
  unfold squared
  positivity

omit [NeZero N] in
theorem squared_continuous (N : ℕ) : Continuous (squared N) :=
  (continuous_id.max continuous_const).add continuous_const

theorem squared_eq (N : ℕ) [NeZero N] (ht : 0 ≤ t) : squared N t = length N t^2 := by
  rw [squared,max_eq_left ht,length_sq N ht]

def velocity (N k : ℕ) (p t A D : ℝ) := growth k (squared N t) (length N t^p) A D

theorem velocity_continuous {X : Type} [TopologicalSpace X] {s A D : X → ℝ}
    (N : ℕ) [NeZero N] (k : ℕ) (hp : 0 ≤ p) (hs : Continuous s)
    (hA : Continuous A) (hD : Continuous D) :
    Continuous (fun x => velocity N k p (s x) (A x) (D x)) := by
  have hw := (weight_continuous N hp).comp hs
  have ht := (squared_continuous N).comp hs
  exact (continuous_const.mul ((continuous_const.mul ((hw.mul hA).pow k)).add
    (((hw.mul ht).mul hD).pow k))).div₀ ht (fun _ => (squared_pos N _).ne')

private theorem path_span {f d G : ℝ → ℝ} (hd : Continuous d) (hG : Continuous G)
    (hf : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt f (d u) u)
    (he : ∀ u ∈ Icc (0:ℝ) 1, d u ≤ G u) (hn : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ G u)
    (ht : t ∈ Icc (0:ℝ) 1) :
    f t ≤ f 0 + ∫ u in (0:ℝ)..1, G u := by
  have hsub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have dh : ∀ u ∈ uIcc 0 t, HasDerivAt f (d u) u := by
    rw [uIcc_of_le ht.1]
    exact fun u hu => hf u (hsub hu)
  have hg : 0 ≤ᶠ[ae (volume.restrict (Ioc (0:ℝ) 1))] G :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hu => hn _ (Ioc_subset_Icc_self hu)
  rw [add_comm,← sub_le_iff_le_add,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt dh (hd.intervalIntegrable _ _)]
  exact (intervalIntegral.integral_mono_on ht.1 (hd.intervalIntegrable _ _)
    (hG.intervalIntegrable _ _) (fun u hu => he u (hsub hu))).trans
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 hg (hG.intervalIntegrable _ _))

theorem weighted_path (N : ℕ) [NeZero N] {f d A D : ℝ → ℝ} (hk : 0 < k)
    (hp : 0 ≤ p) (hp' : p ≤ 4) (hf : Continuous f) (hd : Continuous d)
    (hA : Continuous A) (hD : Continuous D)
    (hder : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt f (d u) u)
    (ha : ∀ u ∈ Icc (0:ℝ) 1, |f u| ≤ A u)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, |d u| ≤ D u)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (length N t ^ p * f t)^k ≤ (length N 0 ^ p * f 0)^k +
      ∫ u in (0:ℝ)..1, velocity N k p u (A u) (D u) := by
  have hw := weight_continuous N hp
  have hs := squared_continuous N
  let g := fun u => (k:ℝ) * (length N u^p * f u)^(k-1) *
    (p/2 * length N u^p / squared N u * f u + length N u^p * d u)
  have hg : Continuous g :=
    (continuous_const.mul ((hw.mul hf).pow (k-1))).mul
      ((((continuous_const.mul hw).div₀ hs (fun _ => (squared_pos N _).ne')).mul hf).add
        (hw.mul hd))
  refine path_span (f := fun t => (length N t ^ p * f t)^k) hg
    (velocity_continuous N k hp continuous_id hA hD) ?_ ?_ ?_ ht
  · intro u hu
    dsimp only [g]
    rw [squared_eq N hu.1]
    exact weighted_power_deriv N p k (hder _ hu) hu.1
  · intro u hu
    exact power_slope hk (squared_pos N u) (Real.rpow_nonneg (length_pos N hu.1).le _)
      hp hp' (ha _ hu) (hb _ hu)
  intro u hu
  exact growth_nn _ (squared_pos N _) (Real.rpow_nonneg (length_pos N hu.1).le _)
    ((abs_nonneg _).trans (ha _ hu)) ((abs_nonneg _).trans (hb _ hu))

end KS.Maximal
