import KSRefinement.MovingDensity
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Continuous approximation inside an open cutoff

The approximants increase and eventually equal the restricted
weight at each point. We will use the same sequence on the original
configuration space and after solving the hard constraint.
-/
noncomputable section
namespace KS
open Metric Set Filter Topology

variable {X : Type} [PseudoMetricSpace X] {s : Set X} {V : X → ℝ}

structure OpenApprox (s : Set X) (V : X → ℝ) (W : ℕ → X → ℝ) : Prop where
  regular : ∀ n, Continuous (W n)
  nonneg : ∀ n x, 0 ≤ W n x
  vanish : ∀ n x, x ∉ s → W n x = 0
  mono : ∀ x, Monotone (fun n => W n x)
  exact : ∀ x, ∀ᶠ n in atTop, W n x = s.indicator V x

theorem open_approx (hs : IsOpen s) (hc : Continuous V) (hp : ∀ x, 0 ≤ V x) :
    ∃ W, OpenApprox s V W := by
  by_cases he : sᶜ.Nonempty
  · let W (n : ℕ) (x : X) := min 1 (n * infDist x sᶜ) * V x
    have hz (n : ℕ) (x : X) (hx : x ∉ s) : W n x = 0 := by
      unfold W
      rw [infDist_zero_of_mem (show x ∈ sᶜ from hx),mul_zero,min_eq_right zero_le_one,zero_mul]
    refine ⟨W,fun _ => (continuous_const.min
      (continuous_const.mul (continuous_infDist_pt sᶜ))).mul hc,?_,hz,?_,?_⟩
    · exact fun n x => mul_nonneg
        (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) infDist_nonneg)) (hp x)
    · exact fun x _ _ h => mul_le_mul_of_nonneg_right
        (min_le_min le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) infDist_nonneg)) (hp x)
    intro x
    by_cases hx : x ∈ s
    · have hd : 0 < infDist x sᶜ :=
        (hs.isClosed_compl.not_mem_iff_infDist_pos he).mp (not_not.mpr hx)
      obtain ⟨n,hn⟩ := exists_nat_gt (1 / infDist x sᶜ)
      filter_upwards [eventually_ge_atTop n] with m hm
      have hh : 1 ≤ m * infDist x sᶜ :=
        (div_le_iff₀ hd).mp (hn.le.trans (Nat.cast_le.mpr hm))
      unfold W
      rw [min_eq_left hh,one_mul,indicator_of_mem hx]
    exact Eventually.of_forall fun n => (hz n x hx).trans (indicator_of_not_mem hx V).symm
  have hall (x : X) : x ∈ s := Classical.byContradiction fun h => he ⟨x,h⟩
  exact ⟨fun _ => V,fun _ => hc,fun _ => hp,fun _ x hx => False.elim (hx (hall x)),
    fun _ => monotone_const,fun x => Eventually.of_forall fun _ => (indicator_of_mem (hall x) V).symm⟩

end KS
