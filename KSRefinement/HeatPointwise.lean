import KSRefinement.HeatWeightedEntry
import KSRefinement.SpatialCovariance

/-!
# Pointwise heat kernel estimates on a spatial torus
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson Decay Real Finset Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] {x y : Vertex N} {u t r p U V C D : ℝ}
  {F G : Op N}


def pointCost (m : ℕ) :=
  2^(m+2) * (wordCost m * kernelCost 0 + kernelCost m * wordCost 0)

theorem pointCost_pos (m : ℕ) : 0 < pointCost m := by
  have := wordCost_pos m
  have := wordCost_pos 0
  have := kernelCost_pos m
  have := kernelCost_pos 0
  unfold pointCost
  positivity

theorem scale_point (m : ℕ) (hu : 0 < U) (hv : 0 < V) (h : U ≤ 2*V) (t : ℝ) :
    wordCost m / V^m * (kernelCost 0 / V^0 * (t/V)^2) +
    kernelCost m / V^m * (t/V)^2 * (wordCost 0 / V^0) ≤ pointCost m / U^m * (t/U)^2 := by
  let C := wordCost m * kernelCost 0 + kernelCost m * wordCost 0
  have hC : 0 ≤ C := by
    unfold C
    exact add_nonneg (mul_nonneg (wordCost_pos _).le (kernelCost_pos _).le)
      (mul_nonneg (kernelCost_pos _).le (wordCost_pos _).le)
  have hb : C * t^2 / V^(m+2) ≤ 2^(m+2)*C * t^2 / U^(m+2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h _) (by positivity)).trans_eq ?_
    rw [mul_pow]
    ring
  unfold C at hb
  unfold pointCost
  convert hb using 1 <;> simp only [pow_add] <;> ring

theorem heat_pointwise {l : List (Vertex N)} (hl : Steps l) (hu : 0 ≤ u) (ht : u ≤ 1) :
    Decays (matrix (evolve l u)) (1/4) (length N u)
      (pointCost l.length / length N u ^ l.length * (mesh N / length N u)^2) := by
  intro x y
  have hU := length_pos N hu
  have ht' : 0 ≤ u/2 := by positivity
  have hv' : u/2 ≤ 1 := by linarith
  have hV := length_pos N ht'
  have hC := kernelCost_pos l.length
  have hD := kernelCost_pos 0
  have he : evolve l u = evolve l (u/2) * evolve [] (u/2) := by
    rw [evolve_nil,evolve,evolve,mul_assoc,← heat_add,add_halves]
  have hb := ((weighted_word hl ht').mono hV (length_at_half N hu)).entry
    ((weighted_word (N := N) Steps.nil ht').mono hV (length_at_half N hu))
    ((word_inv _).mul (heat_inv _ _)) hU (by positivity)
    (by simp only [List.length_nil]; positivity)
    ((heat_kernel hl ht' hv').entry x)
    (fun z => (heat_kernel Steps.nil ht' hv').entry z y)
  rw [he,profile,show -(1/4) * separation x y / length N u =
    -(separation x y / (4*length N u)) by ring,exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _)]
  exact hb.trans (scale_point l.length hU hV (length_half N hu) _)

end KS.SpatialHeat
