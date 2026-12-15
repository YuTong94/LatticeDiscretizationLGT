import KSRefinement.SlabLinear

/-!
# Exact expansion of the physical Laplacian and gradient square
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}

variable {f g : Config N → ℝ} {e : Link N} {j : Fin 3}

variable {h s δ b K D : ℝ} {J : ℕ} {E : Config N → ℝ} {u : ℕ → Config N → ℝ}

namespace WKB
variable {W V U : Config N}

theorem reorder {I : Type} (S : Finset I) (F : Link N → Fin 3 → I → ℝ) :
    (∑ e, ∑ j, ∑ i ∈ S, F e j i) = ∑ i ∈ S, ∑ e, ∑ j, F e j i := by
  simp_rw [sum_comm (t := S) (s := (Finset.univ : Finset (Fin 3)))]
  rw [sum_comm]

theorem symmetry (f g : Config N → ℝ) (W : Config N) : pairing f g W = pairing g f W :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm ..

variable (hE : Regular E) (hu : ∀ i ≤ J, Regular (u i))
include hE hu

theorem lap_series (h c : ℝ) (W : Config N) :
    lap (series J h c E u) W =
      -h⁻¹ * lap E W + ∑ i ∈ range (J+1), h^i * lap (u i) W := by
  unfold lap
  simp only [second_series hE hu,sum_add_distrib,mul_sum]
  rw [reorder]

theorem pair_series (h c : ℝ) (W : Config N) (f : Config N → ℝ) :
    pairing (series J h c E u) f W =
      -h⁻¹ * pairing E f W + ∑ i ∈ range (J+1), h^i * pairing (u i) f W := by
  unfold pairing
  simp only [first_series hE hu,add_mul,sum_add_distrib,sum_mul,mul_assoc,mul_sum]
  rw [reorder]

theorem square_series (h c : ℝ) (W : Config N) :
    pairing (series J h c E u) (series J h c E u) W =
      h⁻¹^2 * pairing E E W - 2*h⁻¹ * (∑ i ∈ range (J+1), h^i * pairing E (u i) W) +
      ∑ i ∈ range (J+1), ∑ k ∈ range (J+1), h^(i+k) * pairing (u i) (u k) W := by
  rw [pair_series hE hu,symmetry E,pair_series hE hu]
  have he (i : ℕ) : h^i * pairing (u i) (series J h c E u) W =
      -h⁻¹ * (h^i * pairing (u i) E W) +
      ∑ k ∈ range (J+1), h^(i+k) * pairing (u i) (u k) W := by
    rw [symmetry,pair_series hE hu,symmetry E,mul_add,mul_sum,mul_left_comm]
    congr 1
    exact sum_congr rfl fun k _ => by rw [pow_add,mul_assoc,symmetry (u i)]
  simp_rw [he,sum_add_distrib,← mul_sum,symmetry E (u _)]
  ring

end WKB
end KS.Microscopic
