import KSRefinement.SpatialWeights
import KSRefinement.Identification

/-!
# Vertex-plane reflection positivity of the exact KS laws

Time reflection acts directly on the retained slabs. Spatial
reflection passes through the symmetric Trotter product and its
transpose, then through the limit on all measurable intersections.
-/

noncomputable section
namespace KS
open Wilson Torus MeasureTheory
open scoped ENNReal

set_option synthInstance.maxSize 1024

variable {N T : ℕ} [NeZero N] [NeZero T] {G a β t : ℝ} {hG : 0 < G}

namespace Hamiltonian.Poly.Family

theorem reflection_positive (B : Family N hG a) (ht : 0 < t)
    (h : EvenSizes N T) (hn : 4 ≤ N) (hm : 4 ≤ T) :
    Plane.Positive (slabMeasure T (B.k t)) := by
  intro P I _ A ha hs
  have hsize : 4 ≤ Grid.length N T P.dir := by unfold Grid.length; split <;> assumption
  by_cases hd : P.dir = 0
  · exact Plane.gram_of_slabs (gridGlue P h) (grid_action P h) (grid_rel P h hsize) ha hs
      (B.continuous_k _) (B.strict ht)
      (time_factors P hd h (B.continuous_k _) (B.strict ht) (B.symmetric ht) (B.invariant ht))
  obtain ⟨Q⟩ := family N hG 0
  have hc : (slabPartition T (B.k t))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (slabPartition_pos T _ (B.continuous_k _) (B.strict ht)).ne'
  exact Plane.gram_of_factors (gridGlue P h) (grid_action P h) (grid_rel P h hsize) ha hs
    (W := fun j => slabWeight (Q.trotter a t j)) hc
    (fun j => spatial_factors P hd h (trotter_factor P hd h Q a ht j))
    (fun _ he => B.event_limit Q ht he)

end Hamiltonian.Poly.Family

theorem Hamiltonian.Heat.reflection_positive (K : Hamiltonian.Heat N G a)
    (hG : 0 < G) (hβ : 0 < β) (h : EvenSizes N T) (hn : 4 ≤ N) (hm : 4 ≤ T) :
    Plane.Positive (K.law T hβ).μ := by
  obtain ⟨B⟩ := Hamiltonian.Poly.family N hG a
  rw [K.law_unique B.heat hG]
  exact B.reflection_positive (div_pos hβ (Nat.cast_pos.mpr (NeZero.pos T))) h hn hm

theorem Model.reflection_positive (M : Model N) (T : ℕ) [NeZero T] {n : ℕ} (hn : 2 ≤ n) :
    Plane.Positive ((M.lattice T).laws n).μ := by
  have hs (m : ℕ) [NeZero m] : 2 ∣ m*2^n ∧ 4 ≤ m*2^n :=
    ⟨dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _,
      (show 2^2 ≤ 2^n by exact Nat.pow_le_pow_right (by decide) hn).trans
        (Nat.le_mul_of_pos_left _ (NeZero.pos m))⟩
  exact (M.heat n).reflection_positive M.coupling_pos M.beta_pos
    ⟨(hs N).1,(hs T).1⟩ (hs N).2 (hs T).2

end KS
