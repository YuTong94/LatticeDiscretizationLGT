import KSRefinement.GaussianCell
import KSRefinement.InducedComposition
import KSRefinement.MassCalculus

/-!
# Exact composition on bounded, possibly periodic, input fields

The row bound holds uniformly over both ratios. In particular each use of
(G4) is an equality of absolutely summable series, including on the cover.
-/

noncomputable section
namespace KS.Block
open Cover Rooted
open Slab (boundedField decayRate decayRate_pos)

variable {M N K : ℕ} {c : ℝ} {B : Field}

def rowCost (c : ℝ) := kernelCost c * volume (decayRate c)

theorem induced_mass (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) (a : Edge) :
    Mass (fun b => |induced M N c a b|) (rowCost c) :=
  ((centered_mass (decayRate_pos hc) (cell N a.1)).scale (kernelCost_pos hc).le).smaller
    (fun _ => abs_nonneg _) (field_bound hc hM hN a)

theorem interpolate_bounded (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) (hb : boundedField B) :
    boundedField (interpolate M N c B) := by
  obtain ⟨D,hD,hb⟩ := hb
  have hp := (induced_mass hc hM hN (0,0)).pos
  refine ⟨D * rowCost c, mul_nonneg hD hp, fun a => ?_⟩
  have hf := (induced_mass hc hM hN a).scale hD
  have hs := hf.smaller (g := fun b => ‖induced M N c a b * B b‖)
    (fun _ => norm_nonneg _) (fun b => by
      dsimp only
      rw [Real.norm_eq_abs,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hb b) (abs_nonneg _))
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs.summable).trans hs.bound

/-- Apply a matrix identity to a bounded function without imposing finite support. -/
theorem compose_rows {P Q R : Edge → Edge → ℝ} {C : ℝ} (hb : boundedField B)
    (hp : ∀ a, Mass (fun e => |P a e|) C)
    (hq : ∀ e, Mass (fun b => |Q e b|) C)
    (hr : ∀ a b, HasSum (fun e => P a e * Q e b) (R a b)) (a : Edge) :
    ∑' e, P a e * (∑' b, Q e b * B b) = ∑' b, R a b * B b := by
  obtain ⟨D,hD,hd⟩ := hb
  let F (e b : Edge) := P a e * (Q e b * B b)
  have hprod := ((hp a).branch (hp a).pos (F := fun e b => |Q e b|) hq).scale hD
  have hs : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded _ hprod.summable ?_
    rintro ⟨e,b⟩
    change ‖P a e * (Q e b * B b)‖ ≤ D * (|P a e| * |Q e b|)
    rw [Real.norm_eq_abs,abs_mul,abs_mul,← mul_assoc,mul_comm _ |B b|]
    exact mul_le_mul_of_nonneg_right (hd b) (by positivity)
  calc
    _ = ∑' e, ∑' b, F e b := by
      unfold F
      simp only [tsum_mul_left]
    _ = ∑' b, ∑' e, F e b := hs.tsum_comm.symm
    _ = _ := by
      refine tsum_congr (fun b => ?_)
      simpa only [F,mul_assoc] using ((hr a b).mul_right (B b)).tsum_eq

theorem G4_field (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    (hb : boundedField B) :
    interpolate M N c (interpolate (M*N) K c B) = interpolate M (N*K) c B := by
  funext a
  exact compose_rows (P := induced M N c) (Q := induced (M*N) K c) (R := induced M (N*K) c)
    hb (induced_mass hc hM hN) (induced_mass hc (mul_pos hM hN) hK)
    (physical_composition hc hM hN hK) a

end KS.Block
