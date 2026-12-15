import KSRefinement.EnergyWell
import KSRefinement.ConstrainedGap

/-!
# The uniform minimum and Hessian estimates from the reference gap
-/
noncomputable section
namespace KS.Flat
open Decay Axial Block
open scoped Classical Matrix

variable {S : Schedule} {b : ℝ}

/-- The remaining comparison concerns a single Hessian in free coordinates.
The radius for the critical point is chosen before the curvature tolerance. -/
theorem uniform_minimum_rows (A : Interaction S) (hA : A.Regular) (k : ℕ) (hb : 0 < b) :
    ∃ r C a c L η W H P V : ℝ, 0 < r ∧ 0 < C ∧ 0 < a ∧ 0 < c ∧ 0 ≤ L ∧
      0 < η ∧ 0 < W ∧ 0 < H ∧ 0 ≤ P ∧ 0 ≤ V ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Grid.Repeats N T B →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ c → Axial.Regular δ B → ∀ m, ∀ {t : ℝ}, |t| ≤ 1 →
      Gap b (referenceHessian N T k B (freeEnergy A m t B)) →
      ∃ x, EnergyWell N T k B (constrainedEnergy A m t B r) r C δ a (b/4) L η W H x ∧
        RowControl (finePos N T k) (finePos N T k) (Metric.closedBall 0 (2*a)) η P V
          (hessian (constrainedEnergy A m t B r)) := by
  obtain ⟨r,g,μ,C,d,θ,U,V,D,M,hr,_,_,_,hc,hd,_,hθ,hU,hV,hD,hM,he⟩ :=
    uniform_energy_bounds A hA k
  obtain ⟨u,hu⟩ := energy_radius k hr hc (by norm_num : (0:ℝ) < 1/3)
  have hv := lt_min hd hu.pos
  have hz := hu.shrink hc hv (min_le_right ..)
  obtain ⟨a,c,η,W,h⟩ := minimum_scale k hv hθ hU hV hD hM hb
  have hw := h.numerator
  refine ⟨r,C,a,c,2*(W/(b/4/2))*M,η,W,U+b/4,U,V,hr,hc,h.radius,h.threshold,by positivity,
    h.decay,hw,by positivity,hU,hV,?_⟩
  intro N T _ _ B hp δ hδ hδ' hB m t ht hf
  obtain ⟨hh,hy⟩ := he N T B hp hδ ((hδ'.trans h.level).trans (min_le_left ..)) hB
  obtain ⟨x,hx⟩ := h.well ((hy m ht).shrink (min_le_left ..)) hA ht hδ' hh hz hδ hB hf

  refine ⟨x,hx,?_⟩
  exact ((hy m ht).rows.mono_set (Metric.closedBall_subset_closedBall
    (h.inside.le.trans (min_le_left ..)))).restrict (h.slower.trans (half_le_self hθ.le))

theorem uniform_minimum (A : Interaction S) (hA : A.Regular) (k : ℕ) (hb : 0 < b) :
    ∃ r C a c L η W H : ℝ, 0 < r ∧ 0 < C ∧ 0 < a ∧ 0 < c ∧ 0 ≤ L ∧
      0 < η ∧ 0 < W ∧ 0 < H ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Grid.Repeats N T B →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ c → Axial.Regular δ B → ∀ m, ∀ {t : ℝ}, |t| ≤ 1 →
      Gap b (referenceHessian N T k B (freeEnergy A m t B)) →
      ∃ x, EnergyWell N T k B (constrainedEnergy A m t B r) r C δ a (b/4) L η W H x := by
  obtain ⟨r,C,a,c,L,η,W,H,_,_,hr,hC,ha,hc,hL,hη,hW,hH,_,_,he⟩ := uniform_minimum_rows A hA k hb
  refine ⟨r,C,a,c,L,η,W,H,hr,hC,ha,hc,hL,hη,hW,hH,?_⟩
  intro N T _ _ B hp δ hδ hu hB m t ht hf
  obtain ⟨x,hx,_⟩ := he N T B hp hδ hu hB m ht hf
  exact ⟨x,hx⟩

theorem identity_reference (A : Interaction S) (hA : A.Regular) (N T k m : ℕ)
    [NeZero N] [NeZero T] :
    referenceHessian N T k 1 (freeEnergy A m 0 1) =
      flatHessian (constraintMatrix N T k) (gaussianMatrix N T k (2^m) S.c) := by
  rw [referenceHessian,baseMatrix,hardMatrix,constraint_jacobian,freeEnergy_one,
    (classical_hessian A hA N T k m).2.2]

/-- No reference-gap assumption remains at the identity. The same ball
handles the minimum, the nonlinear solution and the Morse energy. -/
theorem identity_minimum (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ r C a g L η W H : ℝ, 0 < r ∧ 0 < C ∧ 0 < a ∧ 0 < g ∧ 0 ≤ L ∧
      0 < η ∧ 0 < W ∧ 0 < H ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m,
      EnergyWell N T k 1 (constrainedEnergy A m 0 1 r) r C 0 a g L η W H 0 := by
  obtain ⟨b,hb,h⟩ := classical_gap S k
  obtain ⟨r,C,a,c,L,η,W,H,hr,hC,ha,hc,hL,hη,hW,hH,he⟩ := uniform_minimum A hA k hb
  refine ⟨r,C,a,b/4,L,η,W,H,hr,hC,ha,by positivity,hL,hη,hW,hH,?_⟩
  intro N T _ _ m
  have hf := h N T m
  rw [← identity_reference A hA] at hf
  obtain ⟨x,hx⟩ := he N T 1 (fun _ _ _ _ => rfl) le_rfl hc.le identity_flat m (by simp) hf
  have hz := hx.minimum.size
  rw [mul_zero] at hz
  rwa [norm_eq_zero.mp (hz.antisymm (norm_nonneg _))] at hx

end KS.Flat
