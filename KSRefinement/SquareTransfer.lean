import KSRefinement.MixedInterior

/-!
# Transfer through the positive matrix square root

The rectangular difference of two square roots solves the Sylvester
equation with right hand side equal to the difference of their squares.
The paired inverse controls the error up to either boundary.
-/
noncomputable section
namespace KS.Decay.Mixed
open Real Finset
open scoped Matrix

variable {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  {S : Matrix X X ℝ} {T : Matrix Y Y ℝ} {P : Matrix X Y ℝ} {p : X → Z} {z : Z}
  {R η ρ θ U D q C G W : ℝ}

def inverseCost (G D : ℝ) := G*G/((D⁻¹+D⁻¹)/2)

theorem inverse_rows (hs : RootBound θ U D S) (ht : RootBound θ U D T)
    (he : 0 < θ) (hd : 0 < D) (hr : 0 < ρ)
    (hq : 0 < q) (hq' : q ≤ 1) (hu : q*(U+U) ≤ (D⁻¹+D⁻¹)/2)
    (heq : 4*ρ = q*θ/2)
    (hx : ∀ i : X, ∑ j, exp (-ρ*dist i j) ≤ G)
    (hy : ∀ i : Y, ∑ j, exp (-ρ*dist i j) ≤ G) :
    Rows (4*ρ) (inverseCost G D) (sylvester S T)⁻¹ := by
  have hb : 0 < D⁻¹+D⁻¹ := by positivity
  have gap := sylvester_gap (hs.gap he.le hd) (ht.gap he.le hd)
  have hs' := sylvester_symm (transpose_posDef hs.pos) (transpose_posDef ht.pos)
  have hg (r : X × Y) : ∑ j, exp (-(q*θ/2)*dist r j) ≤ G*G := by
    refine le_trans (sum_le_sum fun j _ => ?_) (pair_growth hr.le hx hy r)
    rw [exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  have hi := resolvent_rows gap hb hs' (sylvester_rows hs.rows ht.rows)
    he.le hq.le hq' hu hg (le_refl (0:ℝ))
  rw [heq]
  simpa only [shift,zero_smul,add_zero,inverseCost] using hi

omit [PseudoMetricSpace X] [PseudoMetricSpace Y] in
theorem sylvester_defect (ht : Tᵀ = T) (P : Matrix X Y ℝ) :
    sylvester S T *ᵥ entries (defect P P S T) = entries (defect P P (S*S) (T*T)) := by
  rw [sylvester_matrix,ht,defect,defect,Matrix.mul_sub,Matrix.sub_mul]
  simp only [Matrix.mul_assoc,sub_add_sub_cancel]

theorem square_transfer (hs : RootBound θ U D S) (ht : RootBound θ U D T)
    (hθ : 0 ≤ θ) (hd : 0 < D) (hi : Rows (4*ρ) W (sylvester S T)⁻¹)
    (hp : ∀ i j, dist (p i) (p j) = dist i j)
    (hw : 0 ≤ W) (he : 0 ≤ η) (hl : η ≤ ρ) (hc : 0 ≤ C) (hg : 0 ≤ G)
    (hx : ∀ i : X, ∑ j, exp (-ρ*dist i j) ≤ G)
    (hy : ∀ i : Y, ∑ j, exp (-ρ*dist i j) ≤ G)
    (h : Transfers p z R η C P P (S*S) (T*T)) :
    Transfers p z R η (G*(G*W*C)) P P S T := by
  have hb := sylvester_gap (hs.gap hθ hd) (ht.gap hθ hd)
  apply pair_apply hi hw hp he hl hc hg hx hy h
  rw [← sylvester_defect (transpose_posDef ht.pos),Matrix.mulVec_mulVec,
    hb.inv_mul (by positivity),Matrix.one_mulVec]

end KS.Decay.Mixed

namespace KS.Flat
open Decay Real Finset
open scoped Matrix Classical
set_option synthInstance.maxSize 1024

structure MixedControl (k : ℕ) (θ U D : ℝ) where
  rate : ℝ
  cost : ℝ
  pos : 0 < rate
  nonneg : 0 ≤ cost
  transfer : ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P],
    letI := fineMetric N T k
    letI := fineMetric M P k
    ∀ {A : Matrix (Source N T k) (Source N T k) ℝ}
      {B : Matrix (Source M P k) (Source M P k) ℝ},
    RootBound θ U D A → RootBound θ U D B →
    ∀ {F : Matrix (Source N T k) (Source M P k) ℝ} {z R η C},
    0 ≤ η → η ≤ rate → 0 ≤ C →
    Transfers (finePos N T k) z R η C F F (A*A) (B*B) →
    Transfers (finePos N T k) z R η (cost*C) F F A B

theorem mixed_control (k : ℕ) {θ U D : ℝ} (he : 0 < θ) (hd : 0 < D) :
    Nonempty (MixedControl k θ U D) := by
  have hb : 0 < D⁻¹+D⁻¹ := by positivity
  obtain ⟨q,hq,hq',hs⟩ := choose_fraction hb (U+U)
  let ρ := q*θ/8
  have hr : 0 < ρ := by unfold ρ; positivity
  obtain ⟨G,hg,hv⟩ := fine_growth k hr
  have hc : 0 ≤ Mixed.inverseCost G D := by unfold Mixed.inverseCost; positivity
  refine ⟨⟨ρ,G*(G*Mixed.inverseCost G D),hr,by positivity,?_⟩⟩
  intro N T M P _ _ _ _ A B hA hB F z R η C hη hη' hC h
  letI := fineMetric N T k
  letI := fineMetric M P k
  have hx (i : Source N T k) : ∑ j, exp (-ρ*dist i j) ≤ G := hv N T (finePos N T k i)
  have hy (i : Source M P k) : ∑ j, exp (-ρ*dist i j) ≤ G := hv M P (finePos M P k i)
  have hi := Mixed.inverse_rows hA hB he hd hr hq hq' hs (by unfold ρ; ring) hx hy
  rw [mul_assoc G]
  exact Mixed.square_transfer hA hB he.le hd hi (fun _ _ => rfl) hc hη hη' hC hg.le hx hy h

end KS.Flat
