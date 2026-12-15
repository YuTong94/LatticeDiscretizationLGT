import KSRefinement.PairDecay

/-!
# A uniform choice of exponents for the square-root equation

The number of fine coordinates per coarse cell is fixed by the grouping.
Only the growth constant of that geometry enters the paired inverse.
-/
noncomputable section
namespace KS.Flat
open Decay Finset Real
open scoped Classical Matrix

def FineRootControl (k : ℕ) (η U D ρ G W : ℝ) : Prop :=
  ∀ N T, ∀ [NeZero N] [NeZero T],
    letI := fineMetric N T k
    RootControl (Source N T k) η U D ρ G W

private theorem pair_control {X : Type} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    {η U D ρ G q : ℝ} (he : 0 < η) (hu : 0 < U) (hd : 0 < D)
    (hr : 0 < ρ) (hr' : 4*ρ ≤ η) (hg : 0 < G)
    (hq : 0 < q) (hq' : q ≤ 1) (hs : q*(U+U) ≤ (D⁻¹+D⁻¹)/2)
    (heq : 4*ρ = q*η/2) (hv' : ∀ i : X, ∑ j, exp (-ρ*dist i j) ≤ G) :
    RootControl X η U D ρ G (G*G/((D⁻¹+D⁻¹)/2)) := by
  have hb : 0 < D⁻¹+D⁻¹ := by positivity
  refine ⟨hr,hr',hu,hd,hg,by positivity,hv',?_⟩
  intro S R hS hT
  obtain ⟨gap,rows,symm⟩ := hS.pair hT he.le hd
  have growth (p : X × X) :
      ∑ j, exp (-(q*η/2)*dist p j) ≤ G*G := by
    refine le_trans (sum_le_sum fun j _ => ?_) (pair_growth hr.le hv' p)
    rw [exp_le_exp]
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    rw [← heq]
    linarith [hr]
  have hi := resolvent_rows gap hb symm rows he.le hq.le hq' hs growth (le_refl (0:ℝ))
  rw [heq]
  simpa only [shift,zero_smul,add_zero] using hi

theorem fine_root_control (k : ℕ) {η U D : ℝ} (he : 0 < η) (hu : 0 < U) (hd : 0 < D) :
    ∃ ρ G W : ℝ, 0 < ρ ∧ 4*ρ ≤ η ∧ 0 < G ∧ 0 < W ∧ FineRootControl k η U D ρ G W := by
  have hb : 0 < D⁻¹+D⁻¹ := by positivity
  obtain ⟨q,hq,hq',hs⟩ := choose_fraction hb (U+U)
  let ρ := q*η/8
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr' : 4*ρ ≤ η := by unfold ρ; nlinarith
  obtain ⟨G,hg,hv⟩ := fine_growth k hr
  refine ⟨ρ,G,G*G/((D⁻¹+D⁻¹)/2),hr,hr',hg,by positivity,?_⟩
  intro N T _ _
  letI := fineMetric N T k
  have hv' (i : Source N T k) : ∑ j, exp (-ρ*dist i j) ≤ G := hv N T (finePos N T k i)
  exact pair_control he hu hd hr hr' hg hq hq' hs (by unfold ρ; ring) hv'

end KS.Flat
