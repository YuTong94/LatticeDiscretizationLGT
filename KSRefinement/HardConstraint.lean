import KSRefinement.ConstraintBox

/-!
# Uniform entrance into the hard-constraint chart

One radius works simultaneously for all fine fields and all coarse
backgrounds at a fixed grouping. The smallness threshold precedes
both the curvature and the choice of the fields.
-/
noncomputable section
namespace KS.Cube
open Cover Axial Filter Topology

def Interior (r : ℝ) (Z : Coordinates) := ∀ e, ‖Z e‖ < r

structure Domain (k : ℕ) (r η : ℝ) : Prop where
  recover : ∀ U, Axial.Regular η U →
    let B := Binary.raw^[k] U
    let Z := coords (2^k) U B
    Interior r Z ∧ realize (2^k) B Z = fixed (2^k) U ∧ constraint k B Z = 0
  unique : ∀ U B Z, Interior r Z → realize (2^k) B Z = fixed (2^k) U →
    Z = coords (2^k) U B
  exact : ∀ B, Axial.Regular (640^k*η) B → ∀ Z, Interior r Z →
    (constraint k B Z = 0 ↔ Binary.raw^[k] (realize (2^k) B Z) = B)

theorem domain (k : ℕ) : ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ Domain k r η := by
  obtain ⟨u,hu,hinv⟩ := unique_realization
  have hw := Chart.width_pos
  let r := min u (Chart.width / (4 * (16:ℝ)^k * 6))
  have hr : 0 < r := lt_min hu (by positivity)
  have ht : 16^k * (3*r + 8*(640^k*(0:ℝ))) < Chart.width/4 := by
    have ha := (le_div_iff₀ (by positivity : (0:ℝ) < 4 * 16^k * 6)).mp
      (min_le_right u (Chart.width / (4 * (16:ℝ)^k * 6)))
    change r * _ ≤ _ at ha
    linarith only [ha,hw]
  have he : ∀ᶠ η : ℝ in 𝓝[>] 0, deviationCost k * η < Chart.width/4 ∧
      coordCost * deviationCost k * η < r ∧
      16^k * (3*r + 8*(640^k*η)) < Chart.width/4 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have ha : ContinuousAt (fun x : ℝ => deviationCost k * x) 0 := by fun_prop
    have hb : ContinuousAt (fun x : ℝ => coordCost * deviationCost k * x) 0 := by fun_prop
    have hc : ContinuousAt (fun x : ℝ => 16^k*(3*r+8*(640^k*x))) 0 := by fun_prop
    exact (ha.eventually (gt_mem_nhds (by simp [hw]))).and
      ((hb.eventually (gt_mem_nhds (by simp [hr]))).and (hc.eventually (gt_mem_nhds ht)))
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨η,hη,ha,hb,hc⟩ := (hp.and he).exists
  refine ⟨r,η,hr,hη,?_⟩
  constructor
  · intro U h
    exact ⟨fun e => (coords_bound k h hη.le e).trans_lt hb,coords_realize k h hη.le ha,
      coords_solution k h hη.le ha⟩
  · exact fun U B Z hz => hinv _ _ _ _ fun e => (hz e).trans_le (min_le_left ..)
  exact fun B h Z hz => box_iff k h (by positivity) hr.le (fun e => (hz e).le) hc

end KS.Cube
