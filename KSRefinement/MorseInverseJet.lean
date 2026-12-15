import KSRefinement.ForwardJet
import KSRefinement.InteriorJet

/-!
# Uniform derivatives of the inverse Morse substitution

The actual scalar cutoff takes values strictly inside three quarters
of the cutoff radius. This leaves a uniform margin for interpolation.
-/
noncomputable section
namespace KS
open Flat Smooth Decay Grid Filter Topology Block Real
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

namespace Flat
variable {I : Type} [Fintype I] {u : ℝ}

theorem trimBox_tight (hu : 0 < u) (w : I → ℝ) : ‖trimBox u w‖ < 3/4*u := by
  refine (pi_norm_lt_iff (by positivity : 0 < 3/4*u)).mpr fun i => ?_
  rw [trimBox,Real.norm_eq_abs,trim]
  rcases lt_or_ge |w i| (3/4*u) with h|h
  · rw [abs_mul,abs_of_nonneg (smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans_lt h
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [sq_abs] at hs
  have he : 2 ≤ 4*(w i)^2/u^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  rw [smoothTransition.zero_of_nonpos (by linarith),zero_mul,abs_zero]
  positivity

theorem trimBox_bound (hu : 0 < u) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Type, ∀ [Fintype I], ∀ w : I → ℝ, AtBound n (trimBox u) w C := by
  obtain ⟨C,hc,h⟩ := trim.bound hu n
  have hC := zero_le_one.trans hc
  refine ⟨C,hC,?_⟩
  intro I _ w
  refine AtBound.pi hC fun i => ⟨hC,contDiffAt_pi.mp (trimBox_smooth u n).contDiffAt i,
    fun l hl => ?_⟩
  let L : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact norm_le_pi_norm x i
  change ‖iteratedFDeriv ℝ l (trim u ∘ L) w‖ ≤ C
  rw [L.iteratedFDeriv_comp_right (trim.smooth u n) w (by exact_mod_cast hl)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_)
  · exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL)
  simpa using h.estimate l hl (L w)

end Flat

namespace Tile.ShellChart
variable {S : Schedule} {A : Interaction S} {k N T m : ℕ} [NeZero N] [NeZero T]
  {U : SpaceTime N T} {v w : Source N T k → ℝ} (Q : ShellChart A k)

def innerRadius := 3/4*Q.domainRadius
def backward (m : ℕ) (U : SpaceTime N T) :=
  inverseMorse (Q.energy m U) (Q.center m U) Q.d.domain

theorem inner_lt : Q.innerRadius < Q.domainRadius := by
  unfold innerRadius
  linarith [Q.domainRadius_pos]

theorem domain_lt : Q.domainRadius < Q.d.domain := by
  have hs := morse_margin Q.d.inverse_pos Q.P.top.room
  unfold domainRadius
  linarith

theorem jacobian_jet (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ v, ‖v‖ < Q.innerRadius →
        MatrixJet n (finePos N T k) (finePos N T k) a (jacobian (Q.forward m U)) v := by
  obtain ⟨C,hc,h⟩ := Q.jacobian_bound hA hR (n+1)
  obtain ⟨a,ha⟩ := interior_jet n Q.inner_lt (Q.rootCost.add Q.correctionCost) hc
  refine ⟨a,?_⟩
  intro N T _ _ m U hu v hv i j
  exact ha _ _ _ _ _ (fun z hz => h N T m U hu z hz i j)
    (fun z hz => Q.jacobian_entry hu hz m i j) v hv

theorem backward_inner (hu : Q.near U) (hw : ‖w‖ < 3/4*Q.P.u) (m : ℕ) :
    ‖Q.backward m U w‖ < Q.innerRadius := by
  letI := fineMetric N T k
  have hu' : 3/4*Q.P.u < Q.P.u := by linarith [Q.P.cutoff]
  have hf := (Q.center_control hu m).2
  refine (hf.inverse_size Q.d.window (hw.trans (hu'.trans Q.P.top.room))).trans_lt ?_
  rw [innerRadius,domainRadius]
  linarith [mul_lt_mul_of_pos_left hw Q.d.inverse_pos]

theorem backward_jacobian (hu : Q.near U) (hw : ‖w‖ < Q.P.u) (m : ℕ) :
    jacobian (Q.backward m U) =ᶠ[𝓝 w]
      (fun v => (jacobian (Q.forward m U) v)⁻¹) ∘ Q.backward m U := by
  letI := fineMetric N T k
  have hf := (Q.center_control hu m).2
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hw)] with z hz
  exact jacobian_derivative (hf.inverse_on_ball Q.d.window
    ((show ‖z‖ < Q.P.u from hz).trans Q.P.top.room)).1

def jacobianCost : KernelCost :=
  ⟨Q.d.ρ,2*Q.d.inverse,Q.d.decay,(mul_pos zero_lt_two Q.d.inverse_pos).le⟩

theorem backward_bound (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ w, ‖w‖ < 3/4*Q.P.u → AtBound n (Q.backward m U) w C := by
  obtain ⟨V,hV⟩ := cell_profile k
  obtain ⟨a,ha⟩ := Q.jacobian_jet hA hR n
  let b := a.inverse Q.jacobianCost V n
  refine ⟨b.implicitCost V Q.domainRadius n,b.implicit_nonneg _ _ Q.domainRadius_pos.le,?_⟩
  intro N T _ _ m U hu w hw
  letI := fineMetric N T k
  have hu' : 3/4*Q.P.u < Q.P.u := by linarith [Q.P.cutoff]
  have hf := (Q.center_control hu m).2
  have hv := Q.backward_inner hu hw m
  have hs := (hf.inverse_on_ball Q.d.window (hw.trans (hu'.trans Q.P.top.room))).2.1 n
  obtain ⟨hi,_,hr,_⟩ := hf.inverse_rows Q.d.window (hv.trans (Q.inner_lt.trans Q.domain_lt)).le
  have hh := (ha N T m U hu _ hv).inverse (hV N T).1
    (Matrix.det_ne_zero_of_right_inverse hi) (b := Q.jacobianCost) hr
  exact hh.implicit_bound (hV N T).1 hs (hv.trans Q.inner_lt).le (Q.backward_jacobian hu (hw.trans hu') m)

end Tile.ShellChart
end KS
