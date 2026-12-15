import KSRefinement.AdjustedLinear

/-!
# Uniform second-order Taylor estimate for the new representative

The comparison cube side is a common multiple of the physical periods.
The only finite-volume term comes from replacing the original tree
coordinates, before the smooth link map is applied.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)

open Smooth Box Real Cover
variable {i : ℕ} {p q : ChartData N T k}
open Torus
variable {a : KernelCost} {s C R G μ : ℝ}

theorem commonCube_fits (h : Box.Fits N T R) :
    Box.Fits (commonCube N T+1) (commonCube N T+1) R := by
  have hh := (le_max_left N T).trans (commonCube_spec N T).2.2
  have ht := h.1.trans_le (Nat.cast_le.mpr (hh.trans (Nat.le_succ _)))
  exact ⟨ht,ht⟩

theorem edgeTriple_diff (b : Site → Color) (u v w : Target N T → ℝ) (e : Bond N T) :
    ‖edgeTriple b u e - edgeTriple b v e - ((0,colorAt e w,0) : GaugeTriple)‖ ≤
      ‖u-v-w‖ := by
  have hh := colorAt_bound e (u-v-w)
  rw [map_sub,map_sub] at hh
  simpa only [edgeTriple,Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,
    max_eq_left (norm_nonneg _),max_eq_right (norm_nonneg _)] using hh

theorem TaylorControl.adjusted_cubic {Q : ShellChart A k} (ht : Q.TaylorControl s C a)
    (hg : GaugeControl k S.c μ G) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ p : ChartData N T k,
      ‖p‖ < min s 1 → ∀ R, 0 ≤ R → Box.Fits N T R →
      ‖Q.adjusted m p - Q.adjustedFirst N T m p - (2:ℝ)⁻¹ • Q.adjustedSecond N T m p p‖ ≤
        B * (a.size * exp (-a.rate*R) + ‖p‖^3) := by
  let D := max (max C G) a.size
  have hd : 0 ≤ D := a.nonneg.trans (le_max_right ..)
  have hC : C ≤ D := (le_max_left ..).trans (le_max_left ..)
  obtain ⟨B,hb,hh⟩ := substitute_cubic (adjust_smooth 3) hd
  refine ⟨B,hb,?_⟩
  intro N T _ _ m p hp R hR hz
  obtain ⟨hp',hu⟩ := lt_min_iff.mp hp
  let δ := a.size * exp (-a.rate*R)
  let v := Q.fullFirst N T m p
  let w := (2:ℝ)⁻¹ • Q.fullSecond N T m p p
  let u := fullAngles N T k (Q.finiteAngles m p)
  have hδ := mul_nonneg a.nonneg (exp_pos (-a.rate*R)).le
  have hδ' : δ ≤ D := (mul_le_of_le_one_right a.nonneg
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a.pos.le) hR))).trans
      (le_max_right ..)
  have he : ‖u-v-w‖ ≤ δ + D * ‖p‖^3 := by
    have hx := (fullAngles_bound _).trans
      (ht.error N T m (commonCube N T) p hp' R hR hz (commonCube_fits hz))
    rw [map_sub,map_sub,quadraticAngle,map_smul] at hx
    exact hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hC (by positivity)))
  have hw : ‖w‖ ≤ D * ‖p‖^2 := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
    apply (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (2:ℝ)⁻¹ ≤ 1)).trans
    exact (ht.fullSecond_le m p p).trans (by rw [sq,← mul_assoc]; gcongr)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hb (add_nonneg hδ (by positivity)))).mpr fun e => ?_
  let b := linearGauge (2^m) k S.c p.1
  let z : GaugeTriple := (0,colorAt e.1 w,0)
  have hz' : ‖z‖ ≤ D * ‖p‖^2 := by
    simpa only [z,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),
      max_eq_right (norm_nonneg _)] using (colorAt_bound e.1 w).trans hw
  have hy := (ht.firstTriple_le hg m p e.1).trans
    (mul_le_mul_of_nonneg_right (le_max_left (max C G) a.size) (norm_nonneg _))
  have hX : ‖edgeTriple b u e.1 - Q.firstTriple N T m e.1 p - z‖ ≤ δ+D*‖p‖^3 := by
    rw [Q.firstTriple_apply]
    exact (edgeTriple_diff b u v w e.1).trans he
  have hy' := hh _ _ _ _ _ (norm_nonneg _) hu.le hδ hδ' hy hz' hX
  have hz₀ : fderiv ℝ adjust 0 z = colorAt e.1 w := by
    rw [adjust_first]
    simp [z]
  rw [adjust_zero,sub_zero,hz₀] at hy'
  have ha := (norm_le_pi_norm _ e.2).trans hy'
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,adjustedFirst_apply,
    adjustedSecond_apply,smul_add]
  exact ha

end KS.Tile.ShellChart
