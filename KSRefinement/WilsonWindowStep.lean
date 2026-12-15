import KSRefinement.WilsonWindowSource
import KSRefinement.WilsonRestartSmoothing

/-!
# One time step of relative stability

The bootstrap restarts with a fresh square-root weight at the
left endpoint. Only the value crosses from one step to the next.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set Smooth Finset
variable {J K A B C E : ℝ} {f g X : Data N} {U : Config N}
  {x : Vertex N} {i : Fin 2} {a b t : ℝ} {s : Set ℝ}
variable {V W : ℝ → Config N} {R : ℝ → Data N}
variable {H : Framed V (reference W) a b} {L d u r : ℝ} {v : Vertex N}
variable {e : ℝ}
namespace Window
variable (h : Window V W K a b)
include h

theorem segment (hd : a ≤ d) (he : e ≤ b) (hw : e-d ≤ 1)
    (hk : K^6*(e-d)^(1/2:ℝ) ≤ 1) (hs : Remains H d)
    (hl : L ≤ 1) (hm : mesh N ≤ L) (hi : 8*‖gapField H d‖ ≤ L) :
    OnSlab H d e L := by
  have hp := h.scale.pos
  have hL := (mesh_pos _).trans_le hm
  let F := fun t (i : Directions N) => para i.val (t-d) (gapField H t)
  have hc (i : Directions N) : ContinuousOn (fun t => F t i) (Icc d e) :=
    para_cont i.val ((h.continuous H).mono (Icc_subset_Icc hd he))
      (continuousOn_id.sub continuousOn_const)
  have h₀ (i : Directions N) : F d i < L := by
    unfold F
    rw [sub_self,para_zero]
    linarith only [hi,hL]
  have hb (u : ℝ) (hu : u ∈ Ioc d e) (hh : ∀ y ∈ Icc d u, ∀ i, F y i ≤ L)
      (i : Directions N) : F u i < L := by
    have hy : OnSlab H d u L := fun y hy v hv => hh y hy ⟨v,hv⟩
    have ht := hu.2.trans he
    have hw' := (sub_le_sub_right hu.2 d).trans hw
    have hd' := fun y (hy' : y ∈ Ioo d u) => h.source hd ht hw' hs hl hm hy hy'
    refine lt_of_le_of_lt (duhamel_restart hu.1 hw' i.property
      ((h.continuous H).mono (Icc_subset_Icc hd ht)) (A := K^5*L) (by positivity) hd') ?_
    have hr := sub_pos.mpr hu.1
    have hg : K^6*(u-d)^(1/2:ℝ) ≤ 1 := by
      refine le_trans ?_ hk
      gcongr
      exact hu.2
    have hm' : 200*K^5*(u-d)^(1/2:ℝ) ≤ 1 := by
      refine le_trans ?_ hg
      rw [show K^6 = K*K^5 by ring]
      gcongr
      linarith only [h.scale.large]
    linarith only [mul_le_mul_of_nonneg_right hm' hL.le, hi, hL]
  exact fun t ht v hv => (finite_barrier hc h₀ hb t ht ⟨v,hv⟩).le

end Window
end KS.SpatialFlow.Local
