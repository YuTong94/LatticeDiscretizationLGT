import KSRefinement.InteriorError
import KSRefinement.LevelChart

/-!
# Weighted stability on a convex coordinate patch

The mean value theorem is used on each output coordinate. The segment
parameter may depend on the coordinate, which causes no loss in a
weighted supremum bound.
-/
noncomputable section
namespace KS.Decay
open Real Matrix Metric Set
open scoped Matrix

variable {I J Z : Type} [Fintype I] [Fintype J] [PseudoMetricSpace Z]
  {p : I → Z} {q : J → Z} {z : Z} {R r η θ C D : ℝ}
  {x w : I → ℝ} {f : (I → ℝ) → J → ℝ}

theorem InteriorError.best (p : I → Z) (z : Z) (R η : ℝ) (x : I → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ InteriorError p z R η C x ∧
      ∀ D, 0 ≤ D → InteriorError p z R η D x → C ≤ D := by
  let y := fun i => innerWeight z R η (p i) * x i
  have he (i : I) : ‖y i‖ = innerWeight z R η (p i) * |x i| := by
    rw [Real.norm_eq_abs,show y i = _ from rfl,abs_mul,abs_of_pos (innerWeight_pos ..)]
  exact ⟨‖y‖,norm_nonneg _,fun i => (he i).symm.trans_le (norm_le_pi_norm y i),
    fun D hd h => (pi_norm_le_iff_of_nonneg hd).mpr fun i => (he i).trans_le (h i)⟩

variable [DecidableEq I]

theorem InteriorError.segment {s : Set (I → ℝ)} (hs : Convex ℝ s)
    (hx : x ∈ s) (hw : w ∈ s)
    (A : (I → ℝ) → Matrix J I ℝ)
    (hf : ∀ v ∈ s, HasFDerivAt f (Matrix.toLin' (A v)).toContinuousLinearMap v)
    (h : ∀ v ∈ s, InteriorError q z R η C (A v *ᵥ (x-w))) :
    InteriorError q z R η C (f x - f w) := by
  let L := fun t : ℝ => w + t • (x-w)
  have hl (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : L t ∈ s := by
    have he : L t = (1-t) • w + t • x := by
      simp only [L,smul_sub,sub_smul,one_smul]
      abel
    rw [he]
    exact hs hw hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)
  intro i
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u => f (L u) i) ((A (L t) *ᵥ (x-w)) i) t := by
    have he : HasDerivAt L (x-w) t := by
      simpa [L] using ((hasDerivAt_id' t).smul_const (x-w)).const_add w
    exact hasDerivAt_pi.mp ((hf _ (hl t ht)).comp_hasDerivAt t he) i
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun u => f (L u) i)
    (fun u => (A (L u) *ᵥ (x-w)) i) zero_lt_one
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Ioo_subset_Icc_self hu))
  have hb := h _ (hl t (Ioo_subset_Icc_self ht)) i
  rw [he,sub_zero,div_one,show L 1 = x by simp [L],show L 0 = w by simp [L]] at hb
  exact hb

theorem InteriorError.map {s : Set (I → ℝ)} (hs : Convex ℝ s)
    (hx : x ∈ s) (hw : w ∈ s) (h : InteriorError p z R η D (x-w))
    (A : (I → ℝ) → Matrix J I ℝ)
    (hf : ∀ v ∈ s, HasFDerivAt f (Matrix.toLin' (A v)).toContinuousLinearMap v)
    (ha : ∀ v ∈ s, ExpRows q p θ C (A v)) (hη : 0 ≤ η) (ht : η ≤ θ) (hd : 0 ≤ D) :
    InteriorError q z R η (C*D) (f x - f w) :=
  InteriorError.segment hs hx hw A hf (fun v hv => h.mulVec (ha v hv) hη ht hd)

variable [DecidableEq J] {A : Matrix J I ℝ} {H : Matrix I J ℝ}

theorem LevelChart.interior (hc : LevelChart p A H f r θ)
    (hx : ‖x‖ ≤ r) (hw : ‖w‖ ≤ r) (hη : 0 ≤ η) (ht : η ≤ θ) (hd : 0 ≤ D)
    (h : InteriorError p z R η D (rectify A H f x - rectify A H f w)) :
    InteriorError p z R η (2*D) (x-w) := by
  obtain ⟨C,hC,hv,hmin⟩ := InteriorError.best p z R η (x-w)
  have hh := hv.map (convex_closedBall (0 : I → ℝ) r)
    (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hw) (liftMatrix A H f)
    (fun v h => lifted_derivative A H (hc.diff (mem_closedBall_zero_iff.mp h)))
    (fun v h => hc.rows v (mem_closedBall_zero_iff.mp h)) hη ht hC
  have he := h.sub hh
  rw [rectify,rectify,add_sub_add_comm,add_sub_cancel_right] at he
  have hm := hmin _ (by positivity) he
  exact hv.weaken hη le_rfl le_rfl (by linarith)

end KS.Decay
