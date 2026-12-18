import KSRefinement.TrackColumn

/-!
# Oscillation under changing one terminal link

A straight segment in the ambient quaternion coordinate stays in
the small chart even though it need not lie on the group.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

open Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x : E}
  {A B C D : ℝ} {f g : E → Motion N} {a : E → ℝ}

variable {p : Data N} {v : ℝ → Motion N} {l : ℝ}

variable {e : Link N} {j : Fin 3}
variable {H K : Data N → ℝ}
open Hamiltonian
variable {i : Link N × Fin 3}
variable {x₀ : Angular N} {δ : ℝ}
open Hamiltonian.Poly
variable {q : Data N} {u v₀ : Quat}

structure Core (p : Data N) : Prop where
  left : ‖p.1‖ ≤ 1
  chord : ‖p.2.1 - p.1‖ < 1/4096
  time : |p.2.2| < 1/4096

theorem Core.safe (h : Core p) : Safe p :=
  safe_of_short (h.left.trans_lt (by norm_num)) (h.chord.trans (by norm_num))
    (h.time.trans (by norm_num))

theorem Interior.core (h : Interior U W s) : Core (inputs U W s) := by
  refine ⟨base_le U,?_,h.time.trans (by norm_num [radius])⟩
  change ‖base W - base U‖ < 1/4096
  have he := (colors_norm_lt radius_pos).mp h.size
  rw [← terminal_velocity U W h.near]
  refine (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/4096)).mpr fun e => ?_
  change ‖((Cube.rotate (colors (velocity U W) e) * U e.1 e.2 : SU2) : Quat) -
    (U e.1 e.2 : Quat)‖ < _
  rw [← Axial.gap_ratio,mul_inv_cancel_right]
  exact (rotate_gap _).trans_lt ((mul_lt_mul_of_pos_left (he e)
    (by norm_num : (0:ℝ) < 3)).trans_le (by norm_num [radius]))

def offset (p : Data N) (e : Link N) := p.2.1 e - p.1 e

theorem Core.offset_lt (h : Core p) (e : Link N) : ‖offset p e‖ < 1/4096 :=
  (norm_le_pi_norm (p.2.1 - p.1) e).trans_lt h.chord

def shift (p : Data N) (e : Link N) (v : Quat) := p + atLink e (v - offset p e)

omit [NeZero N] in
theorem shift_deriv (p : Data N) (e : Link N) (u : Quat) :
    HasFDerivAt (shift p e) (atLink e) u :=
  (((atLink e).hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const (offset p e))).const_add p)

omit [NeZero N] in
theorem shift_at (p : Data N) (e l : Link N) (v : Quat) :
    (shift p e v).2.1 l = if l = e then p.1 e + v else p.2.1 l := by
  simp only [shift,atLink_at,Prod.snd_add,Prod.fst_add,Pi.add_apply,place_at]
  split
  · rename_i he
    subst l; unfold offset; abel
  rw [add_zero]

omit [NeZero N] in
theorem shift_data (p : Data N) (e : Link N) (v : Quat) :
    (shift p e v).1 = p.1 ∧ (shift p e v).2.2 = p.2.2 := by
  simp [shift,atLink_at]

omit [NeZero N] in
theorem shift_self (p : Data N) (e : Link N) : shift p e (offset p e) = p := by
  simp [shift]

theorem Core.shift_mem (h : Core p) (e : Link N) (hu : ‖u‖ < 1/4096) : Core (shift p e u) := by
  have hh := shift_data p e u
  refine ⟨by rw [hh.1]; exact h.left,?_,by rw [hh.2]; exact h.time⟩
  refine (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/4096)).mpr fun l => ?_
  rw [Pi.sub_apply,shift_at,hh.1]
  split
  · rename_i he
    subst l; rwa [add_sub_cancel_left]
  exact h.offset_lt l

omit [NeZero N] in
theorem shift_take (U W V : Config N) (e : Link N) (s : ℝ) :
    shift (inputs U W s) e (offset (inputs U (Bond.take e W V) s) e) =
      inputs U (Bond.take e W V) s := by
  let p := inputs U W s
  let q := inputs U (Bond.take e W V) s
  have hh := shift_data p e (offset q e)
  refine Prod.ext hh.1 (Prod.ext (funext fun l => ?_) hh.2)
  rw [shift_at]
  by_cases he : l = e
  · subst l
    rw [ite_eq_left rfl,offset]
    exact add_sub_cancel _ _
  simp only [ite_eq_right he,inputs,base,Bond.take,Prod.mk.eta]

def Columns (H : Data N → ℝ) (C : ℝ) :=
  ∀ ⦃p⦄, Core p → ∀ e, AtBound 1 (column H e) p C

theorem Columns.change (h : Columns H C) (hg : Good H)
    (hp : Core p) (e : Link N) (hu : ‖u‖ < 1/4096) :
    |H p - H (shift p e u)| ≤ C := by
  let B := ball (0:Quat) (1/4096)
  have hm (z : Quat) (hz : z ∈ B) := hp.shift_mem e (mem_ball_zero_iff.mp hz)
  have hd (z : Quat) (hz : z ∈ B) : HasFDerivWithinAt (H ∘ shift p e)
      (column H e (shift p e z)) B z :=
    ((hg.diff (hm z hz).safe).hasFDerivAt.comp z (shift_deriv p e z)).hasFDerivWithinAt
  have ht := (convex_ball _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
    (fun z hz => (h (hm z hz) e).value) (mem_ball_zero_iff.mpr hu)
    (mem_ball_zero_iff.mpr (hp.offset_lt e))
  rw [comp_apply,comp_apply,shift_self,Real.norm_eq_abs] at ht
  refine ht.trans (mul_le_of_le_one_right (h hp e).nonneg ?_)
  exact (norm_sub_le _ _).trans (by linarith only [hp.offset_lt e,hu])

theorem Columns.take (h : Columns H C) (hg : Good H)
    (hp : Interior U W s) (e : Link N) (V : Config N)
    (hq : Interior U (Bond.take e W V) s) :
    |H (inputs U W s) - H (inputs U (Bond.take e W V) s)| ≤ C := by
  have hh := h.change hg hp.core e (hq.core.offset_lt e)
  rw [shift_take] at hh
  exact hh

end KS.Microscopic.Path
