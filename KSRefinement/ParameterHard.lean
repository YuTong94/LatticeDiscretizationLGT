import KSRefinement.ParameterLinks

/-!
# Mixed derivatives of the hard constraint in the incoming field and the free variables

Work near the trivial field, on a common ball for all cubic periods.
The identity-background hard constraint supplies the grouped output
in absolute coordinates. There is one more link quotient at the end.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Grid Cube Smooth Filter Topology Cover Finset
open scoped Classical
set_option synthInstance.maxSize 1024

variable {i k n : ℕ} {s r : ℝ} {p : LogField × CubeSlice i k}

def jointHard (i k : ℕ) (p : LogField × CubeSlice i k) :=
  hard (i+1) (i+1) k (cubeLinks i p.1) p.2

def hardAbsolute (i k : ℕ) (p : LogField × CubeSlice i k) :=
  hard (i+1) (i+1) k 1 (absolute i k p)

structure JointRadius (k : ℕ) (s r : ℝ) : Prop where
  pos : 0 < s
  small : s ≤ 1
  single : 6*s < Chart.width/4
  grouped : 16^k*(6*s) < Chart.width/4
  inward : 4*coordCost*(3*s) < min r (1/3)

theorem joint_radius (k : ℕ) (hr : 0 < r) : ∃ s : ℝ, JointRadius k s r := by
  have hw := Chart.width_pos
  obtain ⟨a,ha,h₁⟩ := small_multiple 6 (show 0 < Chart.width/4 by positivity)
  obtain ⟨b,hb,h₂⟩ := small_multiple (16^k*6) (show 0 < Chart.width/4 by positivity)
  obtain ⟨c,hc,h₃⟩ := small_multiple (4*coordCost*3) (show 0 < min r (1/3) by positivity)
  let t := min (min 1 a) (min b c)
  have ht : 0 < t := by unfold t; positivity
  have ha' : t ≤ min 1 a := min_le_left ..
  have hb' : t ≤ min b c := min_le_right ..
  refine ⟨t,ht,ha'.trans (min_le_left ..),h₁ _ ht.le (ha'.trans (min_le_right ..)),?_,?_⟩
  · rw [← mul_assoc]
    exact h₂ _ ht.le (hb'.trans (min_le_left ..))
  · rw [← mul_assoc]
    exact h₃ _ ht.le (hb'.trans (min_le_right ..))

namespace JointRadius
variable (h : JointRadius k s r)
include h

theorem size (hp : ‖p‖ ≤ s) : ‖absolute i k p‖ < min r (1/3) := by
  have hs := h.pos
  exact (absolute_size (cubeLinks_small i ((norm_fst_le p).trans hp))
    ((norm_snd_le p).trans (hp.trans (by linarith)))).trans_lt h.inward

theorem realize_eq (hp : ‖p‖ ≤ s) :
    background (i+1) (i+1) k 1 (absolute i k p) =
      background (i+1) (i+1) k (cubeLinks i p.1) p.2 := by
  apply absolute_background (repeats (cubeInput i p.1)) (cubeLinks_small i ((norm_fst_le p).trans hp))
  linarith [h.single,norm_snd_le p]

theorem quotient (hp : ‖p‖ ≤ s) (e : Target (i+1) (i+1)) :
    jointHard i k p e = linkQuotient (extract e.1 (hardAbsolute i k p),
      edgeL (readEdge i (site e.1.1,e.1.2)) p.1) e.2 := by
  let a : Edge := (site e.1.1,e.1.2)
  let U := background (i+1) (i+1) k (cubeLinks i p.1) p.2
  have hu : Binary.Small (6*s) U := by
    intro l
    exact (background_gap (cubeLinks_small i ((norm_fst_le p).trans hp)) p.2 l).trans
      (by linarith [norm_snd_le p])
  have he : extract e.1 (hardAbsolute i k p) = angle (Binary.raw^[k] U a) := by
    change angle (Binary.raw^[k] (background _ _ _ 1 (absolute i k p)) a *
      ((1 : Links) a)⁻¹) = _
    rw [h.realize_eq hp,Pi.one_apply,inv_one,mul_one]
  change angle (Binary.raw^[k] U a * (cubeLinks i p.1 a)⁻¹) e.2 = _
  rw [linkQuotient,he,rotate_angle (((hu.grouped k) a).trans_lt h.grouped),cubeLinks_eq]

end JointRadius

theorem hard_uniform (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x : CubeSlice i k,
    ‖x‖ ≤ r → AtBound n (hard (i+1) (i+1) k 1) x C := by
  obtain ⟨r,hr,h⟩ := hard_derivatives k
  choose M hm hh using h
  refine ⟨r,hr,fun n => ⟨∑ j ∈ range (n+1), M j,
    sum_nonneg (fun j _ => (hm j).le),fun i x hx => ?_⟩⟩
  have H (j) := hh j _ _ _ (identity_flat.weaken hr.le) x hx
  exact ⟨sum_nonneg (fun j _ => (hm j).le),(H n).1,fun j hj => (H j).2.trans
    (single_le_sum (f := M) (fun l _ => (hm l).le) (mem_range.mpr (Nat.lt_succ_of_le hj)))⟩

theorem joint_hard :
    ∀ k : ℕ, ∃ s : ℝ, 0 < s ∧ ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ i, ∀ p,
      ‖p‖ < s → AtBound n (jointHard i k) p D := by
  intro k
  obtain ⟨r,hr,h⟩ := hard_uniform k
  obtain ⟨s,hs⟩ := joint_radius k hr
  refine ⟨s,hs.pos,fun n => ?_⟩
  obtain ⟨C,hc,hc'⟩ := h n
  obtain ⟨M,_,hm⟩ := absolute_bound n
  let B := AtBound.compCost n C M
  obtain ⟨D,hd,hd'⟩ := linkQuotient_bound n (max B 1)
  refine ⟨AtBound.compCost n D (max B 1),AtBound.compCost_nonneg n hd _,
    fun i p hp => AtBound.pi (AtBound.compCost_nonneg n hd _) fun e => ?_⟩
  have ha := hm i k p (hp.le.trans hs.small)
  have hf : AtBound n (hardAbsolute i k) p B := AtBound.comp (f := absolute i k) (x := p)
    (hc' i _ ((hs.size hp.le).le.trans (min_le_left ..))) ha
  let L := edgeL (readEdge i (site e.1.1,e.1.2))
  let P (q : LogField × CubeSlice i k) := (extract e.1 (hardAbsolute i k q),L q.1)
  have hl := (AtBound.unitBall (hp.le.trans hs.small) n).fst.contraction L (edgeL_le _)
  have hpair : AtBound n P p (max B 1) :=
    (hf.contraction (extract e.1) (fun _ => extract_bound _ _)).prod hl
  refine ((AtBound.comp (f := P) (x := p) (hd' _ hpair.value) hpair).proj e.2).congr ?_
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hp)] with q hq
  exact hs.quotient (p := q) (le_of_lt hq) e

end KS.Tile.ShellChart
