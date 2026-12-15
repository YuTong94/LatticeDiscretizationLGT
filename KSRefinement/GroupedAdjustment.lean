import KSRefinement.AdjustedRows
import KSRefinement.AdjustedPerturbation
import KSRefinement.UniformStep

/-!
# One set of reconstruction bounds for every allowed grouping

The periods, microscopic depth and position of the exceptional
group are unrestricted.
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
open Finset
variable {b : KernelCost} {z : Center N T}

theorem AdjustedControl.weaken {Q : ShellChart A k} {s' C' μ' : ℝ}
    (h : Q.AdjustedControl s C μ) (hs : 0 < s') (hs' : s' ≤ s)
    (hc : C ≤ C') (hm : 0 < μ') (hm' : μ' ≤ μ) : Q.AdjustedControl s' C' μ' := by
  have hd := h.nonneg.trans hc
  refine ⟨hs,hd,hm,fun N T _ _ m p hp => h.frame N T m p (hp.trans_le hs'),?_,?_,?_⟩
  · intro N T _ _ m p
    exact (h.first N T m p).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  · intro N T _ _ m p q
    exact (h.second N T m p q).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (norm_nonneg _))
  intro N T _ _ m p hp R hR hz
  exact (h.cubic N T m p (hp.trans_le hs') R hR hz).trans (mul_le_mul hc
    (add_le_add (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hm') hR)) le_rfl)
    (by positivity) hd)

theorem AdjustedRows.weaken {Q : ShellChart A k} (h : Q.AdjustedRows a)
    (hc : a.size ≤ b.size) (hm : b.rate ≤ a.rate) : Q.AdjustedRows b := by
  intro N T _ _ m e
  obtain ⟨h₁,h₂⟩ := h N T m e
  constructor
  · refine le_trans (sum_le_sum fun j _ => ?_) (h₁.trans hc)
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm dist_nonneg)) (abs_nonneg _)
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun l _ => ?_) (h₂.trans hc)
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hm (le_max_of_le_left dist_nonneg))) (abs_nonneg _)

end KS.Tile.ShellChart

namespace KS.Tile
open Block Decay Finset

theorem grouped_adjustment {S : Schedule} {A : Interaction S} (hA : A.Regular) :
    ∃ s : ℝ, ∃ a : KernelCost, 0 < s ∧ 1 ≤ a.size ∧
      ∀ k ≤ S.k, (charts A hA k).AdjustedControl s a.size a.rate ∧
        (charts A hA k).AdjustedRows a := by
  choose r C μ h using fun k => (charts A hA k).adjusted_control hA (charts_adequate A hA k)
  choose b hb using fun k => (charts A hA k).adjusted_rows hA (charts_adequate A hA k)
  let K := range (S.k+1)
  have hn : K.Nonempty := ⟨S.k,mem_range.mpr (Nat.lt_succ_self _)⟩
  let s := K.inf' hn r
  let η := K.inf' hn (fun k => min (μ k) (b k).rate)
  let D := K.sup' hn (fun k => max 1 (max (C k) (b k).size))
  have hs : 0 < s := (lt_inf'_iff hn).mpr fun k _ => (h k).radius
  have he : 0 < η := (lt_inf'_iff hn).mpr fun k _ => lt_min (h k).rate (b k).pos
  have hd (k) (hk : k ∈ K) : max 1 (max (C k) (b k).size) ≤ D := le_sup' (fun k => max 1 (max (C k) (b k).size)) hk
  have hD : 1 ≤ D := (le_max_left ..).trans (hd S.k (mem_range.mpr (Nat.lt_succ_self _)))
  refine ⟨s,⟨η,D,he,zero_le_one.trans hD⟩,hs,hD,?_⟩
  intro k hk
  have ht : k ∈ K := mem_range.mpr (Nat.lt_succ_of_le hk)
  have hr : η ≤ min (μ k) (b k).rate := inf'_le (fun k => min (μ k) (b k).rate) ht
  have hu := (le_max_right ..).trans (hd k ht)
  exact ⟨(h k).weaken hs (inf'_le r ht) ((le_max_left ..).trans hu) he (hr.trans (min_le_left ..)),
    (hb k).weaken ((le_max_right ..).trans hu) (hr.trans (min_le_right ..))⟩

end KS.Tile
