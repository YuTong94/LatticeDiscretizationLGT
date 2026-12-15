import KSRefinement.PeriodicRate

/-!
# A cutoff estimate in the weighted coefficient norm

Split the decay between the comparison exponent and the distance of
the farthest argument. For any fixed smaller comparison exponent the
remaining spatial rate is strictly positive, uniformly in the degree
under consideration.
-/
noncomputable section
namespace KS.Axial
open Cover Rooted Envelope Decay Finset Real Filter
open scoped Classical
variable {n : ℕ} {μ : ℝ} {a : KernelCost} {F G : Form LogField n}

theorem symmetrize_sub (F G : Form LogField n) : symmetrize (F-G) =
    symmetrize F - symmetrize G := by
  ext x
  simp only [symmetrize_eval,ContinuousMultilinearMap.sub_apply,sum_sub_distrib,mul_sub]

theorem ProbeDecay.sub_norm {b : KernelCost} (hF : ProbeDecay a F) (hG : ProbeDecay a G)
    (hm : μ < a.rate) (hb : μ < b.rate) {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ z : Fin n → Component, |(F-G) (freeBasis ∘ z)| ≤
      b.size * t * exp (-b.rate * Rooted.radius Cover.radius z)) :
    ‖hF.symm.array hm - hG.symm.array hm‖ ≤ tupleCost b μ n * t := by
  let c : KernelCost := ⟨b.rate,b.size*t,b.pos,mul_nonneg b.nonneg ht⟩
  have h : ProbeDecay c (F-G) := hd
  have he : hF.symm.array hm - hG.symm.array hm = h.symm.array hb := by
    apply lp.ext
    funext z
    change entries μ (symmetrize F) z - entries μ (symmetrize G) z =
      entries μ (symmetrize (F-G)) z
    rw [symmetrize_sub,entries,entries,entries,ContinuousMultilinearMap.sub_apply,mul_sub]
  rw [he]
  exact (h.symm.norm_le hb).trans_eq (by unfold tupleCost; simp only [c]; ring)

end KS.Axial

namespace KS.Tile.ShellChart
open Axial Cover Trial Block Rooted Iteration Envelope Decay Smooth Finset Filter Topology
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m l : ℕ} {s μ : ℝ}
  {Q : ShellChart A k} {Y : Q.Assignment} {a : KernelCost} {u : ℕ → ℝ} {v : Jets}

open Real
variable {p q : ℝ} {d : Degree 5}

theorem Assignment.TaylorDecay.extract_rate (h : Y.TaylorDecay a)
    (hr : MeshRate S p (fun m => Y.taylorForm m d)) (hq : 0 < q) (hl : q < p) :
    ∃ η : ℝ, 0 < η ∧ ∀ μ : ℝ, ∀ hm : μ < a.rate, μ < η →
      MeshRate S q (fun m => h.extract hm m d) := by
  obtain ⟨C,hc,hC⟩ := hr
  let v : KernelCost := ⟨a.rate,a.size+a.size,a.pos,add_nonneg a.nonneg a.nonneg⟩
  obtain ⟨b,hb⟩ := two_rates v hc (S.logRate_pos hq) (S.logRate_lt hl)
  refine ⟨b.rate,b.pos,fun μ hm hμ => ⟨tupleCost b μ d.k,?_,?_⟩⟩
  · exact mul_nonneg b.nonneg (pow_nonneg (mul_nonneg (Cover.volume_nonneg _)
      (by norm_num)) _)
  intro i j n
  let I := i + S.k*n
  let J := j + S.k*n
  refine (h I d).sub_norm (h J d) hm hμ (by positivity) ?_
  intro z
  rw [← S.logRate_exp]
  refine hb _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ ?_ ?_
  · rw [ContinuousMultilinearMap.sub_apply]
    refine (abs_sub _ _).trans ((add_le_add (h I d z) (h J d z)).trans_eq ?_)
    simp only [v,add_mul]
  rw [← Real.norm_eq_abs]
  exact (multilinear_on_unit _ (fun _ => freeBasis_le _)).trans
    ((hC i j n).trans_eq (by rw [S.logRate_exp]))

theorem CoverControl.extracted_rate (H : CoverControl Y)
    (hs : 0 < s) (hu : Subexponential u) (hb : PeriodicBounds Y 14 s u)
    (h : Y.TaylorDecay a) (hr : Y.PeriodicRate p d) (hq : 0 < q) (hl : q < p) :
    ∃ η : ℝ, 0 < η ∧ ∀ μ : ℝ, ∀ hm : μ < a.rate, μ < η →
      MeshRate S q (fun m => h.extract hm m d) := by
  obtain ⟨t,ht,ht'⟩ := exists_between hl
  exact h.extract_rate (H.normalized_rate hs hu hb hr (hq.trans ht) ht') hq ht

end KS.Tile.ShellChart
