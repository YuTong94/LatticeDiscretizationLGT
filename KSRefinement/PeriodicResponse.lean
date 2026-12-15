import KSRefinement.PeriodicAction
import KSRefinement.InducedComposition

/-!
# The exact slab response in periodic Fourier variables

A finite sum of coarse waves can be inserted into the absolutely
convergent response. Reapplying the microscopic solver after an
intermediate tent average recovers the entire fine field.
-/
noncomputable section
namespace KS.Modes
open Cover (Site Edge Field)
open Fiber (Dir Alias Links Vector)
open Grid (Point site)
open Strip (center character plane reconstruct)
open Finset
open scoped Classical

variable {N T M s : ℕ} [NeZero N] [NeZero T] {c : ℝ}
  {v : Frequency N T → Vector} {A B : Field}

theorem CoarseExpansion.response (h : CoarseExpansion v A) (hc : 0 < c)
    (hm : 0 < M) (e : Edge) :
    (Slab.extend M c A e : ℂ) = ∑ χ, reconstruct M c e.1 e.2 (v χ) (center (theta χ)) := by
  have hs := hasSum_sum (s := univ) fun χ _ => Slab.plane_action hc hm e (theta χ) (v χ)
  have he : HasSum (fun b => ((Slab.physical M c e b * A b : ℝ):ℂ)) _ :=
    hs.congr_fun fun b => by rw [Complex.ofReal_mul,h b,mul_sum]
  exact (Complex.hasSum_ofReal.mpr
    (Complex.summable_ofReal.mp he.summable).hasSum).unique he

theorem CoarseExpansion.solution (h : CoarseExpansion v A) (hc : 0 < c) (hm : 0 < M) :
    Expansion (fun χ => Slab.lift hc hm (zone χ) (v χ)) (Slab.extend M c A) := by
  intro e
  rw [h.response hc hm,Fintype.sum_prod_type]
  refine sum_congr rfl fun χ _ => ?_
  rw [reconstruct,Strip.lift_real hc hm (zone χ)]

theorem CoarseExpansion.intermediate (h : CoarseExpansion v A) (hc : 0 < c)
    (hm : 0 < M) (hs : 0 < s) (e : Edge) :
    ((Block.block M (Slab.extend (M*s) c A) e : ℝ) : ℂ) =
      ∑ χ, Block.symbol M s c e (v χ) (center (theta χ)) := by
  rw [Block.block_real]
  simp_rw [h.response hc (mul_pos hm hs)]
  exact Block.block_sum M e univ (fun χ d =>
    reconstruct (M*s) c d.1 d.2 (v χ) (center (theta χ)))

theorem CoarseExpansion.nested (h : CoarseExpansion v A) (hc : 0 < c)
    (hm : 0 < M) (hs : 0 < s) :
    Slab.extend M c (Block.block M (Slab.extend (M*s) c A)) = Slab.extend (M*s) c A := by
  funext e
  have hh := hasSum_sum (s := univ) fun χ _ => Block.nested_wave hc hm hs e (v χ) (theta χ)
  apply HasSum.tsum_eq
  apply Complex.hasSum_ofReal.mp
  rw [h.response hc (mul_pos hm hs)]
  exact hh.congr_fun fun b => by rw [Complex.ofReal_mul,h.intermediate hc hm hs,mul_sum]

end KS.Modes
