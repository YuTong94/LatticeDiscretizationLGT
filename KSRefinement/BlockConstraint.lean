import KSRefinement.BlockGauge
import KSRefinement.SlabEstimate

/-!
# The exact block constraint on arbitrary bounded data

The characters recover a delta row. The polynomial nature of block
averages is used only through their finite support.
-/

noncomputable section
namespace KS.Block
open Strip Fiber Real
open Cover (Site Edge Field)

variable {N : ℕ} {c : ℝ}

theorem block_point (hc : 0 < c) (hN : 0 < N) (a b : Edge) :
    block N (fun x => Slab.physical N c x b) a = if a = b then 1 else 0 := by
  apply Complex.ofReal_injective
  have h := coefficient hc hN (by decide : 0 < 1) a b
  simp only [Brillouin.coeff,symbol,induced,Nat.mul_one,block_reconstruct hN hc,
    Cover.probe] at h
  rw [← h]
  rcases a with ⟨x,i⟩
  rcases b with ⟨y,j⟩
  have he : -y+x = 0 ↔ x = y := by rw [add_comm,← sub_eq_add_neg,sub_eq_zero]
  by_cases hij : i = j
  · subst j
    simp [axis,Fiber.eu,← character_add,Brillouin.avg_char,he,apply_ite Complex.ofReal]
  simp [axis,Fiber.eu,hij,Brillouin.avg,Brillouin.mean]

theorem block_extend (hc : 0 < c) (hN : 0 < N) {A : Field} (ha : Slab.boundedField A) :
    block N (Slab.extend N c A) = A := by
  funext a
  have h := block_hasSum N a (f := fun x b => Slab.physical N c x b * A b)
    (Slab.extend_sum hc hN ha)
  rw [← h.tsum_eq]
  simp only [block_mul,block_point hc hN]
  rw [tsum_eq_single a (by intro b hb; simp [Ne.symm hb])]
  simp

end KS.Block
