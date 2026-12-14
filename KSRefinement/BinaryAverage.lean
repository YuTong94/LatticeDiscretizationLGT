import KSRefinement.TentWeights
import KSRefinement.BinaryVariation

/-!
# The physical derivative for every dyadic grouping

After division by the outgoing spacing, the differential along each
color component is the very same operator used by the Gaussian lift.
-/
noncomputable section
namespace KS.Binary
open Cover Finset Fiber Axial
open Block (Offset weight average)

theorem scalar_sum (v : Edge → ℝ) (e : Edge) :
    (∑ b : Offset, weight b *
      (v (base e.1 b,e.2) + v (step (base e.1 b) e.2,e.2))) = 2 * Block.block 2 v e := by
  let f := fun x : Site => v (2 • e.1 + x,e.2) + v (step (2 • e.1 + x) e.2,e.2)
  have hs (p q : Alias 2) :
      ∑ j : Fin 2, v (Block.sample e (p,q,j)) = f (anchor p + -anchor q) := by
    simp [Fin.sum_univ_two,Block.sample,Block.offset,step,f,add_assoc]
  have hh := tent_weights f
  rw [Block.block,Block.mean,Fintype.sum_prod_type (fun s : Block.Sample 2 => v (Block.sample e s))]
  have hp (p : Alias 2) : ∑ s : Alias 2 × Fin 2, v (Block.sample e (p,s)) =
      ∑ q : Alias 2, f (anchor p + -anchor q) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl (fun q _ => hs p q)
  simp_rw [hp]
  rw [hh]
  change (∑ b, weight b * f (offset b)) = _
  push_cast
  ring

theorem linear_coord (p : Q →ₗ[ℝ] ℝ) (A : Variation) (e : Edge) :
    p (linear A e) = 2 * Block.block 2 (fun d => p (A d)) e := by
  simp only [linear,average,map_sum,map_smul,smul_eq_mul,map_add]
  exact scalar_sum (fun d => p (A d)) e

theorem nested (M P : ℕ) (v : Edge → ℝ) (e : Edge) :
    Block.block (M*P) v e = Block.block M (Block.block P v) e := by
  simp only [Block.block,Block.mean]
  rw [← (Block.samplesEquiv M P).sum_comp,Fintype.sum_prod_type]
  simp only [Block.sample_join,← sum_div,div_div]
  rw [Nat.cast_mul,mul_pow,mul_comm ((M:ℝ)^7)]

theorem identity_block (v : Edge → ℝ) (e : Edge) : Block.block 1 v e = v e := by
  have ha (x : Alias 1) : anchor x = 0 := by
    funext i
    simp [anchor]
  have he (s : Block.Sample 1) : Block.sample e s = e := by
    simp [Block.sample,Block.offset,ha]
  simp [Block.block,Block.mean,he,Block.sample_card]

theorem linear_group (p : Q →ₗ[ℝ] ℝ) (A : Variation) (k : ℕ) (e : Edge) :
    p (linear^[k] A e) = (2:ℝ)^k * Block.block (2^k) (fun d => p (A d)) e := by
  induction k generalizing e with
  | zero => simp [identity_block]
  | succ k ih =>
    rw [Function.iterate_succ_apply',linear_coord,pow_succ' (2:ℕ),nested]
    simp_rw [ih, mul_comm ((2:ℝ)^k)]
    rw [Block.block_mul,pow_succ]
    ring

theorem Varies.averaged {U : ℝ → Links} {A : Variation} (h : Varies U A)
    (p : Q →ₗ[ℝ] ℝ) (k : ℕ) (e : Edge) :
    HasDerivAt (fun t => p ((Binary.centered^[k] (U t) e) : Q) / (2:ℝ)^k)
      (Block.block (2^k) (fun d => p (A d)) e) 0 := by
  have hv (l : ℕ) : Varies (fun t => Binary.centered^[l] (U t)) (linear^[l] A) := by
    induction l with
    | zero => exact h
    | succ l ih =>
      simp only [Function.iterate_succ_apply']
      exact ih.centered
  have hd := (p.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hv k e).rate).div_const
    ((2:ℝ)^k)
  change HasDerivAt _ (p (linear^[k] A e) / (2:ℝ)^k) 0 at hd
  rw [linear_group,mul_div_cancel_left₀ _ (by positivity)] at hd
  exact hd

end KS.Binary
