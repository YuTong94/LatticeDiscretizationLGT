import KSRefinement.ClusterGlue

/-!
# Summing internal locations of a connected kernel

At least one location is kept. This includes the trace convention of
retaining one diagonal location as the root. All sums over the other
locations are absolutely convergent.
-/

noncomputable section
namespace KS.Cluster
open Rooted Real
open scoped Classical

variable {X I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {D : Distance X} {μ A B : ℝ} {f : Array X I} {g : Array X J}

def select (u : J → I) (f : Array X I) (y : J → X) (x : I → X) :=
  if x ∘ u = y then f x else 0

def contract (u : J → I) (f : Array X I) : Array X J :=
  fun y => ∑' x, select u f y x

theorem Distance.one_le (D : Distance X) (hm : 0 ≤ μ) (x : I → X) :
    1 ≤ D.w μ x := one_le_exp (mul_nonneg hm (Nat.cast_nonneg _))

theorem Bound.select_sum (hf : Bound D μ f A) (hm : 0 ≤ μ)
    (u : J → I) (j : J) (y : J → X) : Summable (select u f y) := by
  apply Summable.of_norm_bounded (hf.mass (u j) (y j)).summable
  intro x
  by_cases hx : x ∘ u = y
  · have he : x (u j) = y j := congrFun hx j
    rw [select,ite_eq_left hx,Distance.pin,ite_eq_left he,Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (D.one_le hm x)
  rw [select,ite_eq_right hx,norm_zero]
  exact D.pin_nonneg _ _ _ _ _

theorem Bound.contract (hf : Bound D μ f A) (hm : 0 ≤ μ) [Nonempty J]
    (u : J → I) : Bound D μ (contract u f) A := by
  refine ⟨hf.nonneg,fun j a => ?_⟩
  have h := hf.mass (u j) a
  let p := fun x : I → X => x ∘ u
  apply (h.push p).smaller (D.pin_nonneg _ _ _ _)
  intro y
  rw [Distance.pin]
  split
  next he =>
    have hs : Summable (fun x => ‖select u f y x‖) := by
      simpa only [Real.norm_eq_abs] using (hf.select_sum hm u j y).abs
    have hh := norm_tsum_le_tsum_norm hs
    rw [Real.norm_eq_abs] at hh
    refine (mul_le_mul_of_nonneg_left hh (D.positive μ y).le).trans ?_
    rw [← hs.tsum_mul_left]
    have hs' : Summable (fun x => @ite ℝ (p x = y) (Classical.propDecidable _) (D.pin μ f (u j) a x) 0) := by
      refine Summable.of_nonneg_of_le ?_ ?_ h.summable
      · intro x
        split <;> first | exact le_rfl | exact h.nonneg x
      intro x
      split <;> first | exact le_rfl | exact h.nonneg x
    refine (hs.mul_left (D.w μ y)).tsum_le_tsum ?_ hs'
    intro x
    change D.w μ y * ‖select u f y x‖ ≤ _
    by_cases hx : p x = y
    · have eq : x (u j) = a := (congrFun hx j).trans he
      rw [ite_eq_left hx,Distance.pin,ite_eq_left eq,select,ite_eq_left (show x ∘ u = y from hx),
        Real.norm_eq_abs,← hx]
      exact mul_le_mul_of_nonneg_right (D.w_comp hm x u) (abs_nonneg _)
    rw [ite_eq_right hx,select,ite_eq_right (show x ∘ u ≠ y from hx),norm_zero,mul_zero]
  exact (h.push p).nonneg y

theorem contract_add (hf : Bound D μ f A) {g : Array X I} (hg : Bound D μ g B)
    (hm : 0 ≤ μ) [Nonempty J] (u : J → I) :
    contract u (f+g) = contract u f + contract u g := by
  obtain ⟨j⟩ := ‹Nonempty J›
  funext y
  rw [Pi.add_apply,contract,contract,contract,← (hf.select_sum hm u j y).tsum_add
    (hg.select_sum hm u j y)]
  apply tsum_congr
  intro x
  simp only [select,Pi.add_apply]
  split <;> simp

omit [Fintype I] in
theorem contract_smul (u : J → I) (f : Array X I) (r : ℝ) :
    contract u (r • f) = r • contract u f := by
  funext y
  rw [Pi.smul_apply,smul_eq_mul,contract,contract,← tsum_mul_left]
  apply tsum_congr
  intro x
  simp only [select,Pi.smul_apply,smul_eq_mul]
  split <;> simp

/-- Bound independent of the number of vertices of the lattice. -/
theorem contraction {L : Type} [Fintype L] [Nonempty L]
    (hf : Bound D μ f A) (hg : Bound D μ g B) (hm : 0 ≤ μ)
    {u : I → K} {v : J → K} (h : Overlap u v) (out : L → K) :
    Bound D μ (contract out (glue u v f g)) (A*B) :=
  (hf.glue hg hm h).contract hm out

end KS.Cluster
