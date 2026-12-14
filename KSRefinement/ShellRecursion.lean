import KSRefinement.ShellPolynomial

/-!
# The pure moment recursion

Each pairing and each differentiated potential in the Wick identity
carries a factor of the variance. The step from k to k+1 therefore uses
only insertions whose pure moment expansion has order k.
-/
noncomputable section
namespace KS.Shell
open Finset MeasureTheory
open scoped NNReal

variable {J : Type} [Fintype J] [DecidableEq J] {V : Family J}
    {v : ℕ → Row J → ℝ} {D C : ℝ} {B : ℕ → ℝ} {k n L r : ℕ}

def powerCost (L : ℕ) : ℝ := ∑ j ∈ range L, (2:ℝ)^j

theorem powerCost_nonneg (L : ℕ) : 0 ≤ powerCost L :=
  sum_nonneg fun _ _ => by positivity

theorem Pure.polynomial (p : Pure V k B) (h : Admissible V D) (w : Fin n → J)
    (hv : ∀ j ∈ range L, Rows (2*k) (v j) C) :
    Approx k (powerCost L * (C * radialCost D B (2*k) n))
      (fun u t => insertTest V w (potential v L t) u t) := by
  have a := Approx.sum (F := fun j u t => (t:ℝ≥0).val^j * insertTest V w (v j) u t)
    (B := fun j => 2^j * (C * radialCost D B (2*k) n)) (range L)
    (fun j hj => (p.insertion h (hv j hj) w).power j)
  rw [← sum_mul] at a
  refine a.congr ?_
  intro u _ t ht ht'
  have hi := (h.smooth t ht ht').1.integrable_tilt u (entry_moments t w).integrable
  have he (x : Row J) :
      entry w x * potential v L t x =
        ∑ j ∈ range L, (t:ℝ)^j * (entry w x * v j x) := by
    rw [potential,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  simp only [insertTest,expect,he]
  rw [integral_finset_sum _ (fun j hj => (entry_mul hi (hv j hj).bounded).const_mul _)]
  simp_rw [integral_const_mul]
  rfl

theorem Pure.pairings (p : Pure V k B) (i : J) (w : Fin n → J) :
    Approx k (n * B (n-1))
      (fun u t => ∑ j, expect V (Wick.product (fun l => unit (w l)) (univ.erase j)) u t *
        pair (unit (w j)) (unit i)) := by
  let F := fun j : Fin n => expect V (Wick.product (fun l => unit (w l)) (univ.erase j))
  have h (j : Fin n) : Approx k (B (n-1)) (F j) := by
    obtain ⟨v,hv⟩ := erase_entry w j
    unfold F
    rw [hv]
    exact p.word v
  have he := Approx.sum (F := fun j u t => pair (unit (w j)) (unit i) * F j u t)
    (B := fun _ => B (n-1)) univ
    (fun j _ => ((h j).scale _).weaken
      (mul_le_of_le_one_left (p.nonneg _) (pair_unit_le _ _)))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  exact he.congr fun _ _ _ _ _ => sum_congr rfl fun _ _ => mul_comm ..

def nextCost (L : ℕ) (D : ℝ) (k : ℕ) (B : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => n * B (n-1) + powerCost L * (D * radialCost (L*D) B (2*k) n)

theorem Perturbation.step (h : Perturbation v L r C D) (hk : 2*k ≤ r)
    (p : Pure (potential v L) k B) :
    Pure (potential v L) (k+1) (nextCost L D k B) := by
  constructor
  · rintro (_|n)
    · exact zero_le_one
    · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (p.nonneg _))
        (mul_nonneg (powerCost_nonneg _) (mul_nonneg h.row
          (radialCost_nonneg h.admissible.nonneg p.nonneg _ _)))
  · rintro (_|n) w
    · refine (Approx.const (k := k+1) (C := 1) (z := 1) (by simp)).congr ?_
      intro u _ t _ _
      letI := (h.bounded t).prob (law J t) u
      simp [expect,entry]
    · let i := w 0
      let w' := Fin.tail w
      have hw : Fin.cons i w' = w := Fin.cons_self_tail w
      rw [← hw]
      have a := p.polynomial (v := fun j => partialD i (v j)) h.admissible w'
        (fun j hj => (h.deriv j hj i).lower hk)
      refine ((p.pairings i w').sub a.param).increase.congr ?_
      intro u _ t ht ht'
      obtain ⟨hm,hv,hs⟩ := h.admissible.smooth t ht ht'
      rw [entry_reduction i w' u ht hm hv hs,h.partial_eq]

end KS.Shell
