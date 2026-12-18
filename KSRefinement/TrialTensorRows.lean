import KSRefinement.DecayRows

/-!
# Summed spatial weights for the full free energy

The exponential majorant for each entry is chosen independently of
the background and evaluation point. Its weighted sum is uniform in
the lattice. The exponent here decreases with the derivative order.
-/
noncomputable section
namespace KS.Flat
open Decay Finset Real Block
open scoped Classical Matrix

variable {I Z : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace Z]
  {p : I → Z} {n : ℕ} {η C G : ℝ} {f : (I → ℝ) → ℝ} {x : I → ℝ}

def rowWeight (p : I → Z) (η : ℝ) (i : I) (j : Fin n → I) :=
  ∏ l, exp (η*dist (p i) (p (j l)))

omit [DecidableEq I] in
theorem sum_weight (hg : GrowthAt p η G) (hc : 0 ≤ C) (i : I) :
    ∑ j : Fin n → I, rowWeight p η i j * (C * rowWeight p (-(2*η)) i j) ≤ C * G^n := by
  let u := fun (_ : Fin n) (b : I) => exp (-η*dist (p i) (p b))
  have he (j : Fin n → I) :
      rowWeight p η i j * (C * rowWeight p (-(2*η)) i j) = C * ∏ l, u l (j l) := by
    rw [mul_left_comm,rowWeight,rowWeight,← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun l _ => ?_
    rw [← exp_add]
    exact congrArg exp (by ring)
  simp_rw [he]
  rw [← mul_sum,← Fintype.prod_sum u]
  have hh := prod_le_prod₀ (s := univ) (f := fun l => ∑ b, u l b) (g := fun _ => G)
    (fun l _ => sum_nonneg fun _ _ => (exp_pos _).le) (fun _ _ => hg (p i))
  simpa only [prod_const,card_univ,Fintype.card_fin] using mul_le_mul_of_nonneg_left hh hc

theorem SlotDecay.restrict {ν : ℝ} (h : SlotDecay p η C n f x) (hc : 0 ≤ C) (hν : ν ≤ η) :
    SlotDecay p ν C n f x := by
  intro m a b i j hi hj
  exact (h m a b i j hi hj).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hν) dist_nonneg)) hc) (by positivity))

theorem free_tensor_rows {S : Schedule} (A : Interaction S) (hA : A.Regular) (k n : ℕ) :
    ∃ η C G : ℝ, 0 < η ∧ 0 ≤ C ∧ 0 < G ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ i : Source N T k,
        let p := finePos N T k
        let W := fun j : Fin n → Source N T k => C * rowWeight p (-(2*η)) i j
        (∑ j, rowWeight p η i j * W j) ≤ C * G^n ∧
        ∀ B m, ∀ {t : ℝ}, |t| ≤ 1 → ∀ x, ‖x‖ < 1/3 → ∀ j,
          |entry n (freeEnergy A m t B) x i j| ≤ W j := by
  let η := S.μ / (12*((n:ℝ)+1))
  have hm := S.positive
  have hη : 0 < η := by unfold η; positivity
  have hl : n * (2*η) ≤ S.μ/6 := by
    unfold η
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hm]
  obtain ⟨C,hc,he⟩ := free_decay A hA k (n+1)
  obtain ⟨G,hg,hp⟩ := fine_growth k hη
  refine ⟨η,C,G,hη,hc,hg,?_⟩
  intro N T _ _ i
  exact ⟨sum_weight (hp N T) hc i,fun B m _ ht x hx =>
    ((he N T B m ht x hx).restrict hc hl).product (by positivity) hc i⟩

end KS.Flat
