import KSRefinement.RegularTest

/-!
# A single connected contraction of the tilted shell

Apply one radial Taylor step to the current insertion, then integrate by
parts in its exposed coordinate. The second derivative either closes a
pair in the insertion or differentiates one new vertex of the potential.
-/
noncomputable section
namespace KS.Shell
open Finset MeasureTheory
open scoped NNReal

variable {J : Type} [Fintype J] [DecidableEq J]
  {v : ℕ → Row J → ℝ} {F : Row J → ℝ} {k L r : ℕ} {C D : ℝ} {t : ℝ≥0}

theorem RegularTest.integrable (hf : RegularTest k F) (μ : Measure (Row J)) [IsFiniteMeasure μ] :
    Integrable F μ :=
  (integrable_const hf.choose).mono' hf.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hf.choose_spec.bound x))

theorem RegularTest.xmul (hf : RegularTest k F) (t : ℝ≥0) (i : J) :
    Integrable (fun x => x i * F x) (law J t) := by
  simpa only [mul_comm (F _)] using (moments_coord t i).integrable.bdd_mul (c := hf.choose)
    hf.continuous.aestronglyMeasurable (ae_of_all _ fun x =>
      (Real.norm_eq_abs _).le.trans (hf.choose_spec.bound x))

theorem RegularTest.expect_le (hf : RegularTest k F) {V : Family J} (h : Bounded (V t)) (u : ℝ) :
    |expect V F u t| ≤ hf.choose := by
  have := h.prob (law J t) u
  simpa [expect] using norm_integral_le_of_norm_le_const (f := F)
    (μ := tilt (law J t) (V t) u) (C := hf.choose)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hf.choose_spec.bound x))

/-- The coordinate of the pair and the optional index of an attached vertex. -/
abbrev Contraction (J : Type) (L : ℕ) := J × Option (Fin L)

namespace Contraction
open RegularTest

omit [Fintype J] [DecidableEq J] in
def degree (a : Contraction J L) : ℕ := 1 + a.2.elim 0 Fin.val

omit [Fintype J] [DecidableEq J] in
def attached (a : Contraction J L) : ℕ := a.2.elim 0 (fun _ => 1)

def expose (i : J) (F : Row J → ℝ) := ray 0 (partialD i F)

def act (v : ℕ → Row J → ℝ) (a : Contraction J L) (F : Row J → ℝ) : Row J → ℝ :=
  match a.2 with
  | none => partialD a.1 (expose a.1 F)
  | some j => fun x => expose a.1 F x * partialD a.1 (v j) x

theorem regular (h : Perturbation v L r C D) (hf : RegularTest (k+2) F) (hk : k ≤ r)
    (a : Contraction J L) : RegularTest k (act v a F) := by
  rcases a with ⟨i,_|j⟩
  · exact (((hf.part i).average 0).part i)
  · exact (((hf.part i).average 0).lower (Nat.le_succ _)).mul
      ((h.deriv j (mem_range.mpr j.isLt) i).test.lower hk)

private theorem product_sum (h : Perturbation v L r C D) (hf : RegularTest k F)
    (i : J) (t : ℝ≥0) (μ : Measure (Row J)) [IsFiniteMeasure μ] :
    (Integrable (fun x => F x * partialD i (potential v L t) x) μ) ∧
    (∫ x, F x * partialD i (potential v L t) x ∂μ) =
       ∑ j ∈ range L, (t:ℝ)^j * ∫ x, F x * partialD i (v j) x ∂μ := by
  have hi (j : ℕ) (hj : j ∈ range L) :
      Integrable (fun x => (t:ℝ)^j * (F x * partialD i (v j) x)) μ :=
    (((hf.lower (Nat.zero_le _)).mul ((h.deriv j hj i).test.lower (Nat.zero_le _))).integrable
      μ).const_mul _
  have he (x : Row J) : F x * partialD i (potential v L t) x =
      ∑ j ∈ range L, (t:ℝ)^j * (F x * partialD i (v j) x) := by
    rw [h.partial_eq,potential,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  simp_rw [integral_const_mul]

private theorem pair_step (h : Perturbation v L r C D) (hf : RegularTest (k+2) F)
    (ht : t ≠ 0) (u : ℝ) (i : J) :
    expect (potential v L) (fun x => x i * expose i F x) u t =
      ∑ b : Option (Fin L), (t:ℝ) ^ degree (i,b) * (-u) ^ attached (i,b) *
        expect (potential v L) (act v (i,b) F) u t := by
  have hg : RegularTest (k+1) (expose i F) := (hf.part i).average 0
  have := (h.bounded t).prob (law J t) u
  have hd : Differentiable ℝ (potential v L t) := fun x => (h.has_deriv t x).differentiableAt
  have he := ibp ht (h.bounded t) hd u i hg.diff (hg.integrable _) (hg.xmul t i)
    ((hg.part i).integrable _) (product_sum h hg i t _).1
  refine he.trans ?_
  change _ - _ * (∫ x, expose i F x * partialD i (potential v L t) x
    ∂tilt (law J t) (potential v L t) u) = _
  rw [(product_sum h hg i t _).2,Fintype.sum_option,sub_eq_add_neg,← neg_mul,mul_sum,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  · simp [act,degree,attached,expect,partialD,unit]
  · refine sum_congr rfl fun j _ => ?_
    simp only [degree,attached,Option.elim_some,act,expect,pow_add,pow_one]
    ring

theorem step (h : Perturbation v L r C D) (hf : RegularTest (k+2) F)
    (ht : t ≠ 0) (u : ℝ) :
    expect (potential v L) F u t =
      F 0 + ∑ a : Contraction J L, (t:ℝ) ^ degree a * (-u) ^ attached a *
        expect (potential v L) (act v a F) u t := by
  have := (h.bounded t).prob (law J t) u
  let μ := tilt (law J t) (potential v L t) u
  have hi (i : J) (_ : i ∈ univ) : Integrable (fun x => x i * expose i F x) μ :=
    (h.bounded t).integrable_tilt _ (((hf.part i).average 0).xmul t i)
  refine (show expect (potential v L) F u t =
    ∫ x, F 0 + ∑ i, x i * expose i F x ∂μ from
      integral_congr_ae (ae_of_all _ hf.split)).trans ?_
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi),
    integral_finsetSum _ hi,integral_const,show μ.real Set.univ = 1 by simp [μ],one_smul,Fintype.sum_prod_type]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => pair_step h hf ht u i)

end Contraction
end KS.Shell
