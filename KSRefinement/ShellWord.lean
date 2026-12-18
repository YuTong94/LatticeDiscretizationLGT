import KSRefinement.TiltedWick
import KSRefinement.TiltedMoments
import KSRefinement.SeriesPower

/-!
# Coordinate monomials as tests of the tilted law

A word labels each occurrence separately. Erasing one position
corresponds to one summand of the product rule.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory Finset
open scoped NNReal

abbrev Family (J : Type) := ℝ≥0 → Row J → ℝ

variable {J : Type} [Fintype J] {n : ℕ}

def entry (w : Fin n → J) (x : Row J) := ∏ i, x (w i)

omit [Fintype J] in
theorem entry_cons (i : J) (w : Fin n → J) (x : Row J) :
    entry (Fin.cons i w) x = x i * entry w x := by
  simp [entry,Fin.prod_univ_succ]

def expect (V : Family J) (F : Row J → ℝ) : Test :=
  fun u t => ∫ x, F x ∂tilt (law J t) (V t) u

def insertTest (V : Family J) (w : Fin n → J) (F : Row J → ℝ) :=
  expect V (fun x => entry w x * F x)

theorem entry_moments (t : ℝ≥0) (w : Fin n → J) : Moments (law J t) (entry w) :=
  Moments.prod univ (fun i => moments_coord t (w i))

omit [Fintype J] in
theorem entry_mul {μ : Measure (Row J)} {w : Fin n → J} (hi : Integrable (entry w) μ)
    {F : Row J → ℝ} (hf : Bounded F) : Integrable (fun x => entry w x * F x) μ := by
  obtain ⟨b,hb⟩ := hf.bound
  simpa only [mul_comm (F _)] using hi.bdd_mul (c := b) hf.meas.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using hb x)

variable [DecidableEq J]

def unit (i : J) : Row J := Pi.single i 1

theorem pair_unit (i : J) (x : Row J) : pair (unit i) x = x i := by
  simp [pair, unit, Pi.single_apply]

theorem pair_unit_le (i j : J) : |pair (unit i) (unit j)| ≤ 1 := by
  rw [pair_unit,unit,Pi.single_apply]
  split <;> norm_num

theorem entry_eq (w : Fin n → J) :
    Wick.product (fun i => unit (w i)) univ = entry w := by
  funext x
  simp [Wick.product,pair_unit,entry]

theorem erase_entry (w : Fin n → J) (j : Fin n) :
    ∃ v : Fin (n-1) → J, Wick.product (fun i => unit (w i)) (univ.erase j) = entry v := by
  let s := univ.erase j
  have hc : Fintype.card (↥s) = n-1 := by
    unfold s
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ j)]
    simp
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun a => w (e a),?_⟩
  funext x
  simp only [Wick.product,pair_unit,entry]
  exact (prod_attach s (fun i => x (w i))).symm.trans
    (e.prod_comp (fun a : s => x (w a))).symm

def partialD (i : J) (F : Row J → ℝ) (x : Row J) := fderiv ℝ F x (unit i)

theorem entry_reduction {V : Family J} {t : ℝ≥0} {D : ℝ} (i : J) (w : Fin n → J) (u : ℝ)
    (ht : t ≠ 0) (hm : Bounded (V t)) (hv : Differentiable ℝ (V t)) (hs : Slope (V t) D) :
    expect V (entry (Fin.cons i w)) u t =
      (t:ℝ) * ((∑ j, expect V (Wick.product (fun l => unit (w l)) (univ.erase j)) u t *
        pair (unit (w j)) (unit i)) - u * insertTest V w (partialD i (V t)) u t) := by
  have he := Wick.tilted_recursion (fun j => unit (w j)) univ ht hm hv hs u (unit i)
  simp_rw [entry_eq,pair_unit] at he
  simp only [expect,insertTest,entry_cons,pair_unit,partialD,mul_sub,← mul_assoc]
  exact he

end KS.Shell
