import KSRefinement.ShellContraction

/-!
# Ordered connected contractions

A word records the paired coordinates in order and the potential vertices
they attach. Its length bounds from below the extra power of the variance.
There is an exact finite identity before any estimate of the terminal terms.
-/
noncomputable section
namespace KS.Shell
open Finset MeasureTheory
open scoped NNReal

abbrev PairWord (J : Type) (L n : ℕ) := Fin n → Contraction J L

namespace PairWord
variable {J : Type} {L n : ℕ}

def degree (w : PairWord J L n) := ∑ i, (w i).degree
def attachments (w : PairWord J L n) := ∑ i, (w i).attached

theorem degree_eq (w : PairWord J L n) :
    degree w = n + ∑ i, (w i).2.elim 0 Fin.val := by
  simp [degree,Contraction.degree,sum_add_distrib]

theorem length_le (w : PairWord J L n) : n ≤ degree w := by
  rw [degree_eq]
  omega

theorem vertex_le (w : PairWord J L n) (i : Fin n) (j : Fin L)
    (h : (w i).2 = some j) : n + j.val ≤ degree w := by
  rw [degree_eq]
  have he := single_le_sum (f := fun a => (w a).2.elim 0 Fin.val)
    (fun a _ => Nat.zero_le _) (mem_univ i)
  dsimp only at he
  rw [h,Option.elim_some] at he
  exact Nat.add_le_add_left he _

theorem attachment_le (w : PairWord J L n) : attachments w ≤ n := by
  calc
    _ ≤ ∑ _ : Fin n, 1 := sum_le_sum fun i _ => by
      unfold Contraction.attached
      cases (w i).2 <;> simp
    _ = n := by simp

theorem degree_snoc (w : PairWord J L n) (a : Contraction J L) :
    degree (Fin.snoc w a : PairWord J L (n+1)) = degree w + a.degree := by
  rw [degree,Fin.sum_univ_castSucc]
  simp [degree]

theorem attachments_snoc (w : PairWord J L n) (a : Contraction J L) :
    attachments (Fin.snoc w a : PairWord J L (n+1)) = attachments w + a.attached := by
  rw [attachments,Fin.sum_univ_castSucc]
  simp [attachments]

variable [Fintype J]

theorem sum_words (g : PairWord J L (n+1) → ℝ) :
    ∑ p, g p = ∑ w : PairWord J L n, ∑ a : Contraction J L, g (Fin.snoc w a) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Contraction J L)).sum_comp g,
    Fintype.sum_prod_type,sum_comm]
  rfl

variable [DecidableEq J] {v : ℕ → Row J → ℝ} {F : Row J → ℝ} {k r : ℕ} {C D : ℝ} {t : ℝ≥0}

def act (v : ℕ → Row J → ℝ) (F : Row J → ℝ) :
    {n : ℕ} → PairWord J L n → Row J → ℝ
  | 0, _ => F
  | n+1, p => (p (Fin.last n)).act v (act v F (Fin.init p))

omit [Fintype J] in
theorem act_snoc (v : ℕ → Row J → ℝ) (F : Row J → ℝ) (w : PairWord J L n)
    (a : Contraction J L) :
    act v F (Fin.snoc w a : PairWord J L (n+1)) = a.act v (act v F w) := by
  rw [act,Fin.snoc_last,Fin.init_snoc]

theorem regular (h : Perturbation v L r C D) (hf : RegularTest (2*n+k) F)
    (hr : 2*n+k ≤ r+1) (w : PairWord J L n) :
    RegularTest k (act v F w) := by
  induction n generalizing k with
  | zero => simpa [act] using hf
  | succ n ih =>
    rw [act]
    exact Contraction.regular h (ih (k := k+2)
      (by rwa [show 2*n+(k+2) = 2*(n+1)+k by omega]) (by omega) _) (by omega) _

def level (v : ℕ → Row J → ℝ) (F : Row J → ℝ) (L n : ℕ) : Test :=
  fun u t => ∑ w : PairWord J L n,
    (t:ℝ) ^ degree w * (-u) ^ attachments w * act v F w 0

def residual (v : ℕ → Row J → ℝ) (F : Row J → ℝ) (L n : ℕ) : Test :=
  fun u t => ∑ w : PairWord J L n, (t:ℝ) ^ degree w * (-u) ^ attachments w *
    expect (potential v L) (act v F w) u t

theorem residual_zero (v : ℕ → Row J → ℝ) (F : Row J → ℝ) (L : ℕ) :
    residual v F L 0 = expect (potential v L) F := by
  funext u t
  simp [residual,Fintype.sum_unique,degree,attachments,act]

theorem residual_step (h : Perturbation v L r C D) (hf : RegularTest (2*n+2) F)
    (hr : 2*n+2 ≤ r+1) (ht : t ≠ 0) (u : ℝ) :
    residual v F L n u t = level v F L n u t + residual v F L (n+1) u t := by
  unfold residual level
  rw [sum_words,← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [Contraction.step h (regular h hf hr w) ht u,mul_add,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun a _ => ?_)
  rw [degree_snoc,attachments_snoc,act_snoc,pow_add,pow_add]
  ring

theorem expand (h : Perturbation v L r C D) (hf : RegularTest (2*k) F)
    (hk : 2*k ≤ r+1) (ht : t ≠ 0) (u : ℝ) :
    expect (potential v L) F u t =
      (∑ n ∈ range k, level v F L n u t) + residual v F L k u t := by
  induction k with
  | zero => simp [residual_zero]
  | succ k ih =>
    rw [ih (hf.lower (by omega)) (by omega),sum_range_succ,add_assoc]
    exact congrArg (_ + ·) (residual_step h (hf.lower (by omega)) (by omega) ht u)

end PairWord
end KS.Shell
