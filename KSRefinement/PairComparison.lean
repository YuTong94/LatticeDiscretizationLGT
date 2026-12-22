import KSRefinement.JetMatch

/-!
# Comparing contributions and counting the necessary input derivatives

A term at power d uses at most 2(d-m) derivatives of each vertex at
power m. Only matched coordinates are compared. The constants are
independent of the number of coordinates on either side.
-/
noncomputable section
namespace KS.Shell
open Finset RegularTest

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {v : ℕ → Row I → ℝ} {u : ℕ → Row J → ℝ} {F : Row I → ℝ} {G : Row J → ℝ}
  {q : I → J → Prop} {ε C D : ℝ} {m d k n L : ℕ}

/-- The zeroth-order value of a vertex cancels from every source. -/
def VertexMatch (q : I → J → Prop) (ε C : ℝ) (v : ℕ → Row I → ℝ) (u : ℕ → Row J → ℝ)
    (d : ℕ) :=
  ∀ m < d, ∀ i j, q i j → JetMatch q ε (2*(d-m)-1) (partialD i (v m)) (partialD j (u m)) C

namespace Contraction

theorem matched {a : Contraction I L} {b : Contraction J L} (he : 0 ≤ ε) (hc : 0 ≤ C)
    (hs : a.2 = b.2) (hk : k ≤ 7)
    (hf : JetMatch q ε (k+1) (partialD a.1 F) (partialD b.1 G) D)
    (hg : ∀ j : Fin L, a.2 = some j →
      JetMatch q ε k (partialD a.1 (v j)) (partialD b.1 (u j)) C)
    (hq : q a.1 b.1) : JetMatch q ε k (act v a F) (act u b G) (D * joinCost C) := by
  rcases a with ⟨i,s⟩
  rcases b with ⟨l,r⟩
  change s = r at hs
  subst r
  cases s with
  | none =>
    exact ((hf.average 0).part hq).weaken he
      (le_mul_of_one_le_right hf.value.nonneg (joinCost_one hc))
  | some j =>
    refine (((hf.average 0).lower (Nat.le_succ _)).mul (hg j rfl) he).weaken he ?_
    rw [mul_comm (2^(k+1):ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show k+1 ≤ 8 by omega)) hc).trans (le_add_of_nonneg_left zero_le_one)) hf.value.nonneg

end Contraction

namespace PairWord
variable {w : PairWord I L n} {w' : PairWord J L n}

def Related (q : I → J → Prop) (w : PairWord I L n) (w' : PairWord J L n) :=
  ∀ a, q (w a).1 (w' a).1 ∧ (w a).2 = (w' a).2

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem Related.degree_eq (hq : Related q w w') : degree w = degree w' :=
  sum_congr rfl fun a _ => by rw [Contraction.degree,Contraction.degree,(hq a).2]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem Related.attachments_eq (hq : Related q w w') : attachments w = attachments w' :=
  sum_congr rfl fun a _ => by rw [Contraction.attached,Contraction.attached,(hq a).2]

theorem matched (he : 0 ≤ ε) (hc : 0 ≤ C)
    {w : PairWord I L (n+1)} {w' : PairWord J L (n+1)} (hq : Related q w w')
    (hk : k+2*n ≤ 7)
    (hf : JetMatch q ε (k+2*n+1) (partialD (w 0).1 F) (partialD (w' 0).1 G) C)
    (hg : ∀ a, ∀ j : Fin L, (w a).2 = some j →
      JetMatch q ε (k+2*n+1) (partialD (w a).1 (v j)) (partialD (w' a).1 (u j)) C) :
    JetMatch q ε k (act v F w) (act u G w') (cost C (n+1)) := by
  induction n generalizing k with
  | zero =>
    have hh := Contraction.matched (a := w 0) (b := w' 0) he hc (hq 0).2 (show k ≤ 7 by omega)
      (hf.lower (by omega)) (v := v) (u := u) (fun j hj => (hg 0 j hj).lower (by omega)) (hq 0).1
    simpa only [cost,Nat.zero_add,pow_one,act,Fin.last] using! hh
  | succ n ih =>
    have hp := ih (k := k+2) (w := Fin.init w) (w' := Fin.init w')
      (fun a => hq a.castSucc) (by omega) (hf.lower (by omega))
      (fun a j hj => (hg a.castSucc j hj).lower (by omega))
    have hh := hq (Fin.last (n+1))
    rw [show cost C (n+1+1) = cost C (n+1) * joinCost C by
      rw [cost,cost,pow_succ _ (n+1),mul_assoc]]
    simp only [act]
    exact Contraction.matched he hc hh.2 (by omega) (hp.part hh.1)
      (fun j hj => (hg _ j hj).lower (by omega)) hh.1

theorem contribution_match (hv : VertexMatch q ε C v u d) (he : 0 ≤ ε) (hc : 0 ≤ C)
    {w : PairWord I L (n+1)} {w' : PairWord J L (n+1)} (hq : Related q w w')
    (m : ℕ) (hn : n ≤ 3) :
    |contribution v (v m) m w d - contribution u (u m) m w' d| ≤ cost C (n+1) * ε := by
  rw [contribution,contribution,← hq.degree_eq,← hq.attachments_eq]
  split
  next hd =>
    have hm := length_le w
    have hf := (hv m (by omega) _ _ (hq 0).1).lower (show 0+2*n+1 ≤ 2*(d-m)-1 by omega)
    have hh := matched (v := v) (u := u) (k := 0) he hc hq (by omega) hf
      (fun a j hj => by
        have ha := vertex_le w a j hj
        exact (hv j (by omega) _ _ (hq a).1).lower (by omega))
    exact (hh.value.scale (factor_le _)).error
  simp only [sub_self,abs_zero]
  exact mul_nonneg (cost_nonneg hc _) he

end PairWord
end KS.Shell
