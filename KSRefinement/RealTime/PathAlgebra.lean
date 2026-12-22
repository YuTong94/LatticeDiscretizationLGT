import KSRefinement.RealTime.ClosedPath

/-!
# Encoding heat operators and insertions in the original operator order
-/
noncomputable section
namespace KS.RealTime.Ensemble
open Arc
open scoped InnerProductSpace

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : Ensemble α E) {t s : ℝ}

theorem heat_add (ht : 0 ≤ t) (hs : 0 ≤ s) :
    M.heat t * M.heat s = M.heat (t+s) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h := (M.heat_acts hs x).add (M.heat_acts ht _)
  rw [← Complex.ofReal_add] at h
  exact h.eq.symm.trans (M.heat_acts (add_nonneg ht hs) _).eq

def path (t : ℝ) : Code α → E →L[ℂ] E
  | [] => 1
  | none::p => M.heat t * path t p
  | some a::p => M.A a * path t p

theorem path_append (t : ℝ) (p q : Code α) :
    M.path t (p ++ q) = M.path t p * M.path t q := by
  induction p with
  | nil => simp [path]
  | cons a p ih => cases a <;> simp only [List.cons_append,path,ih,mul_assoc]

theorem path_delay (ht : 0 ≤ t) (p : Code α) (j : ℕ) :
    M.path t (delay j p) = M.heat (j*t) * M.path t p := by
  induction j with
  | zero =>
    rw [delay,Nat.cast_zero,zero_mul,show M.heat 0 = 1 from
      ContinuousLinearMap.ext (M.heat_zero),one_mul]
  | succ j ih =>
    rw [delay,path,ih,← mul_assoc,M.heat_add ht (by positivity),Nat.cast_succ,add_mul,
      one_mul,add_comm t]

theorem path_encode (ht : 0 ≤ t) (b k : ℕ) (l : EndList α) :
    M.path t (encode b k l) = M.chain (b*t) l * M.heat (k*t) := by
  induction l with
  | nil => rw [encode,M.path_delay ht,path,chain,mul_one,one_mul]
  | cons a l ih =>
    rw [encode,M.path_delay ht,path,ih,chain,Nat.cast_mul]
    simp only [mul_assoc]

theorem path_adjoint (t : ℝ) (l : List α) (x y : E) :
    ⟪M.path t (l.reverse.map some) x,y⟫_ℂ = ⟪x,M.path t (l.map some) y⟫_ℂ := by
  induction l generalizing x y with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons,List.map_append,path_append]
    simp only [List.map_cons,List.map_nil,path,mul_one]
    change ⟪M.path t (l.reverse.map some) (M.A a x),y⟫_ℂ = _
    exact (ih _ y).trans (M.symmetric _ _ _)

theorem heat_eigen (ht : 0 ≤ t) (i : ℕ) :
    M.heat t (M.H.b i) = (Real.exp (-t*M.H.energy i) : ℂ) • M.H.b i := by
  apply M.H.ext
  intro j
  rw [M.heat_acts ht _ j,inner_smul_right,orthonormal_iff_ite.mp M.H.b.orthonormal]
  split
  · next h => simp [phase,h]
  · simp

end KS.RealTime.Ensemble
