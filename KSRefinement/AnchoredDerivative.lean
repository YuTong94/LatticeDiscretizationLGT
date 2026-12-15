import KSRefinement.CoordinateInterpolation

/-!
# Higher coordinate derivatives of a localized scalar contribution

A derivative in any one coordinate decays in the distance to a root.
Given uniform bounds one order higher than the target, interpolation and
symmetry of two slots propagate that estimate to all mixed derivatives.
-/
noncomputable section
namespace KS.Flat
open Real
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {n l : ℕ}
    {f : (I → ℝ) → ℝ} {A B θ : ℝ} {d : I → ℝ}

def Anchored (d : I → ℝ) (θ A : ℝ) (n : ℕ) (f : (I → ℝ) → ℝ) :=
  ∀ w : Fin n → I, ∀ a : Fin n, ∀ x, |coordinateValue f w x| ≤ A * exp (-θ*d (w a))

def EntryBound (B : ℝ) (l : ℕ) (f : (I → ℝ) → ℝ) :=
  ∀ n : ℕ, n ≤ l → ∀ w : Fin n → I, ∀ x, |coordinateValue f w x| ≤ B

theorem Anchored.step (h : Anchored d θ A (n+1) f)
    (hf : ContDiff ℝ (↑(n+3:ℕ)) f) (hB : 0 ≤ B)
    (hb : ∀ w : Fin (n+3) → I, ∀ x, |coordinateValue f w x| ≤ B) :
    Anchored d (θ/2) (2*A+B) (n+2) f := by
  have hp (i : I) (w : Fin (n+1) → I) (a : Fin (n+1)) (x) :
      |coordinateValue f (Fin.cons i w) x| ≤ (2*A+B) * exp (-(θ/2)*d (w a)) :=
    coordinate_interpolate hf hB w i x (h w a) (hb _)
  intro w
  obtain ⟨i,v,rfl⟩ : ∃ (i : I) (v : Fin (n+1) → I), w = Fin.cons i v :=
    ⟨w 0,Fin.tail w,(Fin.cons_self_tail w).symm⟩
  intro a x
  cases a using Fin.cases with
  | succ a =>
    rw [Fin.cons_succ]
    exact hp i v a x
  | zero =>
    obtain ⟨j,u,rfl⟩ : ∃ (j : I) (u : Fin n → I), v = Fin.cons j u :=
      ⟨v 0,Fin.tail v,(Fin.cons_self_tail v).symm⟩
    rw [Fin.cons_zero,coordinate_swap (hf.of_le (by exact_mod_cast Nat.le_succ (n+2)))]
    simpa only [Fin.cons_zero] using hp j (Fin.cons i u) 0 x

theorem Anchored.first (h : ∀ i x, |Shell.partialD i f x| ≤ A * exp (-θ*d i)) :
    Anchored d θ A 1 f := by
  intro w a x
  have he : w = fun _ => w a := funext fun i => congrArg w (Subsingleton.elim i a)
  calc
    _ = |coordinateValue f (fun _ : Fin 1 => w a) x| := congrArg (fun q =>
      |coordinateValue f q x|) he
    _ ≤ _ := by rw [coordinate_one]; exact h _ _

theorem Anchored.iterate (h : Anchored d θ A 1 f) (hθ : 0 ≤ θ) (hA : 0 ≤ A)
    (hd : ∀ i, 0 ≤ d i) (hf : ContDiff ℝ (↑(l+1:ℕ)) f) (hB : 0 ≤ B)
    (hb : EntryBound B (l+1) f) (hn : n ≤ l) :
    Anchored d (θ/2^n) ((A+B)*3^n) n f := by
  induction n with
  | zero => exact fun _ a => Fin.elim0 a
  | succ n ih =>
    have hre : θ / 2^(n+1) = θ/2^n / 2 := by rw [pow_succ,div_div]
    cases n with
    | zero =>
      intro w a x
      apply (h w a x).trans
      exact mul_le_mul (by norm_num; linarith) (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by norm_num; linarith) (hd _)))
        (exp_pos _).le (by positivity)
    | succ n =>
      have hh := (ih (by omega)).step
        (hf.of_le (by exact_mod_cast (by omega : n+3 ≤ l+1))) hB (hb _ (by omega))
      rw [hre]
      intro w a x
      refine (hh w a x).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
      rw [pow_succ (3:ℝ) (n+1)]
      have ht := le_mul_of_one_le_right (add_nonneg hA hB)
        (one_le_pow₀ (n := n+1) (by norm_num : (1:ℝ) ≤ 3))
      linarith

theorem Anchored.all (h : Anchored d θ A 1 f) (hθ : 0 ≤ θ) (hA : 0 ≤ A)
    (hd : ∀ i, 0 ≤ d i) (hf : ContDiff ℝ (↑(l+1:ℕ)) f) (hB : 0 ≤ B)
    (hb : EntryBound B (l+1) f) (hn : n ≤ l) :
    Anchored d (θ/2^l) ((A+B)*3^l) n f := by
  intro w a x
  refine (h.iterate hθ hA hd hf hB hb hn w a x).trans ?_
  have he : θ / 2^l ≤ θ / 2^n := by gcongr; norm_num
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn)
    (add_nonneg hA hB)) (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg he) (hd _)))
    (exp_pos _).le (by positivity)

end KS.Flat
