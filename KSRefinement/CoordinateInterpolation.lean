import KSRefinement.ShellRows

/-!
# Interpolation of a decaying coordinate derivative

A uniform second derivative bound and a small value bound give a small
first derivative. Two applications of the one-dimensional mean value
theorem suffice. The estimate is global on the extended coordinates.
-/
noncomputable section
namespace KS.Flat
open Real Set
open scoped Classical

theorem interpolate_line {F G H : ℝ → ℝ} {A B s : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (hf : ∀ t, HasDerivAt F (G t) t) (hg : ∀ t, HasDerivAt G (H t) t)
    (hv : ∀ t, |F t| ≤ A*s^2) (hw : ∀ t, |H t| ≤ B) :
    |G 0| ≤ (2*A+B)*s := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope F G hs
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
  obtain ⟨d,_,hd⟩ := exists_hasDerivAt_eq_slope G H hc.1
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => hg t)
  have h₁ : |G c| ≤ 2*A*s := by
    rw [he,sub_zero,abs_div,abs_of_pos hs,div_le_iff₀ hs]
    exact (abs_sub _ _).trans ((add_le_add (hv s) (hv 0)).trans_eq (by ring))
  have h₂ : |G c-G 0| ≤ B*s := by
    have h := hw d
    rw [hd,sub_zero,abs_div,abs_of_pos hc.1,div_le_iff₀ hc.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left hc.2.le hB)
  have h₃ := abs_sub (G c) (G c-G 0)
  rw [sub_sub_cancel] at h₃
  exact h₃.trans ((add_le_add h₁ h₂).trans_eq (by ring))

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    {f : (I → ℝ) → ℝ} {A B θ d : ℝ}

theorem coordinate_line (hf : ContDiff ℝ (↑(n+1:ℕ)) f)
    (w : Fin n → I) (x : I → ℝ) (i : I) (t : ℝ) :
    HasDerivAt (fun u : ℝ => coordinateValue f w (x + u • unit i))
      (coordinateValue f (Fin.cons i w) (x + t • unit i)) t := by
  obtain ⟨hd,he⟩ := coordinate_diff hf w
  have hh : HasDerivAt (fun u : ℝ => x + u • unit i) (unit i) t := by
    simpa using ((hasDerivAt_id' t).smul_const (unit i)).const_add x
  rw [← he]
  exact (hd _).hasFDerivAt.comp_hasDerivAt t hh

theorem coordinate_interpolate (hf : ContDiff ℝ (↑(n+2:ℕ)) f) (hB : 0 ≤ B)
    (w : Fin n → I) (i : I) (x : I → ℝ)
    (hv : ∀ y, |coordinateValue f w y| ≤ A * exp (-θ*d))
    (hw : ∀ y, |coordinateValue f (Fin.cons i (Fin.cons i w)) y| ≤ B) :
    |coordinateValue f (Fin.cons i w) x| ≤ (2*A+B) * exp (-(θ/2)*d) := by
  have he : exp (-(θ/2)*d)^2 = exp (-θ*d) := by rw [sq,← exp_add]; congr 1; ring
  have hd := coordinate_line (hf.of_le (by exact_mod_cast (Nat.le_succ (n+1)))) w x i
  have hh := interpolate_line (A := A) (exp_pos (-(θ/2)*d)) hB hd
    (coordinate_line hf (Fin.cons i w) x i) (fun t => by rw [he]; exact hv _) (fun _ => hw _)
  simpa only [zero_smul,add_zero] using hh


theorem coordinate_swap (hf : ContDiff ℝ (↑(n+2:ℕ)) f) (w : Fin n → I)
    (i j : I) (x : I → ℝ) :
    coordinateValue f (Fin.cons i (Fin.cons j w)) x =
      coordinateValue f (Fin.cons j (Fin.cons i w)) x := by
  have hh : ContDiff ℝ 2 (iteratedFDeriv ℝ n f) :=
    hf.iteratedFDeriv_right (by simp [add_comm])
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => I → ℝ) ℝ
    (fun a => unit (w a))
  have hc : ContDiff ℝ 2 (coordinateValue f w) := L.contDiff.comp hh
  have hswap (g : (I → ℝ) → ℝ) (hg : ContDiff ℝ 2 g) :
      Shell.partialD i (Shell.partialD j g) x = Shell.partialD j (Shell.partialD i g) x := by
    have he (a b : I) : Shell.partialD a (Shell.partialD b g) x =
        fderiv ℝ (fderiv ℝ g) x (unit a) (unit b) := by
      have hp := coordinate_diff (n := 1) (f := g) (by simpa) (fun _ => b)
      rw [← coordinate_one g b,hp.2,coordinateValue,iteratedFDeriv_two_apply]
      simp
    rw [he,he]
    exact hg.contDiffAt.isSymmSndFDerivAt (by norm_num) _ _
  have h₁ := (coordinate_diff (hf.of_le (by exact_mod_cast Nat.le_succ (n+1))) w).2
  have h₂ (a : I) := (coordinate_diff hf (Fin.cons a w)).2
  rw [← h₂,← h₂,← h₁,← h₁]
  exact hswap _ hc

end KS.Flat
