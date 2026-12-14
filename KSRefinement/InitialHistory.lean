import KSRefinement.MomentTransport

/-!
# Exact history estimates from the microscopic bound

An arbitrary fixed number of steps requires no hypotheses on effective
densities. On longer routes only positive indices up to J − 200 can
enter the moment hypotheses.
-/

noncomputable section
namespace KS.Model
open Tile Real Chessboard MeasureTheory

variable {N T n k : ℕ} [NeZero N] [NeZero T] {M : Model N} {r C c : ℝ}
  {R : Route N T n k} {d : ℕ → ℝ} {B : Budget}

theorem Initial.history (h : M.Initial T r C) (hw : k*200 ≤ B.D)
    (hr : B.rate ≤ r) (he : C ≤ B.entropy)
    (hp : ∀ j, 0 < d j) (hd : ∀ j ≤ R.J, B.cutoff * scale (R.side j) / R.side j ≤ d j)
    (hs : ∀ j, 0 < j → j ≤ R.J-200 →
      (R.L j).Moment ((M.lattice T).laws n).μ B (R.passes d (j+1))) :
    R.Moments ((M.lattice T).laws n).μ d B := by
  letI := ((M.lattice T).laws n).prob
  refine ⟨hw,hp,hd,fun j hj => ?_⟩
  rw [Route.before]
  split
  · subst j
    exact (h.start B.D B.hc (R.L 0) R.start).reduce hr he (Set.Subset.refl _)
  exact hs j (by omega) hj

theorem Initial.fixed (h : M.Initial T r C) (hc : 0 < c) {D : ℕ}
    (hw : k*200 ≤ D) (he : k*(R.J-200) ≤ D)
    (hp : ∀ j, 0 < d j) (hd : ∀ j ≤ R.J, c * scale (R.side j) / R.side j ≤ d j) :
    R.Moments ((M.lattice T).laws n).μ d (h.budget D hc).moved := by
  letI := ((M.lattice T).laws n).prob
  refine ⟨hw,hp,hd,fun j hj => ?_⟩
  have hu := R.span (Nat.zero_le j) (by omega)
  rw [Nat.sub_zero] at hu
  have hD : (R.L 0).i - (R.L j).i ≤ D := by
    have := (Nat.mul_le_mul_left k hj).trans he
    omega
  have ht := (h.start D hc (R.L 0) R.start).transport hu.1 R.start.le hD
  exact ht.reduce le_rfl le_rfl (Set.subset_univ _)

theorem bounded_history (M : Model N) (T : ℕ) [NeZero T] (hk : 0 < k)
    (J₀ : ℕ) (hc : 0 < c) :
    ∃ q y : ℝ, 0 < q ∧ ∀ (n : ℕ) (R : Route N T n k) (d : ℕ → ℝ),
      R.J ≤ J₀ → y ≤ R.final → (∀ j, 0 < d j) →
      (∀ j ≤ R.J, c * scale (R.side j) / R.side j ≤ d j) →
      ((M.lattice T).laws n).μ.real (R.passes d (R.J+1))ᶜ ≤ rare q R.final := by
  obtain ⟨r,C,h⟩ := M.microscopic T
  let D := k*(200+J₀)
  let E := (h.budget D hc).moved
  let P : Parameters := ⟨k,hk,1+T,by simp,E.gain,E.gain_pos,1,le_rfl,0⟩
  obtain ⟨y,hy⟩ := Route.sufficient E P
  refine ⟨P.c,y,P.hc,fun n R d hj hf hp hd => ?_⟩
  have h₁ : k*200 ≤ D := Nat.mul_le_mul_left k (by omega)
  have h₂ : k*(R.J-200) ≤ D := Nat.mul_le_mul_left k (by omega)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (NeZero.pos N)
  have ht : (T:ℝ) ≤ P.A * 8^3 * N := by
    change (T:ℝ) ≤ (1+(T:ℝ)) * 8^3 * N
    exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) T])
      (le_mul_of_one_le_right (by positivity) hN)
  exact M.R4 (h.fixed hc h₁ h₂ hp hd) ht le_rfl (hy _ hf)

end KS.Model
