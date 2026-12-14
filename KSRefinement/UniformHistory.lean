import KSRefinement.RegularWindow

/-!
# The history estimate with uniform constants, (R2) through (R4)

The matching condition concerns the laws after restriction. A zero-mass
restriction needs no comparison. The microscopic estimate, the trial
moment, transport, all tilings, and the mixed recurrence are used here.
-/

noncomputable section
namespace KS.Tile.Route
open Real Trial Block MeasureTheory

variable {N T n k : ℕ} [NeZero N] [NeZero T] (R : Route N T n k)

def Matching (ξ : Measure (States N T n)) (μ ρ : ℝ) (v : ℕ → Jets) (d : ℕ → ℝ) (A : ℝ) :=
  ∀ j, 0 < j → j ≤ R.J-200 →
    Matched ξ (R.passes d (j+1)) (R.L j) μ ρ (v (n-(R.L j).i)) (d j)
      (A/2 * exp (-2*level N (R.L j).i))

omit [NeZero T] in
theorem side_final {x : ℝ} (hx : x ≤ R.final) {j : ℕ} (hj : j ≤ R.J) : x ≤ R.side j := by
  apply le_trans _ (R.lower hj)
  rw [R.exponential]
  exact hx.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

end KS.Tile.Route
namespace KS.Model
open Tile Trial Real Block MeasureTheory

variable {N T k : ℕ} [NeZero N] [NeZero T] {μ ρ c b A : ℝ} {v : ℕ → Jets}

theorem retained_moments (M : Model N) (T k : ℕ) [NeZero T]
    (C : Control μ v) (hm : 0 < μ) (hr : 0 < ρ) (hc : 0 < c) (b : ℝ) (ha : 0 ≤ A) :
    ∃ (B : Budget) (y : ℝ), ∀ (n : ℕ) (R : Route N T n k) (d : ℕ → ℝ),
      y ≤ R.final → R.Window c b d →
      R.Matching ((M.lattice T).laws n).μ μ ρ v d A →
      R.Moments ((M.lattice T).laws n).μ d B := by
  obtain ⟨r,K,h⟩ := M.microscopic T
  let D := k*200
  let H := C.budget D hr hc ha
  let B : Budget := ⟨D,min r H.rate,max K H.entropy,c,lt_min h.hr H.hr,
    h.he.trans_le (le_max_left _ _),hc⟩
  obtain ⟨x,hx⟩ := cutoff_window hc b C.positive
  refine ⟨B,max x (C.threshold ρ),fun n R d hy hw he => ?_⟩
  letI := ((M.lattice T).laws n).prob
  refine h.history (B := B) le_rfl (min_le_left _ _) (le_max_left _ _)
    hw.positive hw.lower (fun j hj hj' => ?_)
  have hl : j ≤ R.J := by omega
  have hf := R.side_final hy hl
  obtain ⟨hs,hd⟩ := hx _ ((le_max_left _ _).trans hf) _ (hw.lower j hl) (hw.upper j hl)
  have he' : 2 * (A/2 * exp (-2*level N (R.L j).i)) ≤ A := by
    rw [← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact mul_le_of_le_one_right ha (exp_le_one_iff.mpr (by linarith [Trial.nonneg N (R.L j).i]))
  exact (C.regular_moment D hm hr hc ha he' ((le_max_right _ _).trans hf) hs hd (he j hj hj')).reduce
    (min_le_right _ _) (le_max_right _ _) (Set.Subset.refl _)

theorem uniform_history (M : Model N) (T : ℕ) [NeZero T] (hk : 0 < k)
    {S : Schedule} (F : Interaction S) (hF : F.Regular) (hr : 0 < ρ)
    (hc : 0 < c) (b : ℝ) (ha : 0 ≤ A) :
    ∃ q y : ℝ, 0 < q ∧ ∀ (n : ℕ) (R : Route N T n k) (d : ℕ → ℝ),
      y ≤ R.final → R.Window c b d →
      R.Matching ((M.lattice T).laws n).μ S.μ ρ F.atRatio d A →
      ((M.lattice T).laws n).μ.real (R.passes d (R.J+1))ᶜ ≤ rare q R.final := by
  obtain ⟨B,y,h⟩ := M.retained_moments T k (control F hF) S.positive hr hc b ha
  let P : Parameters := ⟨k,hk,1+T,by simp,B.gain,B.gain_pos,1,le_rfl,0⟩
  obtain ⟨x,hx⟩ := Route.sufficient B P
  refine ⟨P.c,max x y,P.hc,fun n R d hy hw hm => ?_⟩
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (NeZero.pos N)
  have ht : (T:ℝ) ≤ P.A * 8^3 * N := by
    change (T:ℝ) ≤ (1+(T:ℝ)) * 8^3 * N
    exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) T])
      (le_mul_of_one_le_right (by positivity) hN)
  exact M.R4 (h n R d ((le_max_right _ _).trans hy) hw hm) ht le_rfl
    (hx _ ((le_max_left _ _).trans hy))

end KS.Model
