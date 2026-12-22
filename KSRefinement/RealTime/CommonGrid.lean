import KSRefinement.RealTime.Spacing
import KSRefinement.RealTime.ScaleBounds

/-!
# Comparing arbitrary Euclidean insertion lists at a common time step

The same blocked laws work for the entire finite family of loops. Stationarity
and commutation with blocking supply the error at each retained time.
-/
noncomputable section
namespace KS.RealTime
open Real Filter MeasureTheory Wilson
set_option synthInstance.maxSize 4096
attribute [local irreducible] Stability.amplitude

variable {α : Type} {N T : ℕ} [NeZero N] [NeZero T] {p : PhysicalParameters N}
  (R : p.Trajectory T) (γ : α → Rectangle)

include R in
theorem common_discrepancies [Finite α] :
    ∀ᶠ x : ℝ in atTop, ∀ a n i j, i ≤ n → Grouped R.S.k i j →
      Scales x (level N i) (level N j) 1 0 →
      p.model.meanDiscrepancy T [γ a] n i ≤ modulus 1 x := by
  refine eventually_all.mpr fun a => ?_
  obtain ⟨A,q,K,D,hA,hq,hK,h⟩ := R.observable_cost [γ a]
  have ha := one_le_two.trans hA
  filter_upwards [strengthen_scales D hK,time_window (K := K) (T := D) ha hq 1000000,
    observable_decay ha (Stability.amplitude_pos ha) hq] with x hs ht ho n i j hi hj hx
  have h' := hs _ _ hx
  exact (h n i j hi hj h'.large h'.separated (ht _ _ h')).trans (ho _ _ hx)

/-- The product average on level n sampled in units of the level i time grid. -/
def gridExpectation (M : Model N) (T n i : ℕ) [NeZero T] (l r : EndList α) :=
  (samples M γ n T (2^(n-i))).expect ((M.lattice T).laws n).μ l r

theorem euclidean_comparison (M : Model N) {n n' i m : ℕ} {B x : ℝ}
    (hi : i ≤ n) (hi' : i ≤ n')
    (htv : Comparison.tv (M.blocked T n i) (M.blocked T n' i) ≤ B * modulus 1 x)
    (he : ∀ a, M.meanDiscrepancy T [γ a] n i ≤ modulus 1 x)
    (he' : ∀ a, M.meanDiscrepancy T [γ a] n' i ≤ modulus 1 x)
    (l r : EndList α) (hm : l.length + r.length ≤ m) :
    |gridExpectation γ M T n i l r - gridExpectation γ M T n' i l r| ≤
      (2*B+2*m)*modulus 1 x := by
  let := ((M.lattice T).laws n).prob
  let := ((M.lattice T).laws n').prob
  refine ((samples M γ n T (2^(n-i))).compare (samples M γ n' T (2^(n'-i)))
    (samples M γ i T 1) (μ := ((M.lattice T).laws n).μ) (ν := ((M.lattice T).laws n').μ)
    (Binary.measurable_endpoint _ _ _ _) (Binary.measurable_endpoint _ _ _ _) (e := modulus 1 x)
    l r (fun a u => (discrepancy_at M γ a hi u).le.trans (he a))
    (fun a u => (discrepancy_at M γ a hi' u).le.trans (he' a))).trans ?_
  unfold Model.blocked at htv
  have ht : (l.length+r.length:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [htv,mul_le_mul_of_nonneg_right ht (show 0 ≤ modulus 1 x from (exp_pos _).le)]

include R in
/-- Equation (3) on the whole circle. No duration or separation restrictions
are imposed on the grid insertions in this estimate. -/
theorem common_expectations [Finite α] (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ i ≤ n,
      level N n/64 ≤ level N i ∧ level N i ≤ level N n/48 ∧
      ∀ n' ≥ n, ∀ l r : EndList α, l.length + r.length ≤ m →
        |gridExpectation γ p.model T n i l r - gridExpectation γ p.model T n' i l r| ≤
          C * modulus 1 (level N n) := by
  obtain ⟨B,hB,hlaw⟩ := R.grid 1 0 le_rfl
  refine ⟨2*B+2*m,by positivity,?_⟩
  filter_upwards [hlaw,(level_top N).eventually (common_discrepancies R γ),
    (level_top N).eventually law_decay] with n hn he hb
  obtain ⟨i,j,hi,hj,hs,hl⟩ := hn
  refine ⟨i,hi.le,hs.coarse,hs.fine,?_⟩
  intro n' hnn'
  have hi' := hi.le.trans hnn'
  exact euclidean_comparison γ _ hi.le hi'
    ((hl n' hnn').trans (mul_le_mul_of_nonneg_left hb hB.le))
    (fun a => he a _ _ _ hi.le hj hs) (fun a => he a _ _ _ hi' hj hs)

include R in
theorem common_grid [Finite α] (m : ℕ) {K d u₀ : ℝ} (hk : 0 ≤ K) (hd : 0 < d)
    (hu : u₀ ≤ 1) (hinc : TimeModulus p.model γ T K (2*d) u₀) :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧
      δ ≤ exp (-(1/128)*level N n) ∧ ∀ n' ≥ n,
        Data (physical p.model γ n) (physical p.model γ n') m D δ (3*m*K+1) d u₀
          (C*modulus 1 (level N n)) := by
  obtain ⟨C,hC,he⟩ := common_expectations R γ m
  obtain ⟨D,hD,hshort,hgrid⟩ := grid_width p.model T m
  refine ⟨D,C,hD,hC,?_⟩
  filter_upwards [he,eventually_ge_atTop 1,(level_top N).eventually hgrid] with n hn hn' hg
  obtain ⟨i,hi,hs,_,hl⟩ := hn
  obtain ⟨hstep,hδ⟩ := hg i hs
  refine ⟨dt p.model T i,dt_pos _ _ _,hδ,?_⟩
  intro n' hnn'
  have hi' := hi.trans hnn'
  let := ((p.model.lattice T).laws n).prob
  let := ((p.model.lattice T).laws n').prob
  have h := transfer_on_grid (T := T) p.model γ hn' hi hD hshort
  have h' := transfer_on_grid (T := T) p.model γ (hn'.trans hnn') hi' hD hshort
  exact h.data h' hD hstep hk hd hu (hinc.restrict hi) (hinc.restrict hi') (hl n' hnn')

include R in
/-- Real-time comparison from the sole additional estimate (6). -/
theorem of_time_modulus [Finite α] (m : ℕ) {H K d u₀ : ℝ} (hH : 0 ≤ H) (hk : 0 ≤ K)
    (hd : 0 < d) (hu₀ : 0 < u₀) (hu : u₀ ≤ 1) (hinc : TimeModulus p.model γ T K d u₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ n' ≥ n,
      ∀ l : List (α × ℝ), l.length = m → InWindow H l →
        ‖(physical p.model γ n).correlation l - (physical p.model γ n').correlation l‖ ≤
          C*modulus c (logs (m/2) (level N n)) := by
  obtain ⟨D,A,hD,hA,hgrid⟩ := common_grid R γ m hk (half_pos hd) hu
    (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hinc)
  obtain ⟨C,c,hC,hc,h⟩ := ordered α m hD hH hu₀ hA zero_lt_one (half_pos hd)
    (show 0 ≤ 3*(m:ℝ)*K+1 by positivity) (show (0:ℝ) < 1/128 by norm_num)
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [hgrid,(level_top N).eventually h] with n hn he n' hn'
  obtain ⟨δ,hδ,hf,hdata⟩ := hn
  exact he δ _ _ hδ hf (hdata _ hn')

end KS.RealTime
