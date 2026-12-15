import KSRefinement.CubeEquation

/-!
# Joint derivatives of the physical constrained solution

The equation has a subexponential majorant at every finite order.
The derivative of its implicit solution uses the inverse bound of
two from the coarea chart, without a volume factor in that inverse.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)


open Decay

include Q in
theorem equation_bound (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∃ w : ℕ → ℝ, Subexponential w ∧
    ∀ i q, ‖q‖ < r → AtBound n (equation i k) q (w i) := by
  obtain ⟨s,hs,u,v,h⟩ := Q.splitting_bounds n
  obtain ⟨t,ht,hd⟩ := joint_hard k
  obtain ⟨C,hc,hf⟩ := hd n
  have h₁ := Subexponential.const zero_le_one
  have hL := h.base.compose h₁ n
  have hR := h.inverse.compose h₁ n
  have hF := (Subexponential.const hc).compose (h₁.max h₁) n
  have hZ := (source_majorant k).productCost hL h₁ n
  have hW := target_majorant.productCost hR (hF.add hZ) n
  have hP := h₁.add (target_majorant.productCost hR hL n)
  have hV := (source_majorant k).productCost hP h₁ n
  refine ⟨min s (min t 1),by positivity,_,(h₁.add hW).add hV,fun i q hq => ?_⟩
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hq
  obtain ⟨ht',h₀⟩ := lt_min_iff.mp hb
  have hx : ‖q.1.1‖ ≤ ‖q‖ := (norm_fst_le q.1).trans (norm_fst_le q)
  have hid := AtBound.unitBall h₀.le n
  have hl := EntryBound.comp (g := fun y => y.1.1) (x := q)
    (h.left i q.1.1 (hx.trans_lt ha)) hid.fst.fst
  have hr := EntryBound.comp (g := fun y => y.1.1) (x := q)
    (h.right i q.1.1 (hx.trans_lt ha)) hid.fst.fst
  have hp := EntryBound.unit.sub (hr.mul hl)
  have ht'' : ‖(q.1.1,q.2)‖ < t := by
    rw [Prod.norm_def]
    exact max_lt (hx.trans_lt ht') ((norm_snd_le q).trans_lt ht')
  have he := AtBound.comp (f := fun y => (y.1.1,y.2)) (x := q) (hf i _ ht'')
    (hid.fst.fst.prod hid.snd)
  exact (hid.snd.add (hr.mulVec (he.sub (hl.mulVec hid.snd)))).sub (hp.mulVec hid.fst.snd)

theorem solve_bound (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ w : ℕ → ℝ, Subexponential w ∧
    ∀ i p, ‖p‖ < s → AtBound n (Q.cubeSolve i) p (w i) := by
  obtain ⟨r,hr,w,hw,h⟩ := Q.equation_bound (n+1)
  obtain ⟨s,hs,hs',he⟩ := Q.solve_chart hr
  have hB : 0 ≤ max 1 Q.R.r := zero_le_one.trans (le_max_left ..)
  refine ⟨s,hs,_,hw.implicitCost (Subexponential.const hB)
    (Subexponential.const zero_le_two) (n+1),fun i p hp => ?_⟩
  have hn : ∀ᶠ q in 𝓝 p, ‖q‖ < s := continuousAt_id.norm.eventually (gt_mem_nhds hp)
  have hd := parameter_level_solution (L := cubeL i k) (R := cubeR i k)
    (f := cubeF i k) (v := Prod.snd) (u := Q.cubeSolve i)
    (p := finePos (i+1) (i+1) k) (r := Q.R.r) (η := Q.R.η)
    (n := n) (x := p) (hn.mono fun q hq => (he i q hq).1)
    (hn.mono fun q hq => (he i q hq).2.1)
    (hn.mono fun q hq => (he i q hq).2.2.1)
    (hp.le.trans hs') (h i _ (he i p hp).2.2.2)
  exact hd.lower (Nat.le_succ n)

end KS.Tile.ShellChart
