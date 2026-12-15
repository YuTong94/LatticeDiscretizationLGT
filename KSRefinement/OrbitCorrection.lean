import KSRefinement.OrbitStage

/-!
# A correction at one degree over the entire sequence of ratios

Use zero at the microscopic ratio. The short groups determine the
other initial values. For the full groups, take the nonlinear output
as source and solve the verified linear recurrence. The same formula
then describes the short groups since transport annihilates zero.
-/
noncomputable section
namespace KS.Block
open Iteration Rooted Trial Axial Tile Filter Topology
open Cover (Component)
open scoped Classical
set_option synthInstance.maxSize 1024

variable {S T : Schedule} {A : Interaction S} {B : Interaction T}
  {μ ν p q : ℝ} {m k n : ℕ} {d e : Degree 5} {X : ℕ → Jets} {v : Jets}

variable {hA : A.Regular} {hp : 0 < μ} {hl : μ ≤ S.μ} {y : ℕ → Space Component d}

structure Correction (hA : A.Regular) (hp : 0 < μ) (hl : μ ≤ S.μ)
    (q : ℝ) (d : Degree 5) (y : ℕ → Space Component d) : Prop where
  zero : y 0 = 0
  canonical : ∀ m, Canonical (y m)
  compared : MeshRate S q y
  response : ∀ k, 0 < k → k ≤ S.k → ∀ m, m = 0 ∨ k = S.k → ∀ x, LocalField x →
    form hp 0 Cover.radius d.k (y (m+k)) (fun _ => x) =
      Interaction.coefficient hA k m d x + form hp 0 Cover.radius d.k
        ((S.withWeight hp hl).transport d m (y m)) (fun _ => x)

theorem correction_of_outputs (hd : ¬d.Gaussian) (hq : (S.withWeight hp hl).Allows q)
    {w : ℕ → ℕ → Jets}
    (hw : ∀ k ≤ S.k, (charts A hA k).ComparedOutput hp q (w k)) :
    ∃ y, Correction hA hp hl q d y := by
  let T := S.withWeight hp hl
  let b (i : Fin S.k) : Space Component d := if i.val = 0 then 0 else w i 0 d
  let F (m : ℕ) := w S.k m d
  let y := T.solve b F
  have hc : MeshRate T q F := (hw S.k le_rfl).compared d
  have hb (i : Fin S.k) : Canonical (b i) := by
    unfold b
    split
    · exact Canonical.zero
    exact (hw i i.isLt.le).canonical 0 d
  have hz : y 0 = 0 := (T.solve_start b F ⟨0,S.steps⟩).trans (if_pos rfl)
  refine ⟨y,hz,T.solve_canonical hb (fun m => (hw S.k le_rfl).canonical m d),
    hc.solution hq hd b,?_⟩
  intro k hk hk' m hm x hx
  have he : y (m+k) = w k m d + T.transport d m (y m) := by
    rcases hk'.eq_or_lt with h|h
    · subst k
      exact (T.solve_step b F m).trans (add_comm ..)
    have hm' := hm.resolve_right h.ne
    subst m
    rw [hz,map_zero,add_zero,zero_add]
    exact (T.solve_start b F ⟨k,h⟩).trans (if_neg hk.ne')
  rw [he,map_add,ContinuousMultilinearMap.add_apply]
  exact congrArg (· + _) ((hw k hk').represents m d x hx).symm

theorem PartialOrbit.correction (H : PartialOrbit hA p n) (hd : ¬d.Gaussian)
    (hq : 0 < q) (hqp : q < p) :
    ∃ μ, ∃ hp : 0 < μ, ∃ hl : μ ≤ S.μ, ∃ y, Correction hA hp hl q d y := by
  obtain ⟨μ,hμ,h⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT S.positive)).and
    (ShellChart.charts_compared hA H.compared H.allows hq hqp)).exists
  have hp := hμ.1
  have hl := hμ.2.le
  refine ⟨μ,hp,hl,?_⟩
  have he (k : ℕ) : ∃ w, k ≤ S.k → (charts A hA k).ComparedOutput hp q w := by
    by_cases hk : k ≤ S.k
    · obtain ⟨w,hw⟩ := h k hk hp
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun hk' => (hk hk').elim⟩
  choose w hw using he
  exact correction_of_outputs hd ((H.allows.lower hq hqp.le).change hp hl) hw

end KS.Block
