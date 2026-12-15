import KSRefinement.SpatialLinear

/-!
# Propagating both coefficient estimates through a quadratic source

The matrix has ordered input pairs. Its absolute row bound uses the
bilinear coefficient sum, and its spatial area can be taken from
the first argument alone.
-/
noncomputable section
namespace KS.Reconstruction.Spatial
open Flat KS.Grid Cover Wilson Decay Finset Real Tile Tile.Box Tile.ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T M P s n i j l k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {μ r a b C D : ℝ}
variable {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular}
  {Q : Tile.ShellChart A k} {d : Decay.KernelCost} {v : Target N T → ℝ}
variable {X I J : Type} [Fintype I] [Fintype J]
  {p : X → Center N T} {F : I → X → ℝ} {G : J → X → ℝ} {β γ : ℝ}

omit [NeZero T] in
theorem Family.inputs {F : I → Target N T → ℝ} {G : I → Source N T k → ℝ}
    (h : Family (coarsePos N T) F C β) (g : Family (finePos N T k) G D β) :
    Family (inputPos N T k) (fun i => readInput (F i,G i)) (C+D) β := by
  refine ⟨add_nonneg h.nonneg g.nonneg,h.area,?_,fun i => ?_⟩
  · rintro (e|e)
    · exact le_add_of_le_of_nonneg (h.row e) g.nonneg
    exact le_add_of_nonneg_of_le h.nonneg (g.row e)
  rw [add_mul]
  exact (h.column i).inputs (g.column i)

theorem Family.joint_bound {F : I → ChartData N T k}
    (h : Family (inputPos N T k) (fun i => readInput (F i)) C β) (i : I) :
    ‖F i‖ ≤ C := by
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg h.nonneg).mpr fun e => h.entry i (.inl e))
    ((pi_norm_le_iff_of_nonneg h.nonneg).mpr fun e => h.entry i (.inr e))

theorem pair_rows {X Y : Type} [Fintype X] [Fintype Y]
    {P : I → X → ℝ} {Q : J → Y → ℝ} {K : X → Y → ℝ}
    (hp : ∀ x, ∑ i, |P i x| ≤ C) (hq : ∀ y, ∑ j, |Q j y| ≤ D)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hk : ∑ x, ∑ y, |K x y| ≤ a) :
    (∑ z : I × J, |∑ x, ∑ y, P z.1 x * (Q z.2 y * K x y)|) ≤ a * (C*D) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hk (mul_nonneg hc hd))
  apply (sum_le_sum (fun z _ => abs_sum_le_sum_abs
    (fun x => ∑ y, P z.1 x * (Q z.2 y * K x y)) univ)).trans
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun x _ => ?_
  apply (sum_le_sum (fun z _ => abs_sum_le_sum_abs
    (fun y => P z.1 x * (Q z.2 y * K x y)) univ)).trans
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [abs_mul,← mul_sum,← sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul (hp x) (hq y) (sum_nonneg fun _ _ => abs_nonneg _) hc) (abs_nonneg (K x y)))
  exact le_of_eq (by ring)

theorem second_rows (hQ : Q.AdjustedRows d) (m : ℕ) (e : Output N T k) :
    ∑ a, ∑ b, |Q.adjustedSecond N T m (inputUnit a) (inputUnit b) e| ≤ d.size := by
  apply le_trans _ (hQ N T m e).2
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_exp_iff.mpr
    (mul_nonneg d.pos.le (le_max_of_le_left dist_nonneg)))

theorem Family.response {F : I → ChartData N T k} {G : J → ChartData N T k}
    (h : Family (inputPos N T k) (fun i => readInput (F i)) C β)
    (g : Family (inputPos N T k) (fun j => readInput (G j)) D γ)
    (hQ : Q.AdjustedRows d) (m : ℕ) :
    Family (coarsePos (N*2^k) (T*2^k))
      (fun z : I × J => Q.adjustedSecond N T m (F z.1) (G z.2))
      (chartBound d * (C*D)) β := by
  have hcd := mul_nonneg h.nonneg g.nonneg
  refine ⟨mul_nonneg (chartBound_nonneg d) hcd,h.area,fun e => ?_,fun z => ?_⟩
  · apply le_trans _ ((pair_rows h.row g.row h.nonneg g.nonneg (second_rows hQ m e)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) hcd))
    exact le_of_eq (sum_congr rfl fun z _ => congrArg abs
      (Q.adjustedSecond_sum m (F z.1) (G z.2) e))
  apply ((h.column z.1).response (g.joint_bound z.2) hQ m).mono
  rw [mul_right_comm C β D,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hcd) h.area

end KS.Reconstruction.Spatial
