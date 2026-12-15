import KSRefinement.SpatialFamily

/-!
# Absolute row and spatial column bounds for each linear operation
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

def interpBound (S : Block.Schedule) := max (interpCost S) (propagationCost S)
def chartBound (d : KernelCost) := max d.size (chartCost d)

theorem interpBound_nonneg (S : Block.Schedule) : 0 ≤ interpBound S :=
  (interpCost_nonneg S).trans (le_max_left ..)

theorem chartBound_nonneg (d : KernelCost) : 0 ≤ chartBound d :=
  d.nonneg.trans (le_max_left ..)

omit [NeZero T] [NeZero P] in
theorem Family.transform {Y : Type} [Fintype X] [Fintype Y] {q : Y → Center M P}
    (h : Family p F C β) (L : (X → ℝ) →L[ℝ] (Y → ℝ))
    (hl : ∀ x, ‖L x‖ ≤ a * ‖x‖) (ha : 0 ≤ a)
    (hc : ∀ i, Spread q (L (F i)) (b * (C*β))) :
    Family q (fun i => L (F i)) (max a b * C) β := by
  refine ⟨mul_nonneg (ha.trans (le_max_left ..)) h.nonneg,h.area,?_,fun i => ?_⟩
  · intro e
    let A := (ContinuousLinearMap.proj e : (Y → ℝ) →L[ℝ] ℝ).comp L
    have ht : ∀ x, |A x| ≤ a * ‖x‖ := fun x => (norm_le_pi_norm (L x) e).trans (hl x)
    exact (h.linear A ht ha).trans (mul_le_mul_of_nonneg_right (le_max_left ..) h.nonneg)
  rw [mul_assoc]
  exact (hc i).mono (mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg h.nonneg h.area))

theorem Family.regrid {F : I → Target N T → ℝ}
    (h : Family (coarsePos N T) F C β) (hn : N = M) (ht : T = P) :
    Family (coarsePos M P) (fun i => regrid N T M P (F i)) C β := by
  subst M P
  simpa only [regrid_self] using h

theorem Family.interpolate (S : Block.Schedule) (n : ℕ) (hl : l ≤ i)
    {F : I → Connection N T l} (h : Family (coarsePos (N*2^l) (T*2^l)) F C β) :
    Family (coarsePos (N*2^i) (T*2^i)) (fun j => interpolate S N T n i l (F j))
      (interpBound S * C) β :=
  h.transform _ (interpolate_le S n i) (interpCost_nonneg S)
    (fun j => (h.column j).interpolate S n hl)

theorem noise_norm (hQ : Q.AdjustedRows d) (m : ℕ) (x : Source N T k → ℝ) :
    ‖Q.noiseFirst N T m x‖ ≤ d.size * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg d.nonneg (norm_nonneg _))).mpr
  intro e
  rw [Real.norm_eq_abs,Q.noiseFirst_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (hQ.noise m e) (norm_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,mul_comm |x i|]
  exact mul_le_mul (le_mul_of_one_le_left (abs_nonneg _)
    (one_le_exp_iff.mpr (mul_nonneg d.pos.le dist_nonneg))) (norm_le_pi_norm x i)
      (abs_nonneg _) (mul_nonneg (exp_pos _).le (abs_nonneg _))

theorem Family.noise {F : I → Source N T k → ℝ}
    (h : Family (finePos N T k) F C β) (hQ : Q.AdjustedRows d) (m : ℕ) :
    Family (coarsePos (N*2^k) (T*2^k)) (fun i => Q.noiseFirst N T m (F i))
      (chartBound d * C) β :=
  h.transform _ (noise_norm hQ m) d.nonneg (fun i => (h.column i).noise hQ m)

end KS.Reconstruction.Spatial
