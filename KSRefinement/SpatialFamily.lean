import KSRefinement.SpatialResponse

/-!
# Coefficient families on a spatial grid

The first parameter bounds the absolute row sums. The second
parameter is the effective spatial area of one noise coordinate.
It stays fixed during interpolation to higher resolutions.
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

structure Family (p : X → Center N T) (F : I → X → ℝ) (C β : ℝ) : Prop where
  nonneg : 0 ≤ C
  area : 0 ≤ β
  row : ∀ e, ∑ i, |F i e| ≤ C
  column : ∀ i, Spread p (F i) (C*β)

omit [NeZero T] in
theorem Family.mono (h : Family p F C β) (hc : C ≤ D) : Family p F D β :=
  ⟨h.nonneg.trans hc,h.area,fun e => (h.row e).trans hc,
    fun i => (h.column i).mono (mul_le_mul_of_nonneg_right hc h.area)⟩

omit [NeZero T] in
theorem Family.zero (p : X → Center N T) (hc : 0 ≤ C) (hb : 0 ≤ β) :
    Family p (fun _ : I => 0) C β :=
  ⟨hc,hb,fun _ => by simpa using hc,fun _ => Spread.zero _ (mul_nonneg hc hb)⟩

omit [NeZero T] in
theorem Family.scale (h : Family p F C β) (ha : 0 ≤ a) :
    Family p (fun i => a • F i) (a*C) β := by
  refine ⟨mul_nonneg ha h.nonneg,h.area,fun e => ?_,fun i => ?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ha,← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.row e) ha
  rw [mul_assoc]
  exact (h.column i).scale ha

omit [NeZero T] in
theorem Family.entry (h : Family p F C β) (i : I) (e : X) : |F i e| ≤ C :=
  (single_le_sum (f := fun j => |F j e|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans (h.row e)

omit [NeZero T] in
theorem Family.bound [Fintype X] (h : Family p F C β) (i : I) : ‖F i‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg h.nonneg).mpr fun e => h.entry i e

omit [NeZero T] in
theorem Family.linear [Fintype X] (h : Family p F C β)
    (L : (X → ℝ) →L[ℝ] ℝ) (hl : ∀ x, |L x| ≤ D * ‖x‖) (hd : 0 ≤ D) :
    ∑ i, |L (F i)| ≤ D*C := by
  let c (i : I) := if 0 ≤ L (F i) then (1:ℝ) else -1
  let v := ∑ i, c i • F i
  have he (i) : c i * L (F i) = |L (F i)| := by
    unfold c
    split
    · rename_i hi
      rw [abs_of_nonneg hi,one_mul]
    · rename_i hi
      rw [abs_of_neg (lt_of_not_ge hi),neg_one_mul]
  have hv : ‖v‖ ≤ C := by
    apply (pi_norm_le_iff_of_nonneg h.nonneg).mpr
    intro e
    rw [Real.norm_eq_abs]
    unfold v
    rw [Finset.sum_apply]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ (h.row e)
    refine sum_le_sum fun i _ => ?_
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    simp [c,apply_ite abs]
  have hx : L v = ∑ i, |L (F i)| := by simp only [v,map_sum,map_smul,smul_eq_mul,he]
  rw [← hx]
  exact (le_abs_self _).trans ((hl v).trans (mul_le_mul_of_nonneg_left hv hd))

omit [NeZero T] in
theorem Family.matrix {Y : Type} [Fintype Y] (h : Family p F C β) (e : Y → X)
    (hy : Function.Injective (fun x => foot (p (e x)))) :
    Averaging.Rows (fun x i => F i (e x)) C ∧
      Averaging.Cols (fun x i => F i (e x)) ((N:ℝ)^2*(C*β)) := by
  refine ⟨fun _ => h.row _,?_⟩
  intro i
  obtain ⟨f,hf,hv⟩ := h.column i
  exact (sum_le_sum (fun x _ => hv (e x))).trans ((sum_injection_le _ hy _ hf.nonneg).trans hf.total)

end KS.Reconstruction.Spatial
