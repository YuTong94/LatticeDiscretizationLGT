import KSRefinement.SpatialCellDistance
import KSRefinement.SpatialLinear

/-!
# Spatial decay of one noise column before and after interpolation
-/
noncomputable section
namespace KS.Reconstruction.Spatial
open SpatialHeat Flat KS.Grid Cover Wilson Decay Finset Real Tile Tile.Box Tile.ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T M P s n i j l k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {r p C D : ℝ} {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular}
  {Q : Tile.ShellChart A k} {d : Decay.KernelCost} {v : Target N T → ℝ}

omit [NeZero M] in
theorem base_onto (hm : M = N*s) (hs : 0 < s) (y : ZMod N) :
    ∃ x : ZMod M, base N s x = y := by
  refine ⟨((y.val*s:ℕ):ZMod M),?_⟩
  have h : y.val*s < M := (Nat.mul_lt_mul_of_pos_right y.val_lt hs).trans_eq hm.symm
  rw [base,ZMod.val_natCast,Nat.mod_eq_of_lt h,Nat.mul_div_cancel _ hs,ZMod.natCast_zmod_val]

omit [NeZero M] in
theorem parent_onto (hm : M = N*s) (hs : 0 < s) (y : Vertex N) :
    ∃ x : Vertex M, parent N s x = y := by
  obtain ⟨a,ha⟩ := base_onto hm hs y.1
  obtain ⟨b,hb⟩ := base_onto hm hs y.2
  exact ⟨(a,b),Prod.ext ha hb⟩

/-- One center works on all time slices and all components. -/
def Localized (v : Target N T → ℝ) (r p C : ℝ) :=
  ∃ z : Vertex N, ∀ e, |v e| * exp (r * separation (foot (coarsePos N T e)) z / p) ≤ C

theorem localized_zero (N T : ℕ) [NeZero N] [NeZero T] (hc : 0 ≤ C) :
    Localized (0 : Target N T → ℝ) r p C := by
  exact ⟨0,fun e => by simpa only [Pi.zero_apply,abs_zero,zero_mul] using hc⟩

omit [NeZero N] [NeZero T] in
theorem Localized.scale (h : Localized v r p C) (ha : 0 ≤ D) :
    Localized (D • v) r p (D*C) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,fun e => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ha,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hz e) ha

theorem Localized.regrid (h : Localized v r (mesh N) C) (hn : N = M) (ht : T = P) :
    Localized (KS.Reconstruction.regrid N T M P v) r (mesh M) C := by
  subst M P
  rwa [regrid_self]

theorem mesh_ratio (N : ℕ) [NeZero N] (r : ℝ) (x y : Vertex N) :
    r * separation x y / mesh N = r * cells x y := by
  have h := mesh_pos N
  rw [SpatialHeat.separation]
  field_simp
  ring

theorem noise_localized (hq : Q.AdjustedRows d) (hr : 0 < r)
    (h : r * (2:ℝ)^k ≤ d.rate) (m : ℕ) (a : Source N T k) :
    Localized (Q.noiseFirst N T m (Flat.unit a)) r (mesh (N*2^k))
      (d.size * exp (2*d.rate)) := by
  obtain ⟨z,hz⟩ := parent_onto (M := N*2^k) rfl (by positivity) (foot (finePos N T k a))
  refine ⟨z,fun e => ?_⟩
  let w := outPos N T k e.1
  have hw : foot w = parent N (2^k) e.1.1.2 := foot_parent N T _ _
  have hb := (single_le_sum (f := fun j => exp (d.rate * dist w (finePos N T k j)) *
      |Q.noiseFirst N T m (Flat.unit j) e|) (fun _ _ => by positivity) (mem_univ a)).trans
    (hq.noise m e)
  rw [mesh_ratio]
  have he : r * cells e.1.1.2 z ≤ d.rate * dist w (finePos N T k a) + 2*d.rate := by
    have ht := cells_parent (M := N*2^k) (N := N) (s := 2^k) rfl (by positivity) e.1.1.2 z
    rw [← hw,hz,Nat.cast_pow,Nat.cast_ofNat] at ht
    have h' := mul_le_mul_of_nonneg_left ht hr.le
    rw [← mul_assoc] at h'
    have hx := cells_nonneg (foot w) (foot (finePos N T k a))
    exact h'.trans ((mul_le_mul h (add_le_add (cells_foot ..) le_rfl)
      (by positivity) d.pos.le).trans_eq (by ring))
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (exp_pos (2*d.rate)).le)
  rw [mul_comm (exp (d.rate*_)),mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (abs_nonneg _)

omit [NeZero N] [NeZero T] in
theorem local_control {z : Vertex N} (hC : 0 ≤ C)
    (hv : ∀ e, |v e| * exp (r * cells (foot (coarsePos N T e)) z) ≤ C)
    (hr : 0 < r) (w : Center N T) :
    ControlledAt r (C * exp (-r * cells (foot w) z)) w v := by
  intro e
  have he := (le_div_iff₀ (exp_pos _)).mpr (hv e)
  rw [div_eq_mul_inv,← exp_neg] at he
  apply he.trans
  rw [mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC
  have hh := (cells_triangle (foot w) (foot (coarsePos N T e)) z).trans
    (add_le_add (cells_foot _ _) le_rfl)
  linarith only [mul_le_mul_of_nonneg_left hh hr.le]

def liftCost (S : Block.Schedule) (r : ℝ) := Block.growthCost r S.c * exp (2*r)

theorem liftCost_nonneg (S : Block.Schedule) (r : ℝ) :
    0 ≤ liftCost S r := mul_nonneg (Block.growthCost_nonneg S.short.1 _) (exp_pos _).le

theorem Localized.interpolate (S : Block.Schedule) (n : ℕ) (hl : l ≤ i)
    {v : Connection N T l} (hr : 0 < r) (hg : r < Slab.decayRate S.c)
    (hC : 0 ≤ C) (h : Localized v r (mesh (N*2^l)) C) :
    Localized (KS.Reconstruction.interpolate S N T n i l v) r (mesh (N*2^l))
      (liftCost S r * C) := by
  obtain ⟨z,hz⟩ := h
  simp only [mesh_ratio] at hz
  have hs : 0 < (2:ℕ)^(i-l) := by positivity
  have hm := (Cube.side_factor N hl).symm
  obtain ⟨a,ha⟩ := parent_onto hm hs z
  refine ⟨a,fun e => ?_⟩
  let w := parentAt (N*2^l) (T*2^l) (2^(i-l)) (site e.1.1)
  have h₀ := local_control hC hz hr w
  have h₁ := (physical_test S.short.1 (by positivity : 0 < (2:ℕ)^(n-i))
    hs hr.le hg (mul_nonneg hC (exp_pos _).le) h₀ e.2 (site e.1.1,e.1.2)).1
  change |KS.Reconstruction.interpolate S N T n i l v e| ≤
    Block.growthCost r S.c * (C * exp (-r * cells (foot w) z) * exp (r * dist w w)) at h₁
  rw [dist_self,mul_zero,exp_zero,mul_one] at h₁
  have hd := separation_parent hm hs e.1.1.2 a
  rw [ha,← foot_parent (N*2^l) (T*2^l) (2^(i-l)) e.1.1] at hd
  have hp := mesh_pos (N*2^l)
  have hb : r * SpatialHeat.separation e.1.1.2 a / mesh (N*2^l) ≤
      r * cells (foot w) z + 2*r := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hr.le) hp.le).trans_eq ?_
    change r * (SpatialHeat.separation (foot w) z + 2*mesh (N*2^l)) / mesh (N*2^l) = _
    rw [mul_add,add_div,mesh_ratio]
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans ?_
  rw [liftCost,mul_assoc,mul_assoc,← exp_add,mul_assoc,mul_comm (exp (2*r))]
  have hx : -r * cells (foot w) z + r * SpatialHeat.separation e.1.1.2 a / mesh (N*2^l) ≤
      2*r := by linarith only [hb]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) hC)
    (Block.growthCost_nonneg S.short.1 _)

end KS.Reconstruction.Spatial
