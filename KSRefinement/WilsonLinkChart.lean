import KSRefinement.WilsonGeometry

/-!
# From link estimates to physical log estimates
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set Smooth Finset
variable {J K A B C E : ℝ} {f g X : Data N} {U : Config N}
  {x : Vertex N} {i : Fin 2} {a b t : ℝ} {s : Set ℝ}

theorem Geometry.coord_diff (h : Geometry J) {V : Config N}
    (he : ∀ x i, ‖(U x i : Quat) - V x i‖ ≤ mesh N * E) :
    ‖coord U - coord V‖ ≤ J * E := by
  have hm := mesh_pos N
  have he₀ := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (he 0 0)) hm
  refine data_le (mul_nonneg h.pos.le he₀) fun o x => ?_
  rw [Pi.sub_apply,Pi.sub_apply,coord,coord,← mul_sub,norm_mul,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg N)]
  refine (mul_le_mul_of_nonneg_left ((h.log_diff o.2 _ _).trans
    (mul_le_mul_of_nonneg_left (he x o.1) h.pos.le)) (Nat.cast_nonneg N)).trans_eq ?_
  rw [mul_left_comm,← mul_assoc (N:ℝ),mesh,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)),one_mul]

theorem Geometry.coord_size (h : Geometry J) (hu : ShortLinks U A) :
    ‖coord U‖ ≤ J * A := by
  have hh := h.coord_diff (U := U) (V := 1) (E := A) hu
  have he : coord (1 : Config N) = 0 := by
    funext o x
    change (N:ℝ) * Axial.component o.2 1 = 0
    rw [Axial.component_one,mul_zero]
  rwa [he,sub_zero] at hh

omit [NeZero N] in
theorem signed_link (hu : LinkSlope U B) {v : Vertex N} (hv : step v) (x : Vertex N)
    (i : Fin 2) : ‖(U (x+v) i : Quat) - U x i‖ ≤ mesh N^2 * B := by
  obtain ⟨j,rfl|rfl⟩ := hv
  · exact hu x i j
  have hh := hu (x-axis j) i j
  rw [sub_add_cancel,sub_eq_add_neg x,norm_sub_rev] at hh
  exact hh

theorem Geometry.coord_slope (h : Geometry J) (hu : LinkSlope U B) :
    Slope (coord U) (J * B) := by
  intro v hv
  have hh : ‖shift v (coord U) - coord U‖ ≤ J * (mesh N * B) :=
    h.coord_diff (U := fun x => U (x+v)) (V := U)
      (fun x i => (signed_link hu hv x i).trans_eq (by ring))
  rw [D_shift,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg N)]
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N)).trans_eq ?_
  rw [mul_left_comm,← mul_assoc (N:ℝ),mesh,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)),one_mul]

omit [NeZero N] in
theorem inside_of_short (h : Radius C) (hu : ShortLinks U A) (ha : mesh N * A ≤ C) : Inside U :=
  fun x i => ((hu x i).trans ha).trans_lt
    (by linarith only [h.pos,h.margin] : C < Axial.Chart.width/8)

theorem divergence_eq (X : Data N) (x : Vertex N) :
    divergence X x = embed (fun c =>
      D (-axis 0) X (0,c) x + D (-axis 1) X (1,c) x) := by
  rw [divergence,omega,map_smul,map_smul,smul_smul]
  have hk : (N:ℝ)^2 * mesh N = (N:ℝ) := by
    rw [mesh,sq,mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)),mul_one]
  rw [hk,← map_smul]
  congr 1
  funext c
  simp [div,at_patch,dir,D_apply,mul_add]

theorem divergence_le (h : Slope X B) (x : Vertex N) : ‖divergence X x‖ ≤ 6*B := by
  rw [divergence_eq]
  refine (embed_norm _).trans ?_
  rw [show (6:ℝ)*B=3*(B+B) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (pi_norm_le_iff_of_nonneg (add_nonneg h.nonneg h.nonneg)).mpr fun c =>
    (norm_add_le ..).trans (add_le_add ((at_le ..).trans (h _ (step_neg 0)))
      ((at_le ..).trans (h _ (step_neg 1))))

end KS.SpatialFlow.Local
