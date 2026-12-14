import KSRefinement.DyadicGauge

/-!
# Comparing the coarse and fine Euler equations

Write each Hessian entry as two products per incident face. The extra
longitudinal box on the coarse input costs one first difference.
-/

noncomputable section
namespace KS.Dyadic
open Fiber Grouping Finset Real
open scoped ComplexConjugate

variable {N : ℕ} {c : ℝ}

def symbol (c : ℝ) (θ : Momentum) (m : Alias N) (i j k : Dir) :=
  (Slab.faceWeight c θ (m,i,j):ℂ) * (conj (q θ m j) * q θ m k)

theorem hessian_apply (c : ℝ) (θ : Momentum) (x : Links N) (m : Alias N) (i : Dir) :
    Slab.hessian N c θ x (m,i) = ∑ j,
      (symbol c θ m i j j * x (m,i) - symbol c θ m i j i * x (m,j)) := by
  have hr : ((√2:ℝ):ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hn : ((√2:ℝ):ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  simp only [Slab.hessian,weighted,fromFaces,ContinuousLinearMap.comp_apply,reverse_apply,
    faceMap_apply,rotate_apply,symbol]
  apply sum_congr rfl
  intro j _
  have hw : Slab.faceWeight c θ (m,j,i) = Slab.faceWeight c θ (m,i,j) := by
    simp only [Slab.faceWeight,or_comm]
  rw [hw]
  field_simp
  rw [← sq,hr]
  ring

theorem face_bound (hc : 0 < c) (θ : Momentum) (m : Alias N) (i j : Dir) :
    ‖(Slab.faceWeight c θ (m,i,j):ℂ)‖ ≤ Slab.upper c := by
  have hw := Slab.face_bounds hc θ (m,i,j)
  rw [Complex.norm_of_nonneg ((Slab.lower_pos hc).le.trans hw.1)]
  exact hw.2

theorem upper_pos (hc : 0 < c) : 0 < Slab.upper c :=
  zero_lt_one.trans_le (Slab.quadratic 1 hc 0).large

def discrepancy (c : ℝ) := 3 * Slab.upper c + 2 * Slab.consistency c

theorem discrepancy_pos (hc : 0 < c) : 0 < discrepancy c := by
  have := upper_pos hc
  have := Slab.consistency_pos hc
  unfold discrepancy
  positivity

variable (θ : Momentum) (m : Alias N) (l : Alias 2)

theorem box_q_error (hN : 0 < N) (k a : Dir) :
    N * ‖q θ m k * box θ m l a - q θ (join m l) k‖ ≤ 2 * bump θ (join m l)^2 := by
  have h := product_error ((q_le θ m k).trans (coarse_le θ m l hN)) (q_error θ m l hN k)
    (box_error θ m l hN a) (norm_one (α := ℂ)).le
  rw [mul_one] at h
  exact h.trans_eq (by ring)

theorem second_error (hN : 0 < N) (j k a : Dir) :
    N * ‖conj (q θ m j) * (q θ m k * box θ m l a) -
      conj (q θ (join m l) j) * q θ (join m l) k‖ ≤ 3 * bump θ (join m l)^3 := by
  have ha := (Complex.norm_conj _).le.trans ((q_le θ m j).trans (coarse_le θ m l hN))
  have hd : N * ‖conj (q θ m j) - conj (q θ (join m l) j)‖ ≤ bump θ (join m l)^2 := by
    rw [← map_sub,Complex.norm_conj]
    exact q_error _ _ _ hN j
  exact (product_error ha hd (box_q_error θ m l hN k a) (q_le _ _ _)).trans_eq (by ring)

theorem symbol_error (hc : 0 < c) (hN : 0 < N) (i j k a : Dir) :
    N * ‖symbol c θ m i j k * box θ m l a - symbol c θ (join m l) i j k‖ ≤
      discrepancy c * bump θ (join m l)^3 := by
  have hd : N * ‖(Slab.faceWeight c θ (m,i,j):ℂ) -
      (Slab.faceWeight c θ (join m l,i,j):ℂ)‖ ≤
      2 * Slab.consistency c * bump θ (join m l) := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact weight_error _ _ _ hc hN _ _
  have hb : ‖conj (q θ (join m l) j) * q θ (join m l) k‖ ≤ bump θ (join m l)^2 := by
    rw [norm_mul,Complex.norm_conj,sq]
    exact mul_le_mul (q_le _ _ _) (q_le _ _ _) (norm_nonneg _) (bump_pos _ _).le
  rw [symbol,symbol,mul_assoc,mul_assoc]
  exact (product_error (face_bound hc θ m i j) hd (second_error θ m l hN j k a) hb).trans_eq
    (by rw [discrepancy]; ring)

theorem symbol_residual (hc : 0 < c) (hN : 0 < N) (Y : Links (2*N)) (i j k a : Dir) :
    N * ‖symbol c θ m i j k * (link θ m l a * Y (join m l,a)) -
      (vertex θ m l:ℂ) * (symbol c θ (join m l) i j k * Y (join m l,a))‖ ≤
    discrepancy c * bump θ m * term θ Y m l := by
  rw [show link θ m l a = (vertex θ m l:ℂ) * box θ m l a from rfl,
    show ∀ u v x y z : ℂ, u * (v * x * z) - v * (y * z) = v * ((u*x-y)*z)
      from fun _ _ _ _ _ => by ring]
  rw [norm_mul,Complex.norm_of_nonneg (vertex_nonneg _ _ _),norm_mul,mul_left_comm,← mul_assoc (N:ℝ)]
  have hv := vertex_nonneg θ m l
  have hu := discrepancy_pos hc
  have hb := bump_pos θ (join m l)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (symbol_error θ m l hc hN i j k a) (Strip.entry Y _ _)
      (norm_nonneg _) (by positivity)) hv).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (fine_le θ m l hN) hu.le) (term_nonneg _ _ _ _))
  rw [term]
  exact le_of_eq (by ring)

end KS.Dyadic
