import KSRefinement.LocalCharge

/-!
# Comparing axial coordinates at neighboring roots, equation (F)

The rotation is implemented by putting the entire field into the
first root's tree gauge. The coordinates at the second root are
therefore automatically in the frame in which the linear circulation
is computed.
-/

noncomputable section
namespace KS.Axial
open Cover Real
open SlabTime (coordinates)

def fixed (x : Site) (U : Links) := gauge (treeFrame x U) U

def mismatch (x y : Site) (U : Links) (i : Fin 3) : Field :=
  tree (logs (fixed x U) i ∘ shift (x+y)) - coordinates (x+y) (fixed x U) i

def mismatchCost := 4 * logCost * 70^2

theorem mismatchCost_pos : 0 < mismatchCost := by
  have := logCost_pos
  unfold mismatchCost
  positivity

theorem logs_bounded (U : Links) (i : Fin 3) : Slab.boundedField (logs U i) := by
  refine ⟨coordCost*2,mul_nonneg coordCost_nonneg zero_le_two,fun b => ?_⟩
  exact (component_le _ _).trans (mul_le_mul_of_nonneg_left (gap_le _) coordCost_nonneg)

theorem mismatch_tempered (x y : Site) (U : Links) (i : Fin 3) :
    Tempered (mismatch x y U i) :=
  (tree_tempered (shifted_bounded (logs_bounded _ _) _)).sub
    (tempered_of_bounded (SlabTime.coordinates_bounded _ _ _))

variable {U : Links} {x y : Site} {δ μ : ℝ}

theorem flat_fixed (hy : y ∈ Block.near) {D : ℕ} (hf : FlatBox x (D+5) δ U) (hn : 0 ≤ δ) :
    NearLinks (fixed x U) (x+y) (D+1) (2*(↑(D+5):ℝ)*δ) := by
  intro w hw i
  refine hf.gauged hn _ ?_
  change size (x+y+w-x) ≤ D+5
  rw [add_assoc,add_sub_cancel_left]
  exact (size_add y w).trans (by have := Block.near_iff.mp hy; omega)

theorem mismatch_word (hy : y ∈ Block.near) (i : Fin 3) (e : Edge)
    (hf : FlatBox x (edgeRadius e+5) δ U) (hn : 0 ≤ δ) :
    |mismatch x y U i e| ≤ mismatchCost * (1+(edgeRadius e:ℝ))^4 * δ^2 := by
  let d := (edgeRadius e:ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h := (flat_fixed hy hf hn).error (by positivity) i (e := e) le_rfl
  push_cast at h
  have he : (6*(d+1)+1)*(2*(d+5)*δ) ≤ 70*(1+d)^2*δ := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hn
    nlinarith only [hd,sq_nonneg d]
  refine h.trans ?_
  have := logCost_pos
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2)
    (by positivity : 0 ≤ 4*logCost)).trans_eq ?_
  unfold mismatchCost d
  ring

theorem mismatch_local (h : Regular δ U) (hn : 0 ≤ δ) (hy : y ∈ Block.near)
    (i : Fin 3) (e : Edge) (x : Site) :
    |mismatch x y U i e| ≤ mismatchCost * (1+(edgeRadius e:ℝ))^4 * δ *
      √(2 * Grid.localCost (edgeRadius e+5) U x) := by
  let D := edgeRadius e
  let m := √(2 * Grid.localCost (D+5) U x)
  have hm : 0 ≤ m := sqrt_nonneg _
  have hf : FlatBox x (D+5) (min δ m) U := fun a ha j k =>
    le_min (h _ _ _) (Grid.local_flat _ _ _ a ha j k)
  refine (mismatch_word hy i e hf (le_min hn hm)).trans ?_
  rw [mul_assoc _ δ,sq (min _ _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (min_le_left _ _) (min_le_right _ _)
    (le_min hn hm) hn) (mul_nonneg mismatchCost_pos.le (by positivity))

end KS.Axial
