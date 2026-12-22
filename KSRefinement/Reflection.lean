import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The finite chessboard argument in Section 6.1

A labeling assigns one member of a finite family of test functions to each
oriented tile. Its value is the expectation of their product. The analytic
input is reflection Schwarz. The geometric input is that a nonconstant
labeling admits a cut that decreases the average disagreement count.

Both inputs are specified by `ReflectionStep`. The proof handles zero
disseminated values and makes no assumption that the tile count is a power
of two. The nonnegative test functions and their probability space enter
only through the values and the reflection inequality.
-/

namespace KS.Reflection

open Finset
open scoped Topology

variable {I A : Type*}

/-- A pair of copies of the two halves of a labeling. At each tile the two
labels are the original label and its reflected partner, in either order. -/
def Copies (v l r : I → A) : Prop :=
  ∃ σ : Equiv.Perm I, ∀ i,
    (l i = v i ∧ r i = v (σ i)) ∨ (l i = v (σ i) ∧ r i = v i)

/-- The reflection Schwarz bound and strict decrease of average disagreements
for at least one cut of each nonconstant labeling. -/
def ReflectionStep (F : (I → A) → ℝ) (D : (I → A) → ℕ) : Prop :=
  ∀ v, (¬ ∃ a : A, v = fun _ => a) →
    ∃ l r, Copies v l r ∧ F v ^ 2 ≤ F l * F r ∧ D l + D r < 2 * D v

/-- Normalizing factors cancel under copying because reflection permutes tiles. -/
theorem Copies.product [Fintype I] {v l r : I → A} (h : Copies v l r)
    (w : A → ℝ) :
    (∏ i, w (l i)) * (∏ i, w (r i)) = (∏ i, w (v i)) ^ 2 := by
  obtain ⟨σ, hσ⟩ := h
  rw [← prod_mul_distrib]
  calc
    _ = ∏ i, w (v i) * w (v (σ i)) := by
      refine prod_congr rfl ?_
      intro i _
      rcases hσ i with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · rw [hl, hr]
      · rw [hl, hr, mul_comm]
    _ = _ := by
      rw [prod_mul_distrib, Equiv.prod_comp σ (fun i => w (v i)), sq]

private theorem is_max {a b z : ℝ} (ha : 0 ≤ a) (haz : a ≤ z)
    (hbz : b ≤ z) (hs : z ^ 2 ≤ a * b) : a = z := by
  apply le_antisymm haz
  by_contra! h
  have hl := mul_lt_mul_of_pos_right h (ha.trans_lt h)
  rw [sq] at hs
  exact (not_le_of_gt hl) (hs.trans (mul_le_mul_of_nonneg_left hbz ha))

/-- Maximize the value, then minimize disagreements among the maximizers.
Both reflected copies of a maximizer must also maximize the value. -/
theorem maximum_principle [Fintype I] [Fintype A]
    (G : (I → A) → ℝ) (D : (I → A) → ℕ)
    (hn : ∀ v, 0 ≤ G v) (hs : ReflectionStep G D)
    (hc : ∀ a : A, G (fun _ => a) ≤ 1) (v : I → A) : G v ≤ 1 := by
  classical
  obtain ⟨m, _, hm⟩ := univ.exists_max_image G ⟨v, mem_univ _⟩
  let S := univ.filter fun w => G w = G m
  have hS : S.Nonempty := ⟨m, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  obtain ⟨t, ht, hd⟩ := S.exists_min_image D hS
  have htm : G t = G m := (mem_filter.mp ht).2
  have hmax (w : I → A) : G w ≤ G t := by rw [htm]; exact hm w (mem_univ _)
  by_cases h : ∃ a : A, t = fun _ => a
  · obtain ⟨a, ha⟩ := h
    exact (hmax v).trans (by rw [ha]; exact hc a)
  obtain ⟨l, r, _, hineq, hdec⟩ := hs t h
  have hl := is_max (hn l) (hmax l) (hmax r) hineq
  rw [mul_comm] at hineq
  have hr := is_max (hn r) (hmax r) (hmax l) hineq
  have hdl := hd l (mem_filter.mpr ⟨mem_univ _, hl.trans htm⟩)
  have hdr := hd r (mem_filter.mpr ⟨mem_univ _, hr.trans htm⟩)
  omega

/-- Use any strictly positive upper bounds for the constant-label values.
Raising the numerator to the number of tiles avoids fractional powers. -/
theorem weighted [Fintype I] [Fintype A]
    (F : (I → A) → ℝ) (D : (I → A) → ℕ)
    (hn : ∀ v, 0 ≤ F v) (hs : ReflectionStep F D)
    (w : A → ℝ) (hw : ∀ a, 0 < w a) (hc : ∀ a, F (fun _ => a) ≤ w a)
    (v : I → A) : F v ^ Fintype.card I ≤ ∏ i, w (v i) := by
  let W := fun t : I → A => ∏ i, w (t i)
  let G := fun t : I → A => F t ^ Fintype.card I / W t
  have hW (t : I → A) : 0 < W t := prod_pos fun _ _ => hw _
  have hG (t : I → A) : 0 ≤ G t := div_nonneg (pow_nonneg (hn _) _) (hW _).le
  have hconst (a : A) : G (fun _ => a) ≤ 1 := by
    apply (div_le_one (hW _)).mpr
    simp only [W, prod_const, card_univ]
    exact pow_le_pow_left₀ (hn _) (hc a) _
  have hstep : ReflectionStep G D := by
    intro t ht
    obtain ⟨l, r, hcopy, hineq, hdec⟩ := hs t ht
    refine ⟨l, r, hcopy, ?_, hdec⟩
    have hprod : W l * W r = W t ^ 2 := hcopy.product w
    unfold G
    rw [div_pow, div_mul_div_comm, hprod, ← mul_pow, ← pow_mul,
      Nat.mul_comm (Fintype.card I), pow_mul]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hineq _) (sq_nonneg _)
  exact (div_le_one (hW v)).mp (maximum_principle G D hG hstep hconst v)

/-- The powered chessboard inequality. Vanishing constant-label expectations
are allowed. Only the scalar weights are regularized, leaving `F` unchanged. -/
theorem chessboard_pow [Fintype I] [Fintype A]
    (F : (I → A) → ℝ) (D : (I → A) → ℕ)
    (hn : ∀ v, 0 ≤ F v) (hs : ReflectionStep F D)
    (v : I → A) : F v ^ Fintype.card I ≤ ∏ i, F (fun _ => v i) := by
  let P := fun e : ℝ => ∏ i, (F (fun _ => v i) + e)
  have hP : Continuous P :=
    continuous_finsetProd univ fun _ _ => continuous_const.add continuous_id
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hlim : Filter.Tendsto P (𝓝[>] 0) (𝓝 (P 0)) := hP.continuousWithinAt
  have hbound : F v ^ Fintype.card I ≤ P 0 := by
    apply ge_of_tendsto hlim
    refine hp.mono ?_
    intro e he
    exact weighted F D hn hs (fun a => F (fun _ => a) + e)
      (fun a => add_pos_of_nonneg_of_pos (hn _) he)
      (fun a => le_add_of_nonneg_right he.le) v
  simpa only [P, add_zero] using hbound

/-- The chessboard inequality in its usual root form. -/
theorem chessboard [Fintype I] [Nonempty I] [Fintype A]
    (F : (I → A) → ℝ) (D : (I → A) → ℕ)
    (hn : ∀ v, 0 ≤ F v) (hs : ReflectionStep F D)
    (v : I → A) :
    F v ≤ ∏ i, F (fun _ => v i) ^ ((Fintype.card I : ℝ)⁻¹) := by
  have hI : Fintype.card I ≠ 0 := Fintype.card_ne_zero
  apply le_of_pow_le_pow_left₀ hI (prod_nonneg fun _ _ => Real.rpow_nonneg (hn _) _)
  rw [← prod_pow]
  simp_rw [Real.rpow_inv_natCast_pow (hn _) hI]
  exact chessboard_pow F D hn hs v

/-- The special case of one exceptional supercell in (R3). -/
theorem one_exception [Fintype I] [DecidableEq I] [Fintype A]
    (F : (I → A) → ℝ) (D : (I → A) → ℕ)
    (hn : ∀ v, 0 ≤ F v) (hs : ReflectionStep F D)
    (i₀ : I) (a b : A) :
    F (fun i => if i = i₀ then a else b) ^ Fintype.card I ≤
      F (fun _ => b) ^ (Fintype.card I - 1) * F (fun _ => a) := by
  refine (chessboard_pow F D hn hs (fun i => if i = i₀ then a else b)).trans_eq ?_
  rw [← prod_erase_mul univ _ (mem_univ i₀)]
  simp only [ite_true]
  congr 1
  rw [← card_univ, ← card_erase_of_mem (mem_univ i₀)]
  apply prod_eq_pow_card
  intro i hi
  rw [ite_eq_right (mem_erase.mp hi).1]

/-- Disseminating any selected subset of tiles gives one factor of `u` per
selected tile when the other label represents the constant function one. -/
theorem selected_tiles [Fintype I] [Nonempty I] [DecidableEq I] [Fintype A]
    (F : (I → A) → ℝ) (D : (I → A) → ℕ)
    (hn : ∀ v, 0 ≤ F v) (hs : ReflectionStep F D)
    (s : Finset I) (a b : A) {u : ℝ} (hu : 0 ≤ u)
    (ha : F (fun _ => a) ≤ u ^ Fintype.card I) (hb : F (fun _ => b) = 1) :
    F (fun i => if i ∈ s then a else b) ≤ u ^ s.card := by
  apply le_of_pow_le_pow_left₀ (show Fintype.card I ≠ 0 from Fintype.card_ne_zero) (pow_nonneg hu s.card)
  refine (chessboard_pow F D hn hs (fun i => if i ∈ s then a else b)).trans ?_
  have he : (∏ i, F (fun _ => if i ∈ s then a else b)) =
      F (fun _ => a) ^ s.card := by
    calc
      _ = ∏ i, if i ∈ s then F (fun _ => a) else 1 := by
        refine prod_congr rfl ?_
        intro i _
        by_cases h : i ∈ s <;> simp [h, hb]
      _ = _ := by rw [← prod_filter]; simp
  rw [he, ← pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (hn _) ha _

/-- Power bound in the precise form used by the exponent calculation in (R3).
The original event may be a subset of the one-exception event. -/
theorem mixed_power [Fintype I] [DecidableEq I] [Fintype A]
    (F : (I → A) → ℝ) (D : (I → A) → ℕ)
    (hn : ∀ v, 0 ≤ F v) (hs : ReflectionStep F D)
    (i₀ : I) (a b : A) {u v p : ℝ} (hp : 0 ≤ p)
    (hsub : p ≤ F (fun i => if i = i₀ then a else b))
    (ha : F (fun _ => a) ≤ v ^ Fintype.card I)
    (hb : F (fun _ => b) ≤ u ^ (8 * Fintype.card I)) :
    p ^ Fintype.card I ≤
      (u ^ (8 * Fintype.card I)) ^ (Fintype.card I - 1) * v ^ Fintype.card I := by
  refine (pow_le_pow_left₀ hp hsub _).trans ((one_exception F D hn hs i₀ a b).trans ?_)
  exact mul_le_mul (pow_le_pow_left₀ (hn _) hb _) ha (hn _)
    (pow_nonneg ((hn _).trans hb) _)

end KS.Reflection
