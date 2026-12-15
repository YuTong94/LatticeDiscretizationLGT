import KSRefinement.LevelInterpolation

/-!
# Spatial mass when a cell is refined

The projection forgets the time and link labels. Only the two
spatial dimensions enter the growth of the counting measure.
-/
noncomputable section
namespace KS.Reconstruction.Spatial
open Flat KS.Grid Cover Wilson Decay Finset Real Tile Tile.Box Tile.ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T M P s n i j l k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {μ r a b C D : ℝ}

def foot (z : Center N T) : Vertex N := (z.second,z.third)

def base (N s : ℕ) (x : ZMod M) : ZMod N := ((x.val/s:ℕ) : ZMod N)

def parent (N s : ℕ) (x : Vertex M) : Vertex N := (base N s x.1,base N s x.2)

def digit (N : ℕ) (hs : 0 < s) (x : ZMod M) : ZMod N × Fin s :=
  (base N s x,⟨x.val%s,Nat.mod_lt _ hs⟩)

omit [NeZero N] in
theorem digit_injective (hm : M = N*s) (hs : 0 < s) :
    Function.Injective (digit (M := M) N hs) := by
  have h (x : ZMod M) : (base N s x).val = x.val/s := by
    rw [base,ZMod.val_natCast,Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hs).mpr
      ((ZMod.val_lt x).trans_eq hm))]
  intro x y he
  have h₁ : (base N s x).val = (base N s y).val := congrArg (fun a => a.1.val) he
  have h₂ : x.val%s = y.val%s := congrArg (fun a => a.2.val) he
  rw [h,h] at h₁
  apply ZMod.val_injective
  exact (Nat.mod_add_div _ _).symm.trans (by rw [h₁,h₂,Nat.mod_add_div])

theorem sum_base (hm : M = N*s) (hs : 0 < s) {f : ZMod N → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑ i : ZMod M, f (base N s i)) ≤ s * ∑ j, f j := by
  have ht := sum_injection_le _ (digit_injective hm hs) (fun a => f a.1) (fun _ => hf _)
  rw [Fintype.sum_prod_type] at ht
  simpa only [digit,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] using ht

theorem sum_parent (hm : M = N*s) (hs : 0 < s)
    {f : Vertex N → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x : Vertex M, f (parent N s x)) ≤ (s:ℝ)^2 * ∑ y, f y := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sq,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_base hm hs (f := fun a => ∑ b, f (a,b)) fun a => sum_nonneg fun b _ => hf _)
    (Nat.cast_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun i _ =>
    sum_base hm hs (f := fun b => f (base N s i,b)) (fun _ => hf _)

omit [NeZero N] [NeZero T] [NeZero M] [NeZero P] in
theorem foot_parent (N T s : ℕ) (x : Point M P) :
    foot (parentAt N T s (site x)) = parent N s x.2 := by
  change (((((x.2.1.val:ℤ) / s : ℤ) : ZMod N)),(((x.2.2.val:ℤ) / s : ℤ) : ZMod N)) = _
  simp only [← Int.natCast_ediv,Int.cast_natCast]
  rfl

end KS.Reconstruction.Spatial
