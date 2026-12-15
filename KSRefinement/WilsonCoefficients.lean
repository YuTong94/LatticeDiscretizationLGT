import KSRefinement.WilsonPatchSpin

/-!
# The quadratic Wilson coefficient has no equal-color inputs
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable (a b : Arm) (i : Fin 2) (o : Component) (p : Patch)
open Axial
variable (g : SU2) (d : Fin 3)
open Smooth

def hessian (o : Component) := fderiv ℝ (fderiv ℝ (law o)) 0

def coeff (o : Component) (u v : Slot) := (2:ℝ)⁻¹ * hessian o (Flat.unit u) (Flat.unit v)

theorem spin_single (s : Slot) :
    spin (halfSpin d) (Flat.unit s) =
      if s.2 = d then Flat.unit s else -Flat.unit s := by
  funext r
  have hh := Tile.ShellChart.halfSpin_action d r.2 (atLink r.1.1 r.1.2.1 r.1.2.2 (Flat.unit s))
  change spin (halfSpin d) (Flat.unit s) r = Reconstruction.halfTurn d r.2 (Flat.unit s r) at hh
  rw [hh]
  by_cases h : r = s
  · subst r
    unfold Reconstruction.halfTurn
    split <;> rfl
  split <;> simp [Flat.unit,Reconstruction.halfTurn,Pi.single_eq_of_ne h]

theorem hessian_spin (q : Patch) (hd : o.2 ≠ d) :
    hessian o (spin (halfSpin d) p) (spin (halfSpin d) q) = -hessian o p q := by
  let L := spin (halfSpin d)
  let P := ContinuousLinearMap.id ℝ ℝ
  let I := ContinuousLinearMap.id ℝ Patch
  have he : P ∘ law o ∘ L = (⇑(-P)) ∘ law o ∘ I := funext fun v => law_half o v d hd
  have hf : ContDiffAt ℝ 2 (law o) 0 := (law_smooth 2 o).contDiffAt
  have hh := second_natural hf L P p q
  rw [he,second_natural hf] at hh
  exact hh.symm

theorem coeff_zero {u v : Slot} (h : u.2 = v.2) : coeff o u v = 0 := by
  obtain ⟨d,hd⟩ := exists_ne o.2
  have hh := hessian_spin o (Flat.unit u) d (Flat.unit v) hd.symm
  rw [spin_single,spin_single,h] at hh
  unfold coeff
  split at hh
  · linarith only [hh]
  simp only [map_neg,ContinuousLinearMap.neg_apply,neg_neg] at hh
  linarith only [hh]

theorem expand (p : Patch) : p = ∑ s : Slot, p s • Flat.unit s := by
  funext s
  simp [Flat.unit,Pi.single_apply]

private theorem sum_aux {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) (x y : ι → ℝ) :
    (2:ℝ)⁻¹ * B x y = ∑ u, ∑ v, (2:ℝ)⁻¹ * B (Flat.unit u) (Flat.unit v) * (x u * y v) := by
  have hh (a : ι → ℝ) : a = ∑ s : ι, a s • Flat.unit s := by
    funext s
    simp [Flat.unit,Pi.single_apply]
  conv_lhs => rw [hh x,hh y]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem coefficient_sum :
    secondTerm (law o) p = ∑ u : Slot, ∑ v : Slot, coeff o u v * (p u * p v) := by
  exact sum_aux (hessian o) p p

end KS.SpatialFlow.Local
