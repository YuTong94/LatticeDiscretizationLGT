import KSRefinement.EquilibriumAction
import KSRefinement.PeriodicVariations

/-!
# The multiplier functional under shifts and period enlargement
-/
noncomputable section
namespace KS.Flat
open Axial Block Cube Cover Decay Trial Finset Grid
open scoped Matrix Classical
set_option synthInstance.maxSize 1024

variable {N T k L : ℕ} [NeZero N] [NeZero T] [NeZero L] {S : Schedule}
  {B : Links} {p : Target N T → ℝ} {v : Site}

theorem free_slide (hb : Repeats N T B) (v : Site) (A : Interaction S) (m : ℕ)
    (x : Source N T k → ℝ) :
    freeEnergy A m 0 (Binary.translate v B) (slide N T k v x) = freeEnergy A m 0 B x := by
  let w := (2^k:ℕ) • v
  let U := background N T k B x
  have hu : Repeats (N*2^k) (T*2^k) U := realize_period (by positivity) hb (inflate_period _)
  have he : background N T k (Binary.translate v B) (slide N T k v x) = Binary.translate w U := by
    rw [background,array_slide,realize_move (by positivity)]
    rfl
  simp only [freeEnergy,Function.comp_apply,he,rootedTotal]
  refine Eq.trans ?_ (cell_shift (fun a => scaledRoot S.μ 0 (A.atRatio m) a U)
    (root_periodic hu _ _ _) w)
  refine sum_congr rfl fun a _ => ?_
  rw [add_comm (site a) w]
  simp only [scaledRoot,Axial.density,series,summand,iter,Axial.monomial,Axial.color,
    SlabTime.move_loop]

theorem hard_slide (hb : Repeats N T B) (hp : moveBy v (feed p) = feed p)
    (x : Source N T k → ℝ) :
    pairing p (hard N T k (Binary.translate v B) (slide N T k v x)) =
      pairing p (hard N T k B x) := by
  let Z := constraint k B (array x)
  have hz : PeriodicCoords N T Z := constraint_period hb (inflate_period _)
  simp only [pairing_apply,dotProduct,hard,array_slide,constraint_move,moveBy,shift_apply]
  rw [Fintype.sum_prod_type,sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft (project N T v))
    (fun a : Point N T => ∑ i : Fin 3, Z (site a,i) j * p ((a,i),j)))
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  have he : project N T (v+site a) = project N T (site (project N T v + a)) := by
    rw [project_add,project_site,project_site]
  have ht := congrFun (congrFun hp (site a,i)) j
  simp only [moveBy,shift_apply,feed,project_add,project_site] at ht
  exact congrArg₂ (· * ·) (congrFun (hz _ _ he i) j) ht.symm

theorem lagrange_slide (hb : Repeats N T B) (hv : Binary.translate v B = B)
    (hp : moveBy v (feed p) = feed p) (A : Interaction S) (m : ℕ) :
    lagrange (k := k) A m B p ∘ slide N T k v = lagrange A m B p := by
  funext x
  have hf := free_slide hb v A m x
  have hc := hard_slide hb hp x
  rw [hv] at hf hc
  simp only [lagrange,Function.comp_apply,Pi.sub_apply,hf,hc]

theorem lagrange_repeat (hb : Repeats N T B) (A : Interaction S) (m : ℕ) (p : Target N T → ℝ) :
    lagrange A m B (repeatCoarse N T L p) ∘ repeatFine N T k L =
      (L:ℝ)^3 • lagrange A m B p := by
  funext x
  have hf := congrFun (free_repeat (L := L) hb A m 0 (k := k)) x
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul] at hf
  simp only [lagrange,Function.comp_apply,Pi.sub_apply,hf,hard_repeat hb,pairing_apply,
    map_pair _ _ (coarse_mass_repeat (L := L)),Pi.smul_apply,smul_eq_mul,mul_sub]

end KS.Flat
