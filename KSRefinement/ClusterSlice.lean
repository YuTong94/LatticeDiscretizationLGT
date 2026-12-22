import KSRefinement.ClusterGeometry

/-!
# Restriction to a fixed child location in each slot

Embedding a coarse input into a prescribed fine position inside each
coarse cell is a contraction for the diameter norm. The assigned root
may use a different child from every other slot.
-/

noncomputable section
namespace KS.Cluster
open Rooted Real
open Cover (Component Child)

variable {X Y I : Type} [Fintype I] {D : Distance X} {P : Distance Y}
  {μ ν A : ℝ}

structure Slice (D : Distance X) (P : Distance Y) (I : Type) where
  atSlot : I → X → Y
  injective : ∀ i, Function.Injective (atSlot i)
  dist : ∀ i j a b, D.d a b ≤ P.d (atSlot i a) (atSlot j b)

namespace Slice
variable (S : Slice D P I)

def push (x : I → X) : I → Y := fun i => S.atSlot i (x i)

omit [Fintype I] in
theorem push_injective : Function.Injective S.push :=
  fun _ _ h => funext fun i => S.injective i (congrFun h i)

theorem diameter (x : I → X) : D.diam x ≤ P.diam (S.push x) :=
  D.diam_le fun i j => (S.dist i j _ _).trans (P.le_diam (S.push x) i j)

theorem bound {f : Array Y I} (hf : Bound P ν f A) (hm : 0 ≤ μ) (he : μ ≤ ν) :
    Bound D μ (fun x => f (S.push x)) A := by
  refine ⟨hf.nonneg,fun i a => ?_⟩
  apply (hf.mass i (S.atSlot i a)).inject _ S.push_injective (D.pin_nonneg _ _ _ _)
  intro x
  by_cases h : x i = a
  · rw [Distance.pin,ite_eq_left h,Distance.pin,
      ite_eq_left (show S.push x i = S.atSlot i a from congrArg _ h)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact exp_le_exp.mpr (mul_le_mul he (Nat.cast_le.mpr (S.diameter x)) (Nat.cast_nonneg _)
      (hm.trans he))
  rw [Distance.pin,ite_eq_right h]
  exact P.pin_nonneg _ _ _ _ _

variable [Nonempty I]

def op (hm : 0 ≤ μ) (he : μ ≤ ν) : Kernel P ν I →L[ℝ] Kernel D μ I := by
  let L : Kernel P ν I →ₗ[ℝ] Kernel D μ I :=
    { toFun := fun f => Kernel.mk _ (S.bound f.bounded hm he)
      map_add' := fun _ _ => Kernel.ext fun _ => rfl
      map_smul' := fun _ _ => Kernel.ext fun _ => rfl }
  exact L.mkContinuous 1 fun f => (Kernel.norm_le (S.bound f.bounded hm he)).trans_eq
    (one_mul _).symm

theorem op_norm (hm : 0 ≤ μ) (he : μ ≤ ν) : ‖S.op hm he‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f =>
    (Kernel.norm_le (S.bound f.bounded hm he)).trans_eq (one_mul _).symm

end Slice

variable {s : ℕ}

def put (u : Child s) (i : Component) : Component :=
  ((SlabTime.site i.1.1 u,i.1.2),i.2)

def get (s : ℕ) (i : Component) : Component := ((Cover.cell s i.1.1,i.1.2),i.2)

theorem get_put (hs : 0 < s) (u : Child s) (i : Component) : get s (put u i) = i := by
  simp only [put,get,SlabTime.cell_site hs]

def childSlice (hs : 0 < s) (u : I → Child s) : Slice cover (blocks s) I where
  atSlot i := put (u i)
  injective i := Function.LeftInverse.injective (get_put hs (u i))
  dist i j a b := by
    change cover.d a b ≤ cover.d (get _ (put (u i) a)) (get _ (put (u j) b))
    rw [get_put hs,get_put hs]

def assigned {k : ℕ} (hs : 0 < s) (u : Slots k → Child s) (hm : 0 ≤ μ) (he : μ ≤ ν) :
    Kernel (blocks s) ν (Slots k) →L[ℝ] Coeff Component k :=
  (output cover origin hm k).comp ((childSlice hs u).op hm he)

theorem assigned_entry {k : ℕ} (hs : 0 < s) (u : Slots k → Child s) (hm : 0 ≤ μ)
    (he : μ ≤ ν) (f : Kernel (blocks s) ν (Slots k)) (x : Fin k → Component) :
    assigned hs u hm he f x = weight μ (radius Cover.radius) x *
      f.val ((childSlice hs u).push (rooted origin x)) := by
  rw [assigned,ContinuousLinearMap.comp_apply,output_entry,original_radius]
  rfl

theorem assigned_norm {k : ℕ} (hs : 0 < s) (u : Slots k → Child s) (hm : 0 ≤ μ)
    (he : μ ≤ ν) : ‖assigned hs u hm he‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (output_norm _ _ hm _)).trans ((childSlice hs u).op_norm hm he))

end KS.Cluster
