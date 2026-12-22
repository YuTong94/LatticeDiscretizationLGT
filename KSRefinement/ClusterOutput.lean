import KSRefinement.ClusterNetwork

/-!
# Reading the output Taylor array with its original exponential weight

Keep a slot for the assigned root. Evaluating that slot at the origin
gives the weighted array of (3). The norm of this readout is at most one,
also for arbitrarily high fixed degree and for infinitely many locations.
-/

noncomputable section
namespace KS.Cluster
open Rooted Real

variable {X : Type} {k : ℕ} (D : Distance X) {μ : ℝ} (z : X)
abbrev Slots (k : ℕ) := Option (Fin k)

def rooted (z : X) (x : Fin k → X) : Slots k → X
  | none => z
  | some i => x i

theorem rooted_injective (k : ℕ) (z : X) :
    Function.Injective (rooted (k := k) z) :=
  fun _ _ h => funext fun i => congrFun h (some i)

def extent (z x : X) := D.d x z

theorem radius_le (x : Fin k → X) :
    radius (extent D z) x ≤ D.diam (rooted z x) :=
  Finset.sup_le fun i _ => D.le_diam (rooted z x) (some i) none

def read (μ : ℝ) (f : Array X (Slots k)) (x : Fin k → X) :=
  weight μ (radius (extent D z)) x * f (rooted z x)

theorem read_mass (hm : 0 ≤ μ) (f : Kernel D μ (Slots k)) :
    Mass (fun x => |read D z μ f.val x|) ‖f‖ := by
  apply (f.bounded.mass none z).inject _ (rooted_injective k z) (fun x => abs_nonneg _)
  intro x
  rw [read,abs_mul,abs_of_pos (weight_pos _ _ _),Distance.pin,ite_eq_left (show rooted z x none = z
    from rfl)]
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (radius_le D z x)) hm))
    (abs_nonneg _)

def coefficient (hm : 0 ≤ μ) (f : Kernel D μ (Slots k)) : Coeff X k :=
  ⟨read D z μ f.val,memℓp_gen (by simpa using (read_mass D z hm f).summable)⟩

def output (hm : 0 ≤ μ) (k : ℕ) : Kernel D μ (Slots k) →L[ℝ] Coeff X k := by
  let L : Kernel D μ (Slots k) →ₗ[ℝ] Coeff X k :=
    { toFun := coefficient D z hm
      map_add' := by
        intro f g
        ext x
        exact mul_add _ _ _
      map_smul' := by
        intro r f
        ext x
        exact mul_left_comm _ _ _ }
  exact L.mkContinuous 1 fun f => by
    rw [norm_array,one_mul]
    exact (read_mass D z hm f).bound

theorem output_entry (hm : 0 ≤ μ) (f : Kernel D μ (Slots k)) (x : Fin k → X) :
    output D z hm k f x = weight μ (radius (extent D z)) x * f.val (rooted z x) := rfl

theorem output_norm (hm : 0 ≤ μ) (k : ℕ) : ‖output D z hm k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [norm_array,one_mul]
  exact (read_mass D z hm f).bound

namespace Network
variable {V K : Type} [Fintype V] [Nonempty V] [Fintype K] [Nonempty K] {I : V → Type}
  [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)] (M : Network I K)
  {S : Block.Schedule} {d : Iteration.Degree 5}

/-- The connected part of a source is controlled in the coefficient
norm in which the diagonal product estimate is iterated. -/
theorem source (hm : 0 ≤ μ) (out : Slots k → K)
    (f : Block.Rule d (Factors D μ I))
    (h : ∀ v, Block.Local S (d := d) (fun i w => f i w v)) :
    ∃ g : Block.Rule d (Coeff X k), Block.Local S g ∧
      ∀ i w x, g i w x = weight μ (radius (extent D z)) x *
        contract out (M.product D μ Finset.univ (f i w)) (rooted z x) := by
  obtain ⟨q,hq,he⟩ := M.local_rule D hm out f h
  refine ⟨_,hq.map (output D z hm k),fun i w x => ?_⟩
  rw [output_entry,he]

end Network

def cellDistance {Y : Type} (loc : Y → Cover.Site) : Distance Y where
  d i j := Cover.size (loc i - loc j)
  self i := by
    rw [sub_self]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => by simp)
  symm i j := by rw [← Cover.size_neg,neg_sub]
  triangle i j k := by
    simpa only [sub_add_sub_cancel] using Cover.size_add (loc i - loc j) (loc j - loc k)

def cover := cellDistance (fun i : Cover.Component => i.1.1)
def origin : Cover.Component := ((0,0),0)

theorem original_radius : extent cover origin = Cover.radius := by
  funext i
  change Cover.size (i.1.1-0) = Cover.size i.1.1
  rw [sub_zero]

end KS.Cluster
