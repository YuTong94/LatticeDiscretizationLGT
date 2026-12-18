import KSRefinement.SpatialSquare
import KSRefinement.HeatTrotter
import KSRefinement.ElectricProduct

/-!
# Exchanging one spatial link between two replicas

The exchange preserves the two Haar measures jointly. Changing one
link affects at most two elementary spatial squares, including when
their base vertices coincide on the one-site lattice.
-/
noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Real MeasureTheory Function Filter Topology Finset
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {G a t s r : ℝ} {hG : 0 < G}

namespace Bond
variable (e : Link N)

def take (U V : Config N) : Config N := fun x i => if (x,i) = e then V x i else U x i

omit [NeZero N] in
@[simp] theorem same (U : Config N) : take e U U = U := by
  funext x i
  simp [take]

omit [NeZero N] in
@[simp] theorem undo (U V : Config N) : take e (take e U V) (take e V U) = U := by
  funext x i
  simp only [take]
  split <;> rfl

omit [NeZero N] in
theorem take_cont : Continuous (uncurry (take e)) := by
  refine continuous_pi fun x => continuous_pi fun i => ?_
  by_cases h : (x,i) = e
  · simp only [uncurry,take,ite_eq_left h]
    fun_prop
  simp only [uncurry,take,ite_eq_right h]
  fun_prop

def swap (p : Config N × Config N) := (take e p.1 p.2,take e p.2 p.1)

theorem exchange : MeasurePreserving (swap e)
    ((spatialHaar N).prod (spatialHaar N)) ((spatialHaar N).prod (spatialHaar N)) := by
  apply haar_preserving _ _ ((take_cont e).prodMk ((take_cont e).comp continuous_swap))
  · exact fun p => ⟨swap e p,by simp [swap,uncurry]⟩
  intro x y
  apply Prod.ext <;> funext z i <;>
    simp only [uncurry,comp_apply,Prod.fst_mul,Prod.snd_mul,Prod.fst_swap,Prod.snd_swap,
      take,Pi.mul_apply] <;> split <;> rfl

def across (e : Link N) := e.1 - Wilson.axis (1 - e.2)

omit [NeZero N] in
theorem square {x : Vertex N} (hx : x ≠ e.1) (hy : x ≠ across e) (U V : Config N) :
    Torus.square x (take e U V) = Torus.square x U := by
  have h₀ (i : Fin 2) : (x,i) ≠ e := fun he => hx (congrArg Prod.fst he)
  have h₁ : (x + Wilson.axis 0,1) ≠ e := by
    intro he
    apply hy
    rw [← he,across,sub_self,add_sub_cancel_right]
  have h₂ : (x + Wilson.axis 1,0) ≠ e := by
    intro he
    apply hy
    rw [← he,across,sub_zero,add_sub_cancel_right]
  simp only [Torus.square_eq,take,ite_eq_right (h₀ _),ite_eq_right h₁,ite_eq_right h₂]

theorem energy_delta (U V : Config N) :
    energy (take e U V) - energy U ≤ 4 := by
  change (∑ x, Axial.cost (Torus.square x (take e U V))) -
    (∑ x, Axial.cost (Torus.square x U)) ≤ _
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ x : Vertex N, ((if x = e.1 then (2:ℝ) else 0) +
        if x = across e then 2 else 0) := by
      refine sum_le_sum fun x _ => ?_
      have hb := sub_le_self (Axial.cost (Torus.square x (take e U V)))
        (Axial.cost_nonneg (Torus.square x U))
      have h := hb.trans (Axial.cost_le _)
      split_ifs with ha hb' hb' <;> first | linarith only [h] | rw [square e ha hb',sub_self,zero_add]
    _ = 4 := by rw [sum_add_distrib]; simp; norm_num

theorem damp_take (hg : 0 < G) (ht : 0 ≤ t) (a : ℝ) (U V : Config N) :
    Family.damp G a t U ≤ exp (t*(16/(G*a^2))) * Family.damp G a t (take e U V) := by
  rw [Family.damp,Family.damp,← exp_add,exp_le_exp,potential,potential]
  have h := mul_le_mul_of_nonneg_left (energy_delta e U V) (by positivity : 0 ≤ t*(4/(G*a^2)))
  rw [show (16:ℝ)/(G*a^2) = 4*(4/(G*a^2)) by ring]
  linarith only [h]

end Bond
end KS.Hamiltonian.Poly
