import KSRefinement.RepeatedSum

/-!
# Repetition maps for tree-fixed variations and for the constraint
-/
noncomputable section
namespace KS.Flat
open Torus Cube Cover Decay Finset
open Grid (Point Repeats site project project_site)
open scoped Matrix Classical

variable {N T k L N' T' : ℕ} [NeZero N] [NeZero T] [NeZero L] [NeZero N'] [NeZero T']

omit [NeZero L] in
theorem energy_multiple {I : Type} [Fintype I] (hn : N' = N*L) (ht : T' = T*L)
    {f : Site × I → ℝ} (hp : Periodic N T f) :
    energy N' T' f = (L:ℝ)^3 * energy N T f := by
  rw [energy,energy,Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Grid.cell_multiple hn ht (fun x => ∑ i, f (x,i)^2)
  intro x y he
  exact sum_congr rfl fun i _ => congrArg (· ^ 2) (hp x y he i)

def repeatFine (N T k L : ℕ) [NeZero N] [NeZero T] [NeZero L] :
    (Source N T k → ℝ) →L[ℝ] (Source (N*L) (T*L) k → ℝ) :=
  LinearMap.toContinuousLinearMap
    (⟨⟨fun x i => array x (site i.1.val.1,i.1.val.2) i.2,by
      intro x y
      funext i
      simp only [Pi.add_apply,array_add]⟩,by
      intro t x
      funext i
      simp only [Pi.smul_apply,array_smul,RingHom.id_apply]⟩ : (Source N T k → ℝ) →ₗ[ℝ] (Source (N*L) (T*L) k → ℝ))

def repeatCoarse (N T L : ℕ) [NeZero N] [NeZero T] [NeZero L] :
    (Target N T → ℝ) →L[ℝ] (Target (N*L) (T*L) → ℝ) :=
  LinearMap.toContinuousLinearMap
    (⟨⟨fun x i => feed x (site i.1.1,i.1.2) i.2,fun _ _ => rfl⟩,fun _ _ => rfl⟩ :
      (Target N T → ℝ) →ₗ[ℝ] (Target (N*L) (T*L) → ℝ))

theorem array_repeat (x : Source N T k → ℝ) :
    array (repeatFine N T k L x) = array x := by
  have hp : PeriodicCoords (N*L*2^k) (T*L*2^k) (array x) :=
    fun a b h => inflate_period _ a b (Grid.project_down (by rw [mul_right_comm N L]; exact dvd_mul_right ..)
      (by rw [mul_right_comm T L]; exact dvd_mul_right ..) h)
  have hz : TreeZero (2^k) (array x) :=
    inflate_tree (by positivity) (dvd_mul_left ..) (dvd_mul_left ..) _
  exact inflate_squeeze hp hz

theorem fine_mass_repeat (x : Source N T k → ℝ) :
    mass (repeatFine N T k L x) = (L:ℝ)^3 * mass x := by
  rw [mass_channels,mass_channels,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : extend (channel (repeatFine N T k L x) i) = extend (channel x i) := by
    funext e
    rw [← array_eq,array_repeat,array_eq]
  rw [← extend_mass,← extend_mass,he]
  exact energy_multiple (mul_right_comm N L (2^k)) (mul_right_comm T L (2^k)) (lift_periodic _)

theorem coarse_mass_repeat (x : Target N T → ℝ) :
    mass (repeatCoarse N T L x) = (L:ℝ)^3 * mass x := by
  rw [mass_channels,mass_channels,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← lift_mass (channel x i)]
  exact energy_multiple rfl rfl (lift_periodic (channel x i))

theorem hard_repeat {B : Axial.Links} (hb : Repeats N T B) (x : Source N T k → ℝ) :
    hard (N*L) (T*L) k B (repeatFine N T k L x) =
      repeatCoarse N T L (hard N T k B x) := by
  funext e
  rw [hard,array_repeat]
  have he := constraint_period (k := k) (Z := array x) hb (inflate_period _)
  exact congrFun (he _ _ (project_site (project N T (site e.1.1))).symm e.1.2) e.2

end KS.Flat
