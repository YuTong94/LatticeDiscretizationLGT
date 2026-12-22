import KSRefinement.WilsonObservation

/-!
# Uniform transfer from the two heat tests to thermal insertions
-/
noncomputable section
namespace KS.SpatialFlow.Local
attribute [local irreducible] cutTime
open Wilson WilsonHeat SpatialHeat Cube Set FlowTransfer
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N i j : ℕ} [NeZero N] {p : Model N} {γ : List Rectangle}
variable {K A L B E t δ : ℝ} {r : Rectangle}
variable {U : Config (N*2^i)} {V : Config (N*2^j)}
variable {f : Data (N*2^i)} {g : Data (N*2^j)}

theorem insertion_bound (o : Observes p γ K) (hi : j ≤ i)
    (h : PairData (stencil _) (stencil _) (2^(i-j)) f g L) (hl : L ≤ K)
    (hm : mesh (N*2^j)^(1/10:ℝ) * K^12001 ≤ 1) :
    |p.insertion γ i (links f) - p.insertion γ j (links g)| ≤
      K^6001 * amplified K K (mesh (N*2^j)^(1/10:ℝ)) := by
  have k := o.controls.scale
  have hp := k.pos
  have ht := k.cut_short.unit.trans_lt (by linarith only [k.large] : 1 < K)
  let E := amplified K K (mesh (N*2^j)^(1/10:ℝ))
  change _ ≤ K^6001 * E
  by_cases he : E ≤ 1
  · have hh := compare_physical h o.controls hl hm ht le_rfl
      (physical_motion p (links f)) (physical_zero p _) (physical_motion p (links g))
      (physical_zero p _) he
    have hn : 0 ≤ late K * E := by
      have := mesh_pos (N*2^j)
      unfold E amplified late growth startError
      positivity
    refine (hh.insertion hi hn o.times).trans
      ((mul_le_mul_of_nonneg_right o.perimeter hn).trans_eq ?_)
    rw [← mul_assoc,late,← pow_succ']
  have hk := ((k.constant 2).raise (m := 6001) (by decide)).le
  exact (insertion_trivial ..).trans (hk.trans
    (le_mul_of_one_le_right (pow_nonneg hp.le _) (le_of_not_ge he)))

theorem growth_absorb (k : Scale K) :
    K^6081 * growth (late K) (cutTime K) K ≤ Real.exp (K^1000000) := by
  have ht := k.cut_short.unit.trans k.one
  have d := k.base.below (sub_nonneg.mpr ht) (sub_le_self _ k.cut_pos.le)
  have q := (k.constant 8).mul ((d.mul ((k.power 6000).pow 12)).add (k.constant 1))
  have he := ((k.power 6081).add q).raise (m := 1000000) (by decide)
  have hh : K^6081 ≤ Real.exp (K^6081) := by linarith only [Real.add_one_le_exp (K^6081)]
  rw [growth]
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  exact he.le

theorem amplified_absorb (k : Scale K) (hd : 0 < δ) :
    K^6001 * amplified K K δ ≤ Real.exp (K^1000000) * δ^(17/100:ℝ) := by
  unfold amplified startError
  have hh := growth_absorb k
  rw [show 6081 = 6001 + (80:ℕ) by rfl,pow_add] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ δ^(17/100:ℝ)))
  exact le_of_eq (by simp only [mul_assoc]; rw [mul_left_comm (growth _ _ _)])

end KS.SpatialFlow.Local
