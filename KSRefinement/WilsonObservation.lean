import KSRefinement.WilsonPhysicalLoops

/-!
# Uniform bounds for the fixed list of observation times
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

structure Observes (p : Model N) (γ : List Rectangle) (K : ℝ) : Prop where
  controls : Controls K
  perimeter : 2 * FlowTransfer.total γ * (N:ℝ)⁻¹ ≤ K
  times : ∀ r ∈ γ, observation p r ∈ Icc (cutTime K) K

theorem time_threshold (p : Model N) (γ : List Rectangle) :
    ∃ B, ∀ K, B ≤ K → Scale K → ∀ r ∈ γ, observation p r ∈ Icc (cutTime K) K := by
  induction γ with
  | nil => exact ⟨1,by simp⟩
  | cons r γ ih =>
    obtain ⟨B,hB⟩ := ih
    let u := observation p r
    refine ⟨max B (max u u⁻¹),fun K h k s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl|hs
    · have he := (le_max_right ..).trans h
      exact ⟨k.cut_below.le.trans ((inv_anti₀ (inv_pos.mpr (observation_pos p _))
        ((le_max_right ..).trans he)).trans_eq (inv_inv _)),(le_max_left ..).trans he⟩
    exact hB K ((le_max_left ..).trans h) k _ hs

theorem observation_threshold (p : Model N) (γ : List Rectangle) :
    ∃ B, 1 ≤ B ∧ ∀ K, B ≤ K → Observes p γ K := by
  obtain ⟨C,hC,hc⟩ := controls_threshold
  obtain ⟨D,hd⟩ := time_threshold p γ
  refine ⟨max C (max D (2*FlowTransfer.total γ*(N:ℝ)⁻¹)),hC.trans (le_max_left ..),fun K h => ?_⟩
  have c := hc K ((le_max_left ..).trans h)
  have he := (le_max_right ..).trans h
  exact ⟨c,(le_max_right ..).trans he,hd K ((le_max_left ..).trans he) c.scale⟩

theorem insertion_trivial (p : Model N) (γ : List Rectangle) (U : Config (N*2^i))
    (V : Config (N*2^j)) : |p.insertion γ i U - p.insertion γ j V| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (abs_observable_le_one ..) (abs_observable_le_one ..)).trans_eq
    (by norm_num))

end KS.SpatialFlow.Local
