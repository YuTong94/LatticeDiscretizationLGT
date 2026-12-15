import KSRefinement.WilsonPhysicalComparison

/-!
# From the physical paths to all rectangles in the insertion
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube Set FlowTransfer
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N i j : ℕ} [NeZero N] {p : Model N} {γ : List Rectangle}
variable {K A L B E t δ : ℝ} {r : Rectangle}
variable {U : Config (N*2^i)} {V : Config (N*2^j)}

def observation (p : Model N) (r : Rectangle) := r.time / p.L^2

theorem observation_pos (p : Model N) (r : Rectangle) : 0 < observation p r :=
  div_pos r.positive (pow_pos p.length_pos _)

theorem at_observation (p : Model N) (r : Rectangle) (U : Config (N*2^i)) :
    physical p i U (observation p r) = p.flow i r.time U := by
  rw [physical,observation,mul_div_cancel₀ _ (pow_ne_zero _ p.length_pos.ne')]

theorem mesh_level (N j : ℕ) : mesh (N*2^j) = (N:ℝ)⁻¹ / 2^j := by
  rw [mesh,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_inv,div_eq_mul_inv]

theorem AlignedPaths.rectangle
    (h : AlignedPaths (physical p i U) (physical p j V) (2^(i-j)) (cutTime K) K E)
    (hi : j ≤ i) (he : 0 ≤ E) (ht : observation p r ∈ Icc (cutTime K) K) :
    Nonempty (Aligned (p.flow i) (p.flow j) U V r (N:ℝ)⁻¹ E) := by
  obtain ⟨g,s,hg⟩ := h
  let X := Wilson.gauge g (p.flow i r.time U)
  refine ⟨⟨X,block (N*2^j) (2^(i-j)) X,g,s (observation p r),exact_block X hi r,?_,?_⟩⟩
  · intro x l
    simp only [X,chord,sub_self,norm_zero]
    positivity
  · intro x l
    have hh := hg _ ht x l
    rw [at_observation,at_observation,mesh_level] at hh
    exact hh

theorem AlignedPaths.insertion
    (h : AlignedPaths (physical p i U) (physical p j V) (2^(i-j)) (cutTime K) K E)
    (hi : j ≤ i) (he : 0 ≤ E)
    (ht : ∀ r ∈ γ, observation p r ∈ Icc (cutTime K) K) :
    |p.insertion γ i U - p.insertion γ j V| ≤ 2 * FlowTransfer.total γ * (N:ℝ)⁻¹ * E :=
  observable_error γ fun _ hr => h.rectangle hi he (ht _ hr)

end KS.SpatialFlow.Local
