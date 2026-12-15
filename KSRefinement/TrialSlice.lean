import KSRefinement.SliceIdentity

/-!
# Gaussian reduction of the exact trial slice

Write the input law on the fine periods in factored form. A change of
indices has no effect on the action. Tree variables are still integrated
with their Haar law.
-/
noncomputable section
namespace KS
open Wilson Grid Cube Torus Trial Block Real MeasureTheory Set
open scoped ENNReal NNReal Classical

set_option synthInstance.maxSize 1024

theorem Cube.treeWeight_pos {M P : ℕ} [NeZero M] [NeZero P] (s : ℕ)
    {V : SpaceTime M P → ℝ} (hc : Continuous V) (hv : ∀ U, 0 < V U) (u : FreeLinks M P s) :
    0 < treeWeight s V u := by
  let W (y : TreeLinks M P s) := V (restore (y,u))
  have he : Continuous W :=
    hc.comp ((cont_restore M P s).comp (continuous_id.prodMk continuous_const))
  have hp : Function.support W = univ := Set.eq_univ_of_forall fun _ => (hv _).ne'
  rw [treeWeight,integral_pos_iff_support_of_nonneg (f := W) (fun _ => (hv _).le)
    (he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),hp]
  simp

namespace Flat

variable {M P N T i j k : ℕ} [NeZero N] [NeZero T] {μ ρ t c : ℝ}

def trialFree (N T k : ℕ) [NeZero N] [NeZero T] (μ t : ℝ) (v : Jets) :=
  treeWeight (2^k) (fun U : SpaceTime (N*2^k) (T*2^k) => exp (-Trial.action μ t U v))

theorem action_align [NeZero M] [NeZero P] (hm : N = M) (hp : T = P)
    (μ t : ℝ) (v : Jets) (U : SpaceTime N T) :
    Trial.action μ t (align hm hp U) v = Trial.action μ t U v := by
  subst M P
  rfl

theorem aligned_trial (N T : ℕ) [NeZero N] [NeZero T] (hj : j ≤ i) (μ ρ : ℝ) (v : Jets) :
    (fun U : States N T i => exp (logDensity μ ρ i U v)) ∘
      align (side_factor N hj) (side_factor T hj) =
    (fun U => exp (-Trial.action μ (Tile.localCoupling N ρ i) U v)) := by
  ext U
  rw [Function.comp_apply,logDensity,action_align]
  rfl

theorem trial_positive (N T : ℕ) [NeZero N] [NeZero T] (hj : j ≤ i)
    (hm : 0 < μ) (ρ : ℝ) (v : Jets) :
    let V := trialFree (N*2^j) (T*2^j) (i-j) μ (Tile.localCoupling N ρ i) v
    Continuous V ∧ ∀ u, 0 < V u := by
  have h := (logDensity_continuous (N := N) (T := T) hm ρ i v).rexp.comp
    (continuous_align (side_factor N hj) (side_factor T hj))
  rw [aligned_trial N T hj μ ρ v] at h
  exact ⟨treeWeight_continuous _ h,treeWeight_pos _ h (fun _ => exp_pos _)⟩

def readB (U : SpaceTime N T) := (chart N T).read U

omit [NeZero N] [NeZero T] in
theorem readB_mem {U : SpaceTime N T} (hu : U ∈ Trial.support N T c) :
    readB U ∈ retainedOutput N T c := by
  simpa only [readB,retainedOutput,mem_preimage,(chart N T).pack_read] using hu

end Flat

namespace Tile
open Flat

theorem sliceMass_eq {i j : ℕ} (N T : ℕ) [NeZero N] [NeZero T] (μ ρ : ℝ) (hj : j ≤ i)
    (R : Radii (i-j)) (b c : ℝ) (v : Jets) (L : ℝ) (E : States N T j → ℝ)
    (U : States N T j) :
    sliceMass N T μ ρ hj R b c v L E U =
      let t := localCoupling N ρ i
      exp (E U/t-L) * (outputValue (i-j) R.r R.d (width N j c) t.toNNReal
        ((retainedFree (N*2^j) (T*2^j) (i-j) (width N i b)).indicator
          (trialFree (N*2^j) (T*2^j) (i-j) μ t v)) (readB U)).toReal := by
  rw [sliceMass,fiberReal,fiberDensity,aligned_trial N T hj]
  rfl

end Tile
end KS
