import KSRefinement.ChartRoots
import KSRefinement.GroupedTrace

/-!
# The grouped site formula (13)

In the coefficient of incoming variance to power j, all nonempty
contractions use only lower orders. At power zero the source is the
logarithm of the change of variables. The rescaled roots do not depend
on the absolute value of the mesh coupling.
-/
noncomputable section
namespace KS.Tile
open Flat Axial Trial Block Grid Cube Decay Finset Real Filter Topology
open scoped Classical Matrix

set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {k N T m i j : ℕ}
  [NeZero N] [NeZero T] {U : SpaceTime N T} {ρ C t u : ℝ}

namespace ShellChart
variable (Q : ShellChart A k)

def fluctuation (m : ℕ) (U : SpaceTime N T) (d : ℕ) :=
  if d = 0 then Q.jacobianRoot m U else
    Shell.loopSource (pairRoot N T k) (Q.tilt m U) d

def outputRoot (m : ℕ) (U : SpaceTime N T) (z : Point N T) : ℕ → ℝ
  | 0 => (2:ℝ)^k * Q.classicalRoot m U z
  | d+1 => ((2:ℝ)^k)⁻¹ ^ d * (Q.inheritedRoot m U d z + Q.fluctuation m U d z)

theorem coeffs_sum (hu : Q.near U) (hr : PencilRegular (gramMatrix k U))
    (hf : Q.bounded m U C) (d : ℕ) (hd : d ≤ 4) :
    Q.coeffs m U d = ∑ z, (Q.inheritedRoot m U d z + Q.fluctuation m U d z) := by
  rw [coeffs,Shell.Perturbation.triangular hf (pairRoot N T k) d hd,
    Q.tilt_origin hu,sum_add_distrib]
  by_cases h : d = 0
  · subst d
    simp only [fluctuation,if_true,Shell.loopSource_zero,sum_const_zero,add_zero,
      Q.jacobian_sum hu hr]
    exact add_comm ..
  simp only [fluctuation,if_neg h,zero_add]

theorem root_formula (hu : Q.near U) (hr : PencilRegular (gramMatrix k U))
    (hf : Q.bounded m U C) (hs : u/t = (2:ℝ)^k) (d : ℕ) (hd : d ∈ range 6) :
    Shell.rescaleEnergy t u (Q.minimum m U) (Q.coeffs m U) d = ∑ z, Q.outputRoot m U z d := by
  cases d with
  | zero => simp only [Shell.rescaleEnergy,hs,Q.minimum_sum hu,mul_sum,outputRoot]
  | succ d =>
    have he : t/u = ((2:ℝ)^k)⁻¹ := by rw [← hs,inv_div]
    have hl : d ≤ 4 := by rw [mem_range] at hd; omega
    simp only [Shell.rescaleEnergy,he,Q.coeffs_sum hu hr hf d hl,mul_sum,outputRoot]

theorem uniform_formula (hA : A.Regular) (hR : Q.R.Adequate) :
    ∃ s : ℝ, 0 < s ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Axial.Regular s (lift U) → ∀ t u : ℝ, u/t = (2:ℝ)^k → ∀ d ∈ range 6,
      Shell.rescaleEnergy t u (Q.minimum m U) (Q.coeffs m U) d = ∑ z, Q.outputRoot m U z d := by
  obtain ⟨a,C,ha,_,hf⟩ := Q.uniform_perturbation hA hR
  obtain ⟨b,θ,M,D,hb,_,_,_,hg⟩ := gram_log_bounds k Q.R.positive.2.2
  refine ⟨min a (min b (Q.P.σ/2)),lt_min ha (lt_min hb (half_pos Q.P.small)),?_⟩
  intro N T _ _ m U hu t u hs d hd
  have hn : Q.near U := hu.weaken ((min_le_right ..).trans (min_le_right ..))
  have hr : Axial.Regular b (coarseField (readB U)) := by
    rw [readB,coarseField,(Torus.chart _ _).pack_read]
    exact hu.weaken ((min_le_right ..).trans (min_le_left ..))
  letI := targetMetric N T
  have hh := Q.R.valid.chart N T _ (Q.field_regular hn)
  exact Q.root_formula hn (hg N T _ hr hh).regular
    (hf N T m U (hu.weaken (min_le_left ..))) hs d hd

end ShellChart

theorem localCoupling_ratio (N : ℕ) [NeZero N] (hr : 0 < ρ) (hij : j ≤ i) :
    localCoupling N ρ j / localCoupling N ρ i = (2:ℝ)^(i-j) := by
  have he : exp (level N i) = exp (level N j) * 2^(i-j) := by
    rw [mesh,mesh]
    push_cast
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hij]
  rw [localCoupling,localCoupling,he]
  field_simp
  ring

theorem physical_formula (N : ℕ) [NeZero N] (A : Interaction S) (hA : A.Regular)
    {c : ℝ} (hc : 0 < c) (hr : 0 < ρ) :
    ∃ n : ℕ, ∀ j ≥ n, ∀ i ≥ j, i ≤ j+S.k → ∀ T, ∀ [NeZero T], ∀ m,
    ∀ U ∈ support (N*2^j) (T*2^j) (width N j c), ∀ d ∈ range 6,
      let Q := charts A hA (i-j)
      Shell.rescaleEnergy (localCoupling N ρ i) (localCoupling N ρ j)
        (Q.minimum m U) (Q.coeffs m U) d = ∑ z, Q.outputRoot m U z d := by
  choose s hs h using fun k => (charts A hA k).uniform_formula hA (charts_adequate A hA k)
  let K := range (S.k+1)
  have hk : K.Nonempty := ⟨S.k,mem_range.mpr (Nat.lt_succ_self _)⟩
  have hp : 0 < K.inf' hk s := (lt_inf'_iff hk).mpr fun k _ => hs k
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((chordScale_zero N c).eventually (ge_mem_nhds hp))
  refine ⟨n,?_⟩
  intro j hj i hij hi T _ m U hu d hd
  have hb := Cube.belongs (chordScale_pos N j hc) (chordScale_sq N j hc).le hu
  have hm : i-j ∈ K := mem_range.mpr (by omega)
  exact h (i-j) _ _ m U (hb.weaken ((hn j hj).trans (inf'_le s hm))) _ _
    (localCoupling_ratio N hr hij) d hd


/-- The remaining localization problem for the specified geometric roots. -/
def RootSegments (N T i j m : ℕ) [NeZero N] [NeZero T]
    (Q : ShellChart A (i-j)) (ρ c H : ℝ) : Prop :=
  ∃ a : Point (N*2^j) (T*2^j) → ℕ → ℝ, ∀ U ∈ support (N*2^j) (T*2^j) (width N j c),
    ∀ z d, d ∈ range 6 → Nonempty (Segment S.μ (localCoupling N ρ j) H (lift U)
      (A.atRatio (m+(i-j))) (site z) d (Q.outputRoot m U z d) (a z d))

theorem physical_local_step (N : ℕ) [NeZero N] (A : Interaction S) (hA : A.Regular)
    {c : ℝ} (hc : 0 < c) (hr : 0 < ρ) :
    ∃ n : ℕ, ∀ j ≥ n, ∀ i ≥ j, i ≤ j+S.k → ∀ T, ∀ [NeZero T], ∀ m H,
      RootSegments N T i j m (charts A hA (i-j)) ρ c H →
      LocalStep N T i j m (charts A hA (i-j)) ρ c H := by
  obtain ⟨n,hn⟩ := physical_formula N A hA hc hr
  refine ⟨n,?_⟩
  intro j hj i hij hi T _ m H hs
  obtain ⟨a,ha⟩ := hs
  exact ⟨a,fun U hu => ⟨(charts A hA (i-j)).outputRoot m U,
    hn j hj i hij hi T m U hu,ha U hu⟩⟩

end KS.Tile
