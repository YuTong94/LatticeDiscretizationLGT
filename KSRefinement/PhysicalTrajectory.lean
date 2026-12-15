import KSRefinement.TrackQuadratic

/-!
# The physical trajectory and the unconditional blocked-law estimate

A short enough slab determines a compatible initial array at some
positive weight. The nonlinear orbit and the matching estimates are
then available for every positive cutoff parameter. The assertion for
flowed observables still requires control on successful histories.
-/
noncomputable section
namespace KS.PhysicalParameters
open Tile Trial Flat Block Grid Filter Transport Rooted Microscopic
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T : ℕ} [NeZero N] [NeZero T] {p : PhysicalParameters N}
  {c B q K D : ℝ} {γ : List Wilson.Rectangle}

structure Trajectory (p : PhysicalParameters N) (T : ℕ) [NeZero T] where
  S : Schedule
  aspect : S.c = p.aspect T
  sufficient : SufficientGroup S.c S.k
  v : Jets
  initial : InitialJets S v
  start : Start p T S.μ v

theorem short_eventually (p : PhysicalParameters N) :
    ∀ᶠ T : ℕ in atTop, 0 < T ∧ p.aspect T < Path.aspectLimit := by
  have ha := p.spacing_pos
  have hl := Path.aspectLimit_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (p.β/(Path.aspectLimit*p.a₀)))] with T hT
  have ht := (div_pos p.beta_pos (mul_pos hl ha)).trans hT
  refine ⟨Nat.cast_pos.mp ht,?_⟩
  rw [aspect,div_lt_iff₀ (mul_pos ht ha),mul_left_comm]
  exact (div_lt_iff₀ (mul_pos hl ha)).mp hT

theorem trajectory_exists (p : PhysicalParameters N) (ht : p.aspect T < Path.aspectLimit)
    (k₀ : ℕ) : ∃ R : p.Trajectory T, k₀ ≤ R.S.k := by
  have hs : SlabTime.Short (p.aspect T) :=
    ⟨p.aspect_pos T,(ht.le.trans (min_le_left ..)).trans (by norm_num [Path.radius])⟩
  obtain ⟨S,hc,hk,hh⟩ := Schedule.sufficient hs k₀
  obtain ⟨μ,hp,hl,v,h,hv⟩ := Path.initial_orbit p S hc ht
  exact ⟨⟨S.withWeight hp hl,hc,hh,v,h,hv⟩,hk⟩

namespace Trajectory

variable (R : p.Trajectory T)

def evolution := R.initial.evolve

def width (c : ℝ) := R.evolution.width c

theorem width_ge (hc : 0 < c) : c ≤ R.width c :=
  preliminaryWidth_ge _ hc

theorem rules (hc : 0 < c) :
    ∃ (i₀ : ℕ) (A : ℝ), 0 ≤ A ∧ Rules p.model T R.S.k i₀ R.evolution.weight
      (p.G*p.L) R.evolution.F.atRatio c (R.width c) A :=
  R.evolution.rules R.sufficient hc R.start

theorem failure (hc : 0 < c) :
    ∃ i₀ : ℕ, ∃ q y : ℝ, 0 < q ∧ ∀ (i n : ℕ) (hi : i ≤ n) (hi' : 5 ≤ i), i₀ ≤ i →
      y ≤ level N i →
      ((p.model.lattice T).laws n).μ.real
        (kept N T hi hi' R.S.steps c (R.width c))ᶜ ≤ rare q (level N i) := by
  obtain ⟨i₀,A,ha,h⟩ := R.rules hc
  exact ⟨i₀,h.failure R.evolution.regular R.S.steps
    (mul_pos p.coupling_pos p.length_pos) hc (R.width_ge hc) ha⟩

theorem grid (K D : ℝ) (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∃ i j, Grouped R.S.k n i ∧ Grouped R.S.k i j ∧
      Scales (level N n) (level N i) (level N j) K D ∧
      ∀ m ≥ n, Comparison.tv (p.model.blocked T n i) (p.model.blocked T m i) ≤
        B * Real.exp (-level N n / 32) :=
  p.start_power R.initial R.sufficient R.start K D hK

def Histories (γ : List Wilson.Rectangle) : Prop :=
  ∃ c B q K D : ℝ, 0 < c ∧ 0 ≤ B ∧ 0 < q ∧
    p.model.Success T γ R.evolution.F (p.G*p.L) c (R.width c) B q K D

theorem refinement (h : R.Histories γ)
    (basis : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ := by
  obtain ⟨c,B,q,K,D,hc,hB,hq,hw⟩ := h
  exact p.orbit_trace R.initial R.sufficient R.start hw hc hB hq basis

end Trajectory

theorem blocked_power (p : PhysicalParameters N) :
    ∀ᶠ T : ℕ in atTop, ∀ [NeZero T], ∀ k₀ : ℕ, ∃ k, k₀ ≤ k ∧ 0 < k ∧
      ∀ K D : ℝ, 1 ≤ K → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
        ∃ i j, Grouped k n i ∧ Grouped k i j ∧
          Scales (level N n) (level N i) (level N j) K D ∧
          ∀ m ≥ n, Comparison.tv (p.model.blocked T n i) (p.model.blocked T m i) ≤
            B * Real.exp (-level N n / 32) := by
  filter_upwards [p.short_eventually] with T hT
  intro _ k₀
  obtain ⟨R,hk⟩ := p.trajectory_exists hT.2 k₀
  exact ⟨R.S.k,hk,R.S.steps,R.grid⟩

end KS.PhysicalParameters
