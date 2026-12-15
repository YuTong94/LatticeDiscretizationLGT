import KSRefinement.OrbitStart

/-!
# From the microscopic law to the blocked measures and the trace

For each compatible array we fix one of the proved trajectories. This
also fixes the actual backward kernel appearing in the observable test.
The comparison of the unconditioned blocked laws only needs the input
estimate at the microscopic grid.
-/
noncomputable section
namespace KS
open Tile Trial Flat Block Grid Filter Transport Rooted
open scoped Classical
set_option synthInstance.maxSize 1024
variable {N T : ℕ} [NeZero N] [NeZero T]
  {S : Schedule} {F : Interaction S} {c b ρ B q K D : ℝ} {γ : List Wilson.Rectangle}
  {v w : Jets} {μ ν : ℝ}


namespace Block

structure Evolution (S : Schedule) (v : Jets) where
  weight : ℝ
  positive : 0 < weight
  smaller : weight ≤ S.μ
  F : Interaction (S.withWeight positive smaller)
  regular : F.Regular
  matched : MatchedOrbit regular
  input : ∀ d, SameTensor Cover.radius S.μ weight (v d) (F.atRatio 0 d)

theorem InitialJets.exists_evolution (h : InitialJets S v) : Nonempty (Evolution S v) := by
  obtain ⟨μ,hp,hl,F,hF,H,he⟩ := h.build_orbit
  exact ⟨⟨μ,hp,hl,F,hF,H,he⟩⟩

def InitialJets.evolve (h : InitialJets S v) := h.exists_evolution.some

def Evolution.width (E : Evolution S v) (c : ℝ) := preliminaryWidth (charts E.F E.regular) c

theorem Evolution.rules (E : Evolution S v) {p : PhysicalParameters N}
    (hk : SufficientGroup S.c S.k) (hc : 0 < c) (hv : Microscopic.Start p T S.μ v) :
    ∃ (i₀ : ℕ) (A : ℝ), 0 ≤ A ∧ Rules p.model T S.k i₀ E.weight (p.G*p.L)
      E.F.atRatio c (E.width c) A :=
  E.matched.rules hk hc (hv.change E.input S.positive E.positive)

/-- An example proving existence for any schedule, without a claim
that this Gaussian input is the physical microscopic interaction. -/
theorem Schedule.gaussian_input (S : Schedule) : InitialJets S (S.quadraticOnly.atRatio 0) :=
  ⟨S.axial_gaussian.gaussian 0,S.axial_gaussian.canonical 0,S.axial_gaussian.invariant 0⟩

end Block

namespace PhysicalParameters
variable (p : PhysicalParameters N)

theorem short_schedule {δ : ℝ} (hδ : 0 < δ) (k₀ : ℕ) :
    ∃ (T : ℕ) (S : Schedule), 0 < T ∧ S.c = p.aspect T ∧ S.c < δ ∧
      k₀ ≤ S.k ∧ SufficientGroup S.c S.k := by
  obtain ⟨T,hT,hs,ha⟩ := p.small_aspect hδ
  obtain ⟨S,hc,hk,hh⟩ := Schedule.sufficient hs k₀
  exact ⟨T,S,hT,hc,hc.trans_lt ha,hk,hh⟩

theorem start_power (h : InitialJets S v) (hk : SufficientGroup S.c S.k)
    (hv : Microscopic.Start p T S.μ v) (K D : ℝ) (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∃ i j, Grouped S.k n i ∧ Grouped S.k i j ∧
      Scales (level N n) (level N i) (level N j) K D ∧
      ∀ m ≥ n, Comparison.tv (p.model.blocked T n i) (p.model.blocked T m i) ≤
        B * Real.exp (-level N n / 32) := by
  let E := h.evolve
  obtain ⟨i₀,A,ha,hr⟩ := E.rules hk zero_lt_one hv
  obtain ⟨C,q,y,hC,hq,ht⟩ := Model.grid_tv_regular E.regular hr
    (mul_pos p.coupling_pos p.length_pos) zero_lt_one
    (preliminaryWidth_ge _ zero_lt_one) ha
  let D₀ := max D (max y (level N (max 5 i₀)))
  refine ⟨4*(1+A)*(1+C)+2,by positivity,?_⟩
  filter_upwards [choose_scales_rounded N S.k S.steps K D₀ hK,
    (level_top N).eventually (law_polynomial (K := K) (T := D)
      (le_add_of_nonneg_right ha) hC hq)] with n hn hp
  obtain ⟨i,j,hi,hj,hs,_⟩ := hn
  have hh := (le_max_right D _).trans (hs.large.trans hs.order)
  obtain ⟨hi',h₀⟩ := max_le_iff.mp (level_reflect ((max_le_iff.mp hh).2))
  have hs' : Scales (level N n) (level N i) (level N j) K D :=
    {hs with large := (le_max_left _ _).trans hs.large}
  refine ⟨i,j,hi,hj,hs',fun m hm => ?_⟩
  exact (ht i hi' h₀ (max_le_iff.mp hh).1 n m hi hm).2.trans (hp _ _ hs')

theorem orbit_trace (h : InitialJets S v) (hk : SufficientGroup S.c S.k)
    (hv : Microscopic.Start p T S.μ v)
    (hw : p.model.Success T γ h.evolve.F (p.G*p.L) c (h.evolve.width c) B q K D)
    (hc : 0 < c) (hB : 0 ≤ B) (hq : 0 < q)
    (basis : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ := by
  obtain ⟨i₀,A,ha,hr⟩ := h.evolve.rules hk hc hv
  simp only [Model.trace_ratio,Complex.ofReal_re]
  exact Model.regular_limit h.evolve.regular hr hw (mul_pos p.coupling_pos p.length_pos)
    hc (preliminaryWidth_ge _ hc) ha hB hq

end PhysicalParameters
end KS
