import KSRefinement.PaperAction
import KSRefinement.TrackWeakMinimum

/-!
# The short kernel expansion uses the finite-energy minimum

The phase is the minimum of the physical Euclidean action, with the
duration divided out after rescaling the path to the unit interval.
-/
noncomputable section
namespace KS.Microscopic.Path.FiniteEnergy
open Wilson Energy Set Filter
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {s : ℝ} {U V : Config N} {H : Motion N} {v : Velocity N}

structure Curve (U V : Config N) (H : Motion N) (v : Velocity N) : Prop where
  unit : Unit H
  speed : HasSpeed H v
  initial : atTime 0 H = base U
  final : atTime 1 H = base V

def actions (U V : Config N) (s : ℝ) : Set ℝ :=
  {y | ∃ H v, Curve U V H v ∧ total s H v / s = y}

theorem solved (h : Interior U V s) :
    Curve U V (move (inputs U V s)) (velocity (run (inputs U V s))) :=
  ⟨h.competitor.unit,of_moves h.competitor.moves,h.competitor.initial,h.competitor.final⟩

theorem comparison (h : Interior U V s) (k : Curve U V H v) :
    scaledAction (inputs U V s) + 3/2 * distance v (run (inputs U V s)) ≤ total s H v := by
  have hw := h.safe.domain
  exact action_gap (Within.critical hw) k.unit k.speed
    (k.initial.trans h.competitor.initial.symm) (k.final.trans h.competitor.final.symm)
    hw.small.le hw.time.le

theorem minimum (h : Interior U V s) (hs : 0 < s) :
    IsLeast (actions U V s) ((fields U).action U s V) := by
  rw [h.action_eq]
  refine ⟨⟨_,_,solved h,?_⟩,?_⟩
  · rw [total_continuous]; rfl
  rintro _ ⟨H,v,k,rfl⟩
  exact div_le_div_of_nonneg_right ((le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (distance_nonneg _ _))).trans (comparison h k)) hs.le

theorem unique (h : Interior U V s) (hs : 0 < s)
    (k : Curve U V H v) (he : total s H v / s ≤ (fields U).action U s V) :
    H = move (inputs U V s) ∧ ∀ e, v e =ᵐ[dt] extend (run (inputs U V s) e) := by
  rw [h.action_eq,action,div_le_div_iff_of_pos_right hs] at he
  exact k.speed.unique h.competitor.moves
    (k.initial.trans h.competitor.initial.symm) (by linarith only [he,comparison h k])

end KS.Microscopic.Path.FiniteEnergy

namespace KS.Paper
open Wilson Energy Real Set Cube Microscopic
open scoped Classical
set_option synthInstance.maxSize 2048

/-- The closed endpoint box and the time threshold may be chosen so
that the logarithmic comparison uses the unique global minimum among finite-energy paths. -/
theorem K1_global (J : ℕ) :
    ∃ c r h₀ C γ : ℝ, 0 < c ∧ 0 < r ∧ 0 < h₀ ∧ 0 < C ∧ 0 < γ ∧
    ∀ (N : ℕ) [NeZero N] (G a s : ℝ), 0 < G → 0 < a → 0 < s → s ≤ c → G*a ≤ h₀ →
    ∀ (K : Hamiltonian.Heat N G a) (U V : Config N), (∀ x i, Micro.localCost U V x i ≤ r) →
      Microscopic.Path.Interior U V s ∧
      IsLeast (Microscopic.Path.FiniteEnergy.actions U V s) ((Microscopic.Path.fields U).action U s V) ∧
      0 < slab J (G*a) s U V ∧
      |log (K.kernel (a*s) U V / slab J (G*a) s U V)| ≤
        C * (Micro.edges N:ℝ) * (((G*a)*s)^(J+1) + exp (-γ/((G*a)*s))) := by
  obtain ⟨c,r,h₀,C,γ,hc,hr,hh,hC,hγ,hk⟩ := K1_minimum J
  refine ⟨c,r,h₀,C,γ,hc,hr,hh,hC,hγ,?_⟩
  intro N _ G a s hg ha hs ht hz K U V hv
  obtain ⟨hu,_,hk'⟩ := hk N G a s hg ha hs ht hz K U V hv
  exact ⟨hu,Microscopic.Path.FiniteEnergy.minimum hu hs,hk'⟩

end KS.Paper
