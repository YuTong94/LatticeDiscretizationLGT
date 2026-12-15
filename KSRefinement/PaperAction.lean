import KSRefinement.PaperSlab
import KSRefinement.TrackMinimum

/-!
# The short-time phase really is the least action

Each competitor is a continuously differentiable curve on the product
of unit quaternions, written on the unit interval. Its velocity is the
actual ambient derivative. There are no speed, chart, gauge or locality
conditions on the competitors.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real Set Cube
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {s : ℝ} {U V : Config N} {H R : Motion N}

structure Competitor (U V : Config N) (H R : Motion N) : Prop where
  unit : Unit H
  moves : Moves H R
  initial : atTime 0 H = base U
  final : atTime 1 H = base V

def actions (U V : Config N) (s : ℝ) : Set ℝ :=
  {y | ∃ H R, Competitor U V H R ∧ principal s H R / s = y}

theorem Interior.competitor (h : Interior U V s) :
    Competitor U V (move (inputs U V s)) (run (inputs U V s)) := by
  have hw := h.safe.domain
  have hc := Within.critical hw
  exact ⟨hc.unit,hc.position,start _ _,(Window.solves hw).ends⟩

theorem Interior.action_gap (h : Interior U V s) (k : Competitor U V H R) :
    principal s (move (inputs U V s)) (run (inputs U V s)) +
      3/2 * mean (kinetic (R-run (inputs U V s))) ≤ principal s H R := by
  have hw := h.safe.domain
  exact (Within.critical hw).action_gap k.unit k.moves
    (k.initial.trans h.competitor.initial.symm) (k.final.trans h.competitor.final.symm)
    hw.small.le hw.time.le

/-- Every candidate outside the small boundary-value problem is included. -/
theorem Interior.minimum (h : Interior U V s) (hs : 0 < s) :
    IsLeast (actions U V s) ((fields U).action U s V) := by
  rw [h.action_eq]
  refine ⟨⟨_,_,h.competitor,rfl⟩,?_⟩
  rintro _ ⟨H,R,k,rfl⟩
  exact div_le_div_of_nonneg_right
    ((le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (mean_kinetic_nonneg _))).trans (h.action_gap k)) hs.le

theorem Interior.unique (h : Interior U V s) (hs : 0 < s)
    (k : Competitor U V H R) (he : principal s H R / s ≤ (fields U).action U s V) :
    H = move (inputs U V s) ∧ R = run (inputs U V s) := by
  have hw := h.safe.domain
  rw [h.action_eq,action] at he
  exact (Within.critical hw).unique_minimizer k.unit k.moves
    (k.initial.trans h.competitor.initial.symm) (k.final.trans h.competitor.final.symm)
    hw.small.le hw.time.le ((div_le_div_iff_of_pos_right hs).mp he)

end KS.Microscopic.Path

namespace KS.Paper
open Wilson Energy Real Set Cube Microscopic
open scoped Classical
set_option synthInstance.maxSize 2048

/-- The closed endpoint box and the time threshold may be chosen so
that the logarithmic comparison uses the unique global minimum. -/
theorem K1_minimum (J : ℕ) :
    ∃ c r h₀ C γ : ℝ, 0 < c ∧ 0 < r ∧ 0 < h₀ ∧ 0 < C ∧ 0 < γ ∧
    ∀ (N : ℕ) [NeZero N] (G a s : ℝ), 0 < G → 0 < a → 0 < s → s ≤ c → G*a ≤ h₀ →
    ∀ (K : Hamiltonian.Heat N G a) (U V : Config N), (∀ x i, Micro.localCost U V x i ≤ r) →
      Microscopic.Path.Interior U V s ∧
      IsLeast (Microscopic.Path.actions U V s) ((Microscopic.Path.fields U).action U s V) ∧
      0 < slab J (G*a) s U V ∧
      |log (K.kernel (a*s) U V / slab J (G*a) s U V)| ≤
        C * (Micro.edges N:ℝ) * (((G*a)*s)^(J+1) + exp (-γ/((G*a)*s))) := by
  obtain ⟨c,r,h₀,C,γ,hc,hr,hh,hC,hγ,hk⟩ := K1 J
  have hρ := Microscopic.Path.radius_pos
  obtain ⟨b,r',δ,w⟩ := Collar.choose hρ
  have hb := w.pos
  refine ⟨min c (Microscopic.Path.radius/2),min r b,h₀,C,γ,by positivity,by positivity,
    hh,hC,hγ,?_⟩
  intro N _ G a s hg ha hs ht hz K U V hv
  have hu : Microscopic.Path.Interior U V s := by
    refine ⟨w.mem ?_,?_⟩
    · intro e
      rw [Collar.cost_relative]
      exact ((hv e.1 e.2).trans (min_le_right ..)).trans (by linarith only [hb])
    rw [abs_of_pos hs]
    exact ((le_min_iff.mp ht).2).trans_lt (half_lt_self hρ)
  exact ⟨hu,hu.minimum hs,hk N G a s hg ha hs (le_min_iff.mp ht).1 hz K U V
    (fun x i => (le_min_iff.mp (hv x i)).1)⟩

end KS.Paper
