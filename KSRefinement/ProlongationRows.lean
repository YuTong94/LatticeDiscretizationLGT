import KSRefinement.WeightedStencil
import KSRefinement.ProlongationLaw
import KSRefinement.GaussianFace

/-!
# Uniform weighted rows in physical units on the periodic lattice

Each derivative uses the tail cell of the undifferenced output.
The constant applies to every intermediate ratio, including one.
-/
noncomputable section
namespace KS.Flat
open Grid Stencil Cover Real Decay
open scoped Classical
variable {N T M s k : ℕ} [NeZero N] [NeZero T] {μ c L : ℝ} {v : Target N T → ℝ}

def parentAt (N T s : ℕ) (x : Site) := position (project N T (cell s x))

def physicalChannel (M s : ℕ) (c : ℝ) (v : Target N T → ℝ) (d : Fin 3) :=
  Block.prolong M s c (liftGrid (channel v d))

theorem physical_form (hc : 0 < c) (hM : 0 < M) (hs : 0 < s)
    (d : Fin 3) (a : Edge) :
    Form (Target N T) (fun v => physicalChannel M s c v d a) := by
  let P : (Target N T → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => physicalChannel M s c v d a
      map_add' := fun v w => congrFun (Block.prolong_add hc hM hs
        (lift_periodic (channel v d)).bounded (lift_periodic (channel w d)).bounded) a
      map_smul' := fun t v => congrFun (Block.prolong_scale hc hM hs
        (lift_periodic (channel v d)).bounded t) a }
  exact Form.of_linear P

def ControlledAt (μ L : ℝ) (z : Center N T) (v : Target N T → ℝ) :=
  ∀ i, |v i| ≤ L * exp (μ * dist z (coarsePos N T i))

theorem physical_test (hc : 0 < c) (hM : 0 < M) (hs : 0 < s) (hμ : 0 ≤ μ)
    (hg : μ < Slab.decayRate c) (hl : 0 ≤ L) {z : Center N T}
    (hv : ControlledAt μ L z v) (d : Fin 3) (a : Edge) :
    |physicalChannel M s c v d a| ≤ Block.growthCost μ c *
        (L * exp (μ * dist z (parentAt N T s a.1))) ∧
      ∀ j, |Slab.derivative s (physicalChannel M s c v d) a j| ≤
        Block.growthCost μ c * (L * exp (μ * dist z (parentAt N T s a.1))) := by
  refine Block.prolong_growth hc hM hs (lift_periodic (channel v d)).bounded hg hl ?_
  intro b
  apply (hv ((project N T b.1,b.2),d)).trans
  apply mul_le_mul_of_nonneg_left _ hl
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hμ
  exact (dist_triangle z _ _).trans (add_le_add le_rfl
    ((dist_comm _ _).trans_le (dist_project N T b.1 (cell s a.1))))

theorem physical_rows (hc : 0 < c) (hM : 0 < M) (hs : 0 < s) (hμ : 0 ≤ μ)
    (hg : μ < Slab.decayRate c) (d : Fin 3) (a : Edge) :
    let w := fun i => exp (μ * dist (parentAt N T s a.1) (coarsePos N T i))
    (∑ i, w i * |physicalChannel M s c (unit i) d a|) ≤ Block.growthCost μ c ∧
      ∀ j, (∑ i, w i * |Slab.derivative s (physicalChannel M s c (unit i) d) a j|) ≤
        Block.growthCost μ c := by
  intro w
  have hw (i) : 0 ≤ w i := (exp_pos _).le
  have hb (v : Target N T → ℝ) (hv : ∀ i, |v i| ≤ w i) :=
    physical_test hc hM hs hμ hg zero_le_one
      (z := parentAt N T s a.1) (v := v) (by simpa [ControlledAt,w] using hv) d a
  simp only [dist_self,mul_zero,exp_zero,one_mul,mul_one] at hb
  constructor
  · exact (physical_form hc hM hs d a).test hw fun v hv => (hb v hv).1
  intro j
  have hd : Form (Target N T) (fun v => Slab.derivative s (physicalChannel M s c v d) a j) :=
    ((physical_form hc hM hs d (step a.1 j,a.2)).sub (physical_form hc hM hs d a)).mul (s:ℝ)
  exact hd.test hw fun v hv => (hb v hv).2 j

end KS.Flat
