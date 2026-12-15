import KSRefinement.ProlongationRows
import KSRefinement.AngularMove

/-!
# Exponential test for the gauge primitive

Only the finitely many residues inside a single grouped cell enter the
constant. In particular it has no dependence on the microscopic depth.
-/
noncomputable section
namespace KS.Flat
open Grid Stencil Cover Real Decay
open scoped Classical
variable {N T M s k : ℕ} [NeZero N] [NeZero T] {μ c L : ℝ} {v : Target N T → ℝ}

theorem liftPotential_weight (k : ℕ) (μ : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x : Site) (B : Cochain) (L : ℝ), 0 ≤ L →
      (∀ a, |B a| ≤ L * exp (μ * size (cell (2^k) a.1 - cell (2^k) x))) →
      |liftPotential k B x| ≤ L * D := by
  let w (a : Edge) := exp (μ * size (cell (2^k) a.1))
  choose C hc h using fun r : Residue (2^k) =>
    (liftPotential_rows k (toSite r)).fixed_weight w
  refine ⟨∑ r, C r,Finset.sum_nonneg fun r _ => hc r,?_⟩
  intro x B L hl hb
  have hs : 0 < (2:ℕ)^k := by positivity
  obtain ⟨r,hr⟩ := as_residue hs x
  let z := cell (2^k) x
  have hw (a : Edge) : |move ((2^k:ℕ) • z) B a| ≤ L * w a := by
    rcases a with ⟨y,j⟩
    have ht := hb ((2^k:ℕ) • z+y,j)
    simp only [cell_add hs,z,add_sub_cancel_left] at ht
    exact ht
  have hh := h r _ L hl hw
  rw [liftPotential_shift,hr,show (2^k:ℕ) • z + offset (2^k) x = x from Cube.origin_add ..] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ r)) hl)

theorem angular_form (hc : 0 < c) (hM : 0 < M) (hs : 0 < s) (d : Fin 3) :
    Rows (fun v : Target N T → ℝ => Block.angular M s c (liftGrid (channel v d))) := by
  intro a
  have h := (physical_form (N := N) (T := T) hc hM hs d a).mul (s:ℝ)⁻¹
  simpa only [physicalChannel,Block.prolong,Pi.smul_apply,smul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (s:ℝ) ≠ 0)] using h

theorem angular_cell_test (hc : 0 < c) (hM : 0 < M) (hs : 0 < s)
    (hμ : 0 ≤ μ) (hg : μ < Slab.decayRate c) (hl : 0 ≤ L) {x : Site}
    (hv : ControlledAt μ L (parentAt N T s x) v) (d : Fin 3) (a : Edge) :
    |Block.angular M s c (liftGrid (channel v d)) a| ≤
      Block.growthCost μ c * L * exp (μ * size (cell s a.1 - cell s x)) := by
  have ht := (physical_test hc hM hs hμ hg hl hv d a).1
  rw [physicalChannel,Block.prolong,Pi.smul_apply,smul_eq_mul,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)] at ht
  refine (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hs : (1:ℝ) ≤ s)).trans
    (ht.trans ?_)
  rw [mul_assoc]
  have hd : dist (parentAt N T s x) (parentAt N T s a.1) ≤
      (size (cell s a.1 - cell s x):ℝ) := (dist_comm _ _).trans_le (dist_project N T _ _)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hμ)) hl)
    (Block.growthCost_nonneg hc μ)

end KS.Flat
