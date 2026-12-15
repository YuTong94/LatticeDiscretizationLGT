import KSRefinement.PhysicalTrajectory

/-!
# The full first-failure exponent (R4)

The terminal side has its own power 1/50 in the chessboard induction.
The later comparison theorem deliberately uses a common slower error
function for several estimates. Here we retain the original power and
absorb even the cubic prefactor of (R4) into the exponential.
-/

noncomputable section
namespace KS.Model
open Tile Trial Block MeasureTheory Real

variable {N T k : ℕ} [NeZero N] [NeZero T] {ρ c A : ℝ}

/-- The same constants apply to every admissible history of any length.
Both the side threshold and the rough curvature bound are fixed before
the finest lattice, the intermediate levels and the tested thresholds. -/
theorem uniform_history_full (M : Model N) (T : ℕ) [NeZero T] (hk : 0 < k)
    {S : Schedule} (F : Interaction S) (hF : F.Regular) (hr : 0 < ρ)
    (hc : 0 < c) (b : ℝ) (ha : 0 ≤ A) :
    ∃ q y : ℝ, 0 < q ∧ ∀ (n : ℕ) (R : Route N T n k) (d : ℕ → ℝ),
      y ≤ R.final → R.Window c b d →
      R.Matching ((M.lattice T).laws n).μ S.μ ρ F.atRatio d A →
      ((M.lattice T).laws n).μ.real (R.passes d (R.J+1))ᶜ ≤
        exp (-q * (exp R.final) ^ (1 / 50 : ℝ)) := by
  obtain ⟨B,y,h⟩ := M.retained_moments T k (control F hF) S.positive hr hc b ha
  let P : Parameters := ⟨k,hk,1+T,by simp,B.gain,B.gain_pos,1,le_rfl,0⟩
  obtain ⟨x,hx⟩ := Route.sufficient B P
  obtain ⟨t,ht⟩ := Chessboard.history_bound P.c P.A P.hc
  refine ⟨P.c,max t (max x y),P.hc,fun n R d hy hw hm => ?_⟩
  letI := ((M.lattice T).laws n).prob
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (NeZero.pos N)
  have hT : (T:ℝ) ≤ P.A * 8^3 * N := by
    change (T:ℝ) ≤ (1+(T:ℝ)) * 8^3 * N
    exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) T])
      (le_mul_of_one_le_right (by positivity) hN)
  obtain ⟨ht',hxy⟩ := max_le_iff.mp hy
  obtain ⟨hx',hy'⟩ := max_le_iff.mp hxy
  have boards := Route.boards (h n R d hy' hw hm) (M.reflections R d)
    hT (le_refl B.gain) (hx _ hx')
  exact ht _ _ (ht'.trans ((le_add_of_nonneg_right zero_le_one).trans
    (add_one_le_exp R.final))) boards.history

end KS.Model

namespace KS.PhysicalParameters.Trajectory
open Tile Block Real Filter

variable {N T : ℕ} [NeZero N] [NeZero T] {p : PhysicalParameters N}

/-- The constrained-action comparison supplies the moments for the actual
slab law. No conditional estimates are required of the physical input. -/
theorem failure_full (R : p.Trajectory T) {c : ℝ} (hc : 0 < c) :
    ∃ q : ℝ, 0 < q ∧ ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, ∀ (hi : i ≤ n) (hi' : 5 ≤ i),
      ((p.model.lattice T).laws n).μ.real
        (kept N T hi hi' R.S.steps c (R.width c))ᶜ ≤
          exp (-q * ((N:ℝ)*2^i) ^ (1 / 50 : ℝ)) := by
  obtain ⟨i₀,A,ha,h⟩ := R.rules hc
  obtain ⟨q,y,hq,hh⟩ := p.model.uniform_history_full T R.S.steps R.evolution.F
    R.evolution.regular (mul_pos p.coupling_pos p.length_pos) hc (R.width c) ha
  refine ⟨q,hq,?_⟩
  filter_upwards [eventually_ge_atTop i₀, (level_top N).eventually (eventually_ge_atTop y)]
    with i h₀ hy
  intro n hi hi'
  letI := ((p.model.lattice T).laws n).prob
  let r := Route.canonical N T hi hi' R.S.steps
  have he : r.final = level N i := Route.terminal N T hi hi' R.S.steps
  have hl : (r.L r.J).i = i := Route.last_level hi R.S.steps
  have hm := (h.steps r (Route.canonical_full N T hi hi' R.S.steps)
    (h₀.trans_eq hl.symm)).matching R.evolution.positive ha
  have hb := hh n r _ (hy.trans_eq he.symm) (r.cuts_window hc (R.width_ge hc)) hm
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rwa [he,level_eq N i (NeZero.pos _), Real.exp_log (by positivity : 0 < (N:ℝ)*2^i)] at hb

end KS.PhysicalParameters.Trajectory
