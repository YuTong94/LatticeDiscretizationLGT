import KSRefinement.PhysicalGrid
import KSRefinement.ReplayedLaw

/-!
# Backward reconstruction for the physical KS measure

At a fixed terminal mesh the constants and the trial construction are
uniform over every finer cutoff, including the preliminary block.
-/

noncomputable section
namespace KS.Model
open Tile MeasureTheory ProbabilityTheory Block Transport Trial Real

variable {N T n i i₀ : ℕ} [NeZero N] [NeZero T] {M : Model N}
    {ρ c b A : ℝ} {S : Schedule} {F : Interaction S}

def replay (M : Model N) (T : ℕ) [NeZero T] (F : Interaction S) (ρ c b : ℝ)
    (hi : i ≤ n) (hi' : 5 ≤ i) :=
  let R := Route.canonical N T hi hi' S.steps
  R.reverseLaw ((M.lattice T).laws n).μ (R.cuts c b) S.positive ρ F.atRatio

theorem replay_prob (hi : i ≤ n) (hi' : 5 ≤ i)
    (hp : ((M.lattice T).laws n).μ (kept N T hi hi' S.steps c b) ≠ 0) :
    IsProbabilityMeasure (M.replay T F ρ c b hi hi') := by
  letI := ((M.lattice T).laws n).prob
  let R := Route.canonical N T hi hi' S.steps
  exact Route.reverse_probability (R := R) (ξ := ((M.lattice T).laws n).μ)
    (d := R.cuts c b) S.positive hp

theorem replay_terminal (h : Rules M T S.k i₀ S.μ ρ F.atRatio c b A)
    (ha : 0 ≤ A) (hi : i ≤ n) (hi' : 5 ≤ i) (h₀ : i₀ ≤ i) :
    (M.replay T F ρ c b hi hi').map (Binary.endpoint N T n i) =
      M.conditioned T hi hi' S.steps c b := by
  letI := ((M.lattice T).laws n).prob
  let R := Route.canonical N T hi hi' S.steps
  have ht : (R.L R.J).i = i := Route.last_level hi S.steps
  have he := (h.steps R (Route.canonical_full N T hi hi' S.steps)
    (h₀.trans_eq ht.symm)).terminal S.positive ha
  rw [Route.projectTo,ht] at he
  exact he

theorem replay_comparison (h : Rules M T S.k i₀ S.μ ρ F.atRatio c b A)
    (ha : 0 ≤ A) (hi : i ≤ n) (hi' : 5 ≤ i) (h₀ : i₀ ≤ i) :
    TwoWay (A * exp (-2*level N i))
      (cond ((M.lattice T).laws n).μ (kept N T hi hi' S.steps c b))
      (M.replay T F ρ c b hi hi') := by
  letI := ((M.lattice T).laws n).prob
  let R := Route.canonical N T hi hi' S.steps
  have ht : (R.L R.J).i = i := Route.last_level hi S.steps
  have he := (h.steps R (Route.canonical_full N T hi hi' S.steps)
    (h₀.trans_eq ht.symm)).two_sided S.positive ha
  rw [Route.final,ht] at he
  exact he

theorem replay_charge {x B : ℝ} (hb : 2 ≤ B) (hx : 1+A ≤ x) :
    exp (A * exp (-2*x)) ≤ B := by
  have hu : A * exp (-2*x) ≤ 1/2 := by
    rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [hx,add_one_le_exp (2*x)]
  have he := exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
  exact (exp_le_exp.mpr hu).trans (by linarith only [he,hb])

theorem replay_event (h : Rules M T S.k i₀ S.μ ρ F.atRatio c b A)
    (ha : 0 ≤ A) {B : ℝ} (hb : 2 ≤ B) (hi : i ≤ n) (hi' : 5 ≤ i) (h₀ : i₀ ≤ i)
    (hx : 1+A ≤ level N i)
    (hp : ((M.lattice T).laws n).μ (kept N T hi hi' S.steps c b) ≠ 0)
    (s : Set (States N T n)) :
    (cond ((M.lattice T).laws n).μ (kept N T hi hi' S.steps c b)).real s ≤
      B * (M.replay T F ρ c b hi hi').real s := by
  letI := replay_prob (F := F) (ρ := ρ) hi hi' hp
  exact ((replay_comparison h ha hi hi' h₀).left.real s).trans
    (mul_le_mul_of_nonneg_right (replay_charge hb hx) measureReal_nonneg)

end KS.Model
