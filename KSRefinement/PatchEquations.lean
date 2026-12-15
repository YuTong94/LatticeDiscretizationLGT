import KSRefinement.AbsoluteGradient

/-!
# Localized linear equations for an arbitrary constrained equilibrium

A periodic field V agrees with the background B on the patch of
interest and is globally close to the identity. Only the force from
the free interaction has a nonzero tail.
-/
noncomputable section
namespace KS.Flat
open Axial Cube Cover Grid Block Decay Real
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {N T k : ℕ} [NeZero N] [NeZero T] {B V : Links}
  {A : Interaction S} {m : ℕ} {x : Source N T k → ℝ} {p : Target N T → ℝ} {d R ε : ℝ}

def coarseAngles (N T : ℕ) (V : Links) (i : Target N T) := angle (V (site i.1.1,i.1.2)) i.2

theorem coarseAngles_bound (hV : ∀ e, gap (V e) ≤ d) (N T : ℕ) [NeZero N] [NeZero T] :
    ‖coarseAngles N T V‖ ≤ coordCost*d := by
  have hd : 0 ≤ d := (norm_nonneg _).trans (hV (0,0))
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg coordCost_nonneg hd)).mpr fun i => ?_
  exact (norm_le_pi_norm (angle (V (site i.1.1,i.1.2))) i.2).trans
    ((angle_le _).trans (mul_le_mul_of_nonneg_left (hV _) coordCost_nonneg))

theorem MatchAt.near_one {z : Center N T} (h : MatchAt z R B V) (hV : ∀ e, gap (V e) ≤ d) :
    NearAt z R d B 1 := by
  intro e he
  rw [Pi.one_apply,one_mul,gap_inv,h e he]
  exact hV e

theorem MatchAt.group (a : Target N T) (h : MatchAt (coarsePos N T a) 5 B V)
    (x : Source N T k → ℝ) :
    Binary.raw^[k] (background N T k B x) (site a.1.1,a.1.2) =
      Binary.raw^[k] (background N T k V x) (site a.1.1,a.1.2) := by
  apply Binary.iterate_reach Binary.raw_reach
  intro e he
  have ht : dist (position (project N T (cell (2^k) e.1))) (coarsePos N T a) < 5 := by
    have hr := Block.near_iff.mp (Block.cell_near (by positivity : 0 < (2:ℕ)^k)
      ((2^k:ℕ) • site a.1.1) (d := e.1 - (2^k:ℕ) • site a.1.1) (he.trans (by omega)))
    rw [add_sub_cancel,anchor_cell (by positivity)] at hr
    rw [coarse_center]
    exact ((dist_project N T _ _).trans (by exact_mod_cast hr : _ ≤ (4:ℝ))).trans_lt (by norm_num)
  simp only [background,realize,reference,h (cell (2^k) e.1,e.2) ht]

theorem Equilibrium.block_log (h : Equilibrium A m B x p d) (hv : Repeats N T V)
    (hV : ∀ e, gap (V e) ≤ d) (hd : 4*d < Chart.width/4) (a : Target N T)
    (ha : MatchAt (coarsePos N T a) 5 B V) :
    hard N T k 1 (absoluteField V x) a = coarseAngles N T V a := by
  have he := ha.group a x
  rw [h.feasible] at he
  have hf := absolute_background hv hV (by linarith only [h.size,hd] : 3*‖x‖+d < Chart.width/4)
  change angle ((Binary.raw^[k] (background N T k 1 (absoluteField V x))) (site a.1.1,a.1.2) *
    ((1 : Links) (site a.1.1,a.1.2))⁻¹) a.2 = _
  rw [hf,← he,Pi.one_apply,inv_one,mul_one,ha (site a.1.1,a.1.2) (by
    rw [coarse_center]; simp)]
  rfl

theorem block_residual (k : ℕ) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ {S : Schedule} {A : Interaction S} {m B} {x : Source N T k → ℝ} {p d V},
      Equilibrium A m B x p d → Repeats N T V → d ≤ u → (∀ e, gap (V e) ≤ d) →
      ∀ a, MatchAt (coarsePos N T a) 5 B V →
      |(constraintMatrix N T k *ᵥ absoluteField V x - coarseAngles N T V) a| ≤ ε*d := by
  obtain ⟨r,C,hr,hc,hh⟩ := flat_hard_error k
  let D := 4*coordCost
  have hd : 0 ≤ D := mul_nonneg (by norm_num) coordCost_nonneg
  obtain ⟨s,hs,hs'⟩ := small_product hr D
  obtain ⟨u,hu,hu'⟩ := small_product he (C*D^2)
  have hw := Chart.width_pos
  refine ⟨min u (min s (Chart.width/20)),by positivity,?_⟩
  intro N T _ _ S A m B x p d V h hv hu0 hV a ha
  obtain ⟨h1,h2,h3⟩ := (le_min_iff.mp hu0).imp id le_min_iff.mp
  have hy : ‖absoluteField V x‖ ≤ D*d := absolute_size hV h.size
  have hh' := hh N T _ (hy.trans ((mul_le_mul_of_nonneg_left h2 hd).trans hs'))
  have hp := (norm_nonneg _).trans h.size
  have hz := (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C*D^2)).trans hu'
  rw [Pi.sub_apply,abs_sub_comm,← h.block_log hv hV (by linarith only [h3,hw]) a ha,
    ← Pi.sub_apply,← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans (hh'.trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hc.le).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hz hp))))

theorem Equilibrium.weaken {b : ℝ} (h : Equilibrium A m B x p b) (hbd : b ≤ d) :
    Equilibrium A m B x p d :=
  ⟨h.size.trans hbd,h.multiplier.trans hbd,h.feasible,h.stationary⟩

theorem MatchAt.transpose (i : Source N T k) (h : MatchAt (finePos N T k i) 9 B V)
    (hb : DifferentiableAt ℝ (hard N T k B) x)
    (hv : DifferentiableAt ℝ (hard N T k V) x) (p : Target N T → ℝ) :
    ((hardMatrix N T k B x)ᵀ *ᵥ p) i = ((hardMatrix N T k V x)ᵀ *ᵥ p) i := by
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.transpose_apply]
  by_cases he : dist (coarsePos N T a) (finePos N T k i) ≤ 4
  · have ha : MatchAt (coarsePos N T a) 5 B V := h.shrink (by linarith only [he])
    have hc : (fun t : ℝ => hard N T k B (x+t • unit i) a) =
        (fun t : ℝ => hard N T k V (x+t • unit i) a) := by
      funext t
      have hh := ha.group a (x+t • unit i)
      unfold background at hh
      simp only [hard,constraint,hh,ha (site a.1.1,a.1.2) (by rw [coarse_center]; simp)]
    have hd := congrArg (fun f => deriv f 0) hc
    simp only [hard,array_line] at hd
    rw [hardMatrix_entry hb,hardMatrix_entry hv]
    exact congrArg (· * p a) hd
  rw [not_not.mp (mt (hard_band hb a i) he),not_not.mp (mt (hard_band hv a i) he)]

theorem force_residual (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ u : ℝ, 0 < u ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ {m B} {x : Source N T k → ℝ} {p d V R},
      Equilibrium A m B x p d → Repeats N T V → 0 < d → d ≤ u → 0 ≤ R →
      Axial.Regular d B → Axial.Regular d V → (∀ e, gap (V e) ≤ d) →
      ∀ i, MatchAt (finePos N T k i) (9+(R+R)) B V →
      |(gaussianMatrix N T k (2^m) S.c *ᵥ absoluteField V x -
        (constraintMatrix N T k)ᵀ *ᵥ p) i| ≤ (ε+C*exp (-(S.μ/4)*R))*d := by
  obtain ⟨C,hc,hg⟩ := local_gradient A hA k
  refine ⟨C,hc,fun ε he => ?_⟩
  obtain ⟨_,u,_,hu,hl⟩ := local_multiplier k (half_pos he)
  obtain ⟨s,hs,ha⟩ := absolute_gradient A hA k (half_pos he)
  obtain ⟨b,hb,hb'⟩ := box_diff k
  refine ⟨min (min u b) (min s (1/25)),by positivity,?_⟩
  intro N T _ _ m B x p d V R h hv hd hd' hr hB hV hw i hi
  obtain ⟨⟨h1,h4⟩,h2,h3⟩ := (le_min_iff.mp hd').imp le_min_iff.mp le_min_iff.mp
  have ht := hg N T B V m (by norm_num : |(0:ℝ)| ≤ 1) hd h3 hr hB hV x h.size i
    (hi.shrink (by rw [dist_self,add_zero]; exact le_add_of_nonneg_left (by norm_num)))
  have hn : MatchAt (finePos N T k i) 9 B V :=
    hi.shrink (by rw [dist_self,add_zero]; exact le_add_of_nonneg_right (by positivity))
  have hq' := hn.transpose i (hb' N T B (hB.weaken h4) x (h.size.trans h4))
    (hb' N T V (hV.weaken h4) x (h.size.trans h4)) p
  have hm := hl N T V (hV.weaken h1) x (h.size.trans h1) i
    (fun e _ => by rw [Pi.one_apply,one_mul,gap_inv]; exact (hw e).trans h1) p
  rw [← hq'] at hm
  have hm' := hm.trans (mul_le_mul_of_nonneg_left h.multiplier (half_pos he).le)
  have hq := (norm_le_pi_norm _ i).trans (ha N T m V hv h2 hw x h.size)
  rw [Real.norm_eq_abs,Pi.sub_apply,abs_sub_comm] at hq
  rw [abs_sub_comm,show gradVec (freeEnergy A m 0 B) x = _ from h.stationary] at ht
  rw [Pi.sub_apply]
  exact (abs_sub_le _ _ _).trans ((add_le_add hq ((abs_sub_le _ _ _).trans
    (add_le_add ht hm'))).trans_eq (by ring))

end KS.Flat
