import KSRefinement.SpatialJet

/-!
# Exponential localization of paired coordinates

The first contracted coordinate fixes the spatial center. Each additional
contraction pays for moving a possible attached vertex to that center and
retains one exponential factor in the distance of the contracted coordinate.
-/
noncomputable section
namespace KS.Shell
open Real Finset RegularTest

variable {I Z : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace Z]
  {p : I → Z} {z : Z} {θ η C D : ℝ} {n k L : ℕ}
  {v : ℕ → Row I → ℝ} {F : Row I → ℝ}

def VertexBound (p : I → Z) (θ C : ℝ) (L : ℕ) (v : ℕ → Row I → ℝ) :=
  ∀ m ∈ range L, ∀ i, SpatialJet p (p i) θ 9 (partialD i (v m)) C

theorem vertex_bound (hθ : 0 ≤ θ) (hc : 0 ≤ C)
    (hf : ∀ j ∈ range L, ContDiff ℝ 10 (v j))
    (hp : ∀ j ∈ range L, Flat.PairBound p θ C 10 (v j))
    (ht : ∀ j ∈ range L, ∀ i, RegularTest 9 (partialD i (v j))) :
    VertexBound p (θ/10) C L v := by
  intro j hj i
  exact SpatialJet.first (k := 9)
    ((hp j hj).coordinates hc (by positivity) (by norm_num; linarith))
    (by simpa using hf j hj) i (ht j hj i)

def joinCost (C : ℝ) := 1 + 2^8 * C

theorem joinCost_one (hc : 0 ≤ C) : 1 ≤ joinCost C :=
  le_add_of_nonneg_right (by positivity)

namespace Contraction

theorem first (h : VertexBound p θ C L v) (hc : 0 ≤ C)
    {m : ℕ} (hm : m ∈ range L) (a : Contraction I L) :
    SpatialJet p (p a.1) θ 8 (act v a (v m)) (C * joinCost C) := by
  rcases a with ⟨i,_|j⟩
  · have hh := (((h m hm i).average 0).part i)
    refine hh.weaken ?_ le_rfl
    simpa using le_mul_of_one_le_right hc (joinCost_one hc)
  · have hh := (((h m hm i).average 0).lower (show 8 ≤ 9 by decide)).mul
      ((h j (mem_range.mpr j.isLt) i).lower (by decide))
    refine hh.weaken ?_ le_rfl
    rw [mul_comm _ C]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc

theorem next (h : VertexBound p θ C L v) (hc : 0 ≤ C)
    (hf : SpatialJet p z η (k+2) F D) (hk : k ≤ 8)
    (hη : 0 ≤ η) (ht : η ≤ θ) (a : Contraction I L) :
    SpatialJet p z (η/10) k (act v a F)
      (D * joinCost C * exp (-(η/10) * dist z (p a.1))) := by
  have hd := hf.nonneg
  have he : η/10 ≤ η := by linarith
  rcases a with ⟨i,_|j⟩
  · refine (((hf.part i).average 0).part i).weaken ?_ he
    refine (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) dist_nonneg))).trans ?_
    exact mul_le_mul (le_mul_of_one_le_right hd (joinCost_one hc))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg he) dist_nonneg))
      (exp_pos _).le (mul_nonneg hd (zero_le_one.trans (joinCost_one hc)))
  · have hv := (((h j (mem_range.mpr j.isLt) i).lower (show k ≤ 9 by omega)).weaken
      le_rfl (he.trans ht)).shift (by positivity) z
    have hg := (((hf.part i).average 0).lower (Nat.le_succ k)).weaken le_rfl he
    refine (hg.mul hv).weaken ?_ le_rfl
    dsimp only
    have ha : 2^k * C ≤ joinCost C := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) hc).trans
        (le_add_of_nonneg_left zero_le_one)
    have hb : -η * dist z (p i) + k * (η/10) * dist (p i) z ≤ -(η/10) * dist z (p i) := by
      rw [dist_comm (p i)]
      have hh := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ 8 by exact_mod_cast hk)
        (show 0 ≤ η * dist z (p i) by positivity)
      linarith [show 0 ≤ η * dist z (p i) by positivity]
    refine le_trans (le_of_eq ?_) (mul_le_mul (mul_le_mul_of_nonneg_left ha hd)
      (exp_le_exp.mpr hb) (exp_pos _).le (mul_nonneg hd (zero_le_one.trans (joinCost_one hc))))
    rw [exp_add]
    ring

end Contraction

namespace PairWord

omit [Fintype I] [DecidableEq I] in
def reach (p : I → Z) (z : Z) (w : PairWord I L n) := ∑ a, dist z (p (w a).1)

omit [Fintype I] [DecidableEq I] in
theorem reach_nonneg (p : I → Z) (z : Z) (w : PairWord I L n) :
    0 ≤ reach p z w := sum_nonneg fun _ _ => dist_nonneg

omit [Fintype I] [DecidableEq I] in
theorem reach_snoc (p : I → Z) (z : Z) (w : PairWord I L n) (a : Contraction I L) :
    reach p z (Fin.snoc w a : PairWord I L (n+1)) = reach p z w + dist z (p a.1) := by
  rw [reach,Fin.sum_univ_castSucc]
  simp [reach]

def rate (θ : ℝ) (n : ℕ) := θ / 10^n
def cost (C : ℝ) (n : ℕ) := C * joinCost C ^ n

theorem rate_pos (hθ : 0 < θ) (n : ℕ) : 0 < rate θ n := by unfold rate; positivity

theorem cost_nonneg (hc : 0 ≤ C) (n : ℕ) : 0 ≤ cost C n :=
  mul_nonneg hc (pow_nonneg (zero_le_one.trans (joinCost_one hc)) _)

theorem rate_anti (hθ : 0 ≤ θ) {a b : ℕ} (ha : a ≤ b) : rate θ b ≤ rate θ a :=
  div_le_div_of_nonneg_left hθ (by positivity) (pow_le_pow_right₀ (by norm_num) ha)

theorem estimate (h : VertexBound p θ C L v) (hc : 0 ≤ C) (hθ : 0 ≤ θ)
    {m : ℕ} (hm : m ∈ range L) (w : PairWord I L (n+1)) (hz : p (w 0).1 = z)
    (hk : k+2*n ≤ 8) :
    SpatialJet p z (rate θ n) k (act v (v m) w)
      (cost C (n+1) * exp (-rate θ n * reach p z w)) := by
  induction n generalizing k with
  | zero =>
    have he : reach p z w = 0 := by simp [reach,hz]
    have hf := (Contraction.first h hc hm (w 0)).lower (show k ≤ 8 by omega)
    rw [hz] at hf
    simpa [he,rate,cost,act,Fin.last] using hf
  | succ n ih =>
    let a := w (Fin.last (n+1))
    let q : PairWord I L (n+1) := Fin.init w
    have hh := ih q (show p (q 0).1 = z from hz) (k := k+2) (by omega)
    have hi : rate θ n ≤ θ := by simpa [rate] using rate_anti hθ (a := 0) (Nat.zero_le n)
    have hq := Contraction.next h hc hh (by omega) (by unfold rate; positivity) hi a
    have hu : rate θ n/10 = rate θ (n+1) := by rw [rate,rate,pow_succ,div_div]
    rw [hu] at hq
    have hw : (Fin.snoc q a : PairWord I L (n+1+1)) = w := Fin.snoc_init_self w
    rw [← hw,act_snoc,reach_snoc]
    refine hq.weaken ?_ le_rfl
    have hr := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (rate_anti hθ (Nat.le_succ n))) (reach_nonneg p z q))
    rw [mul_add,exp_add]
    have he : cost C (n+1+1) = cost C (n+1) * joinCost C := by rw [cost,cost,pow_succ _ (n+1),mul_assoc]
    rw [he,← mul_assoc, mul_right_comm (cost C (n+1)) _ (joinCost C)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
      (mul_nonneg (cost_nonneg hc _) (zero_le_one.trans (joinCost_one hc)))) (exp_pos _).le

end PairWord
end KS.Shell
