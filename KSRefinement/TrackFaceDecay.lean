import KSRefinement.TrackLayerLocal

/-!
# Spatial locality of the smooth phase correction
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Filter Topology Set Real Finset Metric Function Decay Smooth
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N M : ℕ} [NeZero N] [NeZero M] {x z : Vertex N} {y w : Vertex M}
  {p : Data N} {q : Data M} {R r s t A B C D η θ β : ℝ} {n k : ℕ}
  {e l : Link N} {i : Fin 2} {j : Fin 3}
variable {a b : Plane}
variable {F G : SiteFn}

theorem product_change {E : Type} [NormedRing E] {a b c d : E}
    (ha : ‖a‖ ≤ A) (hd : ‖d‖ ≤ A) (hab : ‖a-b‖ ≤ B) (hcd : ‖c-d‖ ≤ B) :
    ‖a*c-b*d‖ ≤ 2*A*B := by
  have hA := (norm_nonneg _).trans ha
  have hB := (norm_nonneg _).trans hab
  rw [show a*c-b*d = a*(c-d)+(a-b)*d by noncomm_ring]
  exact (norm_add_le ..).trans ((add_le_add
    ((norm_mul_le ..).trans (mul_le_mul ha hcd (norm_nonneg _) hA))
    ((norm_mul_le ..).trans (mul_le_mul hab hd (norm_nonneg _) hB))).trans_eq (by ring))

theorem Within.link_bound (hp : Within p) (e : Link N) : ‖move p e‖ ≤ 2 :=
  (norm_le_pi_norm (move p) e).trans (position_bound hp.base.le hp.small.le)

theorem Within.pair_bound (hp : Within p) (e l : Link N) :
    ‖move p e * move p l‖ ≤ 4 :=
  (norm_mul_le ..).trans ((mul_le_mul (hp.link_bound _) (hp.link_bound _)
    (norm_nonneg _) zero_le_two).trans_eq (by norm_num))

def planeCost := 4 * exp (pathRate * 2)

theorem planeCost_lower : 1 ≤ planeCost := by
  have hh := Real.one_le_exp (show 0 ≤ pathRate*2 by have := pathRate_pos; positivity)
  unfold planeCost
  linarith only [hh]

theorem Match.local_move (h : Match x y R p q) (hp : Within p) (hq : Within q)
    (hr : 0 ≤ R) :
    NearField x y 1 (planeCost * exp (-pathRate * R)) (move p) (move q) := by
  intro a ha i
  by_cases hR : 2 ≤ R
  · exact (h.location hp hq hr a (by linarith) i).trans
      (le_mul_of_one_le_left (exp_pos _).le planeCost_lower)
  have hu : 1 ≤ exp (pathRate*2 + -pathRate*R) :=
    Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hR) pathRate_pos.le])
  rw [planeCost,mul_assoc,← exp_add]
  exact (norm_sub_le ..).trans ((add_le_add (hp.link_bound _) (hq.link_bound _)).trans
    (by linarith only [hu]))

theorem Match.face_change (h : Match x y R p q) (hp : Within p) (hq : Within q)
    (hr : 0 ≤ R) :
    ‖square (move p) x - square (move q) y‖ ≤ 32*planeCost*exp (-pathRate*R) := by
  let D := planeCost * exp (-pathRate * R)
  have hm := h.local_move hp hq hr
  have he (i j : Fin 2) :
      ‖move p (x,i) * move p (x+axis i,j) - move q (y,i) * move q (y+axis i,j)‖ ≤ 2*2*D := by
    apply product_change (hp.link_bound _) (hq.link_bound _) (hm.center zero_le_one i)
    rw [← advance_along,← advance_along]
    exact hm _ (along_norm i).le j
  rw [square,square,sub_sub_sub_cancel_left,norm_sub_rev,dot_rep,dot_rep,← map_sub]
  refine (realCurve_le _).trans ?_
  have hb : ‖starCurve (face (move q) y).2‖ ≤ 4 :=
    (norm_star _).le.trans (hq.pair_bound _ _)
  have hd : ‖starCurve (face (move p) x).2 - starCurve (face (move q) y).2‖ ≤ 2*2*D := by
    rw [← map_sub]
    exact (norm_star _).le.trans (he 1 0)
  exact (product_change (hp.pair_bound _ _) hb (he 0 1) hd).trans_eq (by unfold D; ring)

theorem Match.dilated (h : Match x y R p q) (u : Time) :
    Match x y R (dilate p u) (dilate q u) := by
  rw [dilate_at,dilate_at]
  exact ⟨h.initial,h.final,congrArg (fun s => u.val * s) h.time⟩

theorem Match.correction_change (h : Match x y R p q) (hp : Within p) (hq : Within q)
    (hr : 0 ≤ R) :
    |faceTerm x p - faceTerm y q| ≤ 256*planeCost*exp (-pathRate*R) := by
  have hc := planeCost_lower
  have hd : 0 < planeCost := by linarith
  rw [faceTerm,faceTerm,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8),
    ← map_sub,← mul_sub,← Real.norm_eq_abs]
  have he : 256*planeCost*exp (-pathRate*R) = 8 * (32*planeCost*exp (-pathRate*R)) := by ring
  rw [he]
  refine mul_le_mul_of_nonneg_left ((mean_le _).trans ((norm_mul_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (weight_le 1)).trans ?_))) (by norm_num)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun u => ?_
  rw [ContinuousMap.sub_apply,(hp.face_along 0 x).eval,(hq.face_along 0 y).eval,
    faceMean,faceMean,← map_sub]
  exact (mean_le _).trans ((h.dilated u).face_change (hp.dilated u) (hq.dilated u) hr)

end KS.Microscopic.Path
