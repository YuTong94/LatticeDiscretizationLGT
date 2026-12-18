import KSRefinement.TrackNeighborhood

/-!
# Exponential locality of the exact characteristics

Truncating at one quarter of the matching radius leaves half the
radius for the output. The geometric error of the iteration is
uniform in both lattice periods.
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

def pathRate := log 2 / 4

theorem pathRate_pos : 0 < pathRate := div_pos (log_pos (by norm_num)) (by norm_num)

theorem truncation_cost (R : ℝ) :
    (1/2:ℝ)^⌊R/4⌋₊ ≤ 2 * exp (-pathRate * R) := by
  have hh : 1/2 = exp (-log 2) := by rw [exp_neg,exp_log (by norm_num),one_div]
  have he : 2 = exp (log 2) := (exp_log (by norm_num)).symm
  rw [hh,← exp_natCast_mul,he,← exp_add]
  refine exp_le_exp.mpr ?_
  rw [← he]
  unfold pathRate
  linarith only [mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (R/4))
    (log_pos (by norm_num : (1:ℝ) < 2))]

theorem Within.truncation (h : Within p) (R : ℝ) (e : Link N) :
    ‖iterate ⌊R/4⌋₊ p e - run p e‖ ≤ exp (-pathRate * R) / 16 := by
  have hh := ((Window.solves h).iterate h ⌊R/4⌋₊).2
  refine (norm_le_pi_norm (iterate ⌊R/4⌋₊ p - run p) e).trans (hh.trans ?_)
  exact (mul_le_mul_of_nonneg_right (truncation_cost R) (by norm_num : (0:ℝ) ≤ 1/32)).trans_eq
    (by ring)

def NearField {E : Type} [NormedAddCommGroup E] (x : Vertex N) (y : Vertex M) (R δ : ℝ)
    (f : Link N → E) (g : Link M → E) :=
  ∀ a : Plane, ‖a‖ ≤ R → ∀ i, ‖f (advance x a,i) - g (advance y a,i)‖ ≤ δ

structure NearData (x : Vertex N) (y : Vertex M) (R δ : ℝ) (p : Data N) (q : Data M) : Prop where
  initial : NearField x y R δ p.1 q.1
  final : NearField x y R δ p.2.1 q.2.1
  time : p.2.2 = q.2.2

omit [NeZero N] [NeZero M] in
theorem NearField.center {E : Type} [NormedAddCommGroup E] {f : Link N → E} {g : Link M → E}
    (h : NearField x y R D f g) (hr : 0 ≤ R) (i : Fin 2) : ‖f (x,i)-g (y,i)‖ ≤ D := by
  simpa only [advance_zero] using h 0 (by rwa [norm_zero]) i

namespace Match

theorem velocity (h : Match x y R p q) (hp : Within p) (hq : Within q) (hr : 0 ≤ R) :
    NearField x y (R/2) (exp (-pathRate * R)) (run p) (run q) := by
  have hi := h.iterates ⌊R/4⌋₊ (r := R/2) (by
    linarith only [Nat.floor_le (show 0 ≤ R/4 by positivity)])
  intro a ha i
  have ha₁ := hp.truncation R (advance x a,i)
  have ha₂ := hq.truncation R (advance y a,i)
  rw [hi a ha i,norm_sub_rev] at ha₁
  exact (norm_sub_le_norm_sub_add_norm_sub _ (iterate ⌊R/4⌋₊ q (advance y a,i)) _).trans
    (by linarith only [ha₁,ha₂,exp_pos (-pathRate * R)])

theorem location (h : Match x y R p q) (hp : Within p) (hq : Within q) (hr : 0 ≤ R) :
    NearField x y (R/2) (exp (-pathRate * R)) (move p) (move q) := by
  intro a ha i
  simp only [move,position,Pi.add_apply,fix_eq,int_eq,h.initial a (ha.trans (by linarith)) i,
    add_sub_add_left_eq_sub,← map_sub]
  exact (J_le _).trans (h.velocity hp hq hr a ha i)

theorem pull_near (h : Match x y R p q) (hp : Within p) (hq : Within q) (hr : 0 ≤ R)
    (t : Time) :
    NearData x y (R/2) (exp (-pathRate * R)) (pull p t) (pull q t) := by
  rw [pull_at,pull_at]
  refine ⟨fun a ha i => ?_,fun a ha i => ?_,congrArg (fun r => t.val*r) h.time⟩
  · simp only [h.initial a (ha.trans (by linarith)) i,sub_self,norm_zero]
    exact (exp_pos _).le
  exact ((move p (advance x a,i) - move q (advance y a,i)).norm_coe_le_norm t).trans
    (h.location hp hq hr a ha i)

theorem rate_near (h : Match x y R p q) (hp : Within p) (hq : Within q) (hr : 0 ≤ R)
    (t : Time) :
    NearData x y (R/2) (exp (-pathRate * R)) (raySpeed p t) (raySpeed q t) := by
  rw [raySpeed_at,raySpeed_at]
  refine ⟨fun a ha i => ?_,fun a ha i => ?_,h.time⟩
  · simp only [Pi.zero_apply,sub_self,norm_zero]
    exact (exp_pos _).le
  exact ((run p (advance x a,i) - run q (advance y a,i)).norm_coe_le_norm t).trans
    (h.velocity hp hq hr a ha i)

end Match

end KS.Microscopic.Path
