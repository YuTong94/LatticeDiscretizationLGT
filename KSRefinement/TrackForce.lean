import KSRefinement.TrackPair

/-!
# The two neighboring staples and the projected acceleration

The staple is the sum of the two complementary paths in the
positive and negative perpendicular directions. The cubic
projection keeps the acceleration polynomial in ambient coordinates.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

def across (e : Link N) := e.2.rev

def up₁ (e : Link N) : Link N := (e.1,across e)
def up₂ (e : Link N) : Link N := (e.1 + axis (across e),e.2)
def up₃ (e : Link N) : Link N := (e.1 + axis e.2,across e)

def low₁ (e : Link N) : Link N := (e.1 - axis (across e),across e)
def low₂ (e : Link N) : Link N := (e.1 - axis (across e),e.2)
def low₃ (e : Link N) : Link N := (e.1 - axis (across e) + axis e.2,across e)

def staple {A : Type} [Mul A] [Add A] [Star A] (q : Link N → A) : Link N → A :=
  (q ∘ up₁) * (q ∘ up₂) * star (q ∘ up₃) + star (q ∘ low₁) * (q ∘ low₂) * (q ∘ low₃)

def projection {A : Type} [Ring A] [Star A] [Module ℝ A] (q z : A) :=
  (1/2:ℝ) • (z * star q * q - q * star z * q)

def force {A : Type} [Ring A] [Star A] [Module ℝ A] (q : Link N → A) :=
  projection q (staple q)

def acceleration (s : ℝ) (q v : Motion N) :=
  (-(1:ℝ)) • (v * star v * q) - s^2 • force q

theorem Pair.staple_bound (h : Pair Q H 2 1 d) :
    Pair (staple Q) (staple H) 16 24 d := by
  have h₁ := ((h.reindex up₁).mul (h.reindex up₂)).mul (h.reindex up₃).adj
  have h₂ := ((h.reindex low₁).adj.mul (h.reindex low₂)).mul (h.reindex low₃)
  have ht := h₁.add h₂
  norm_num at ht
  exact ht

theorem Pair.force_bound (h : Pair Q H 2 1 d) :
    Pair (force Q) (force H) 64 160 d := by
  have hz := h.staple_bound
  have ht := (((hz.mul h.adj).mul h).minus ((h.mul hz.adj).mul h)).scale
    (show |(1/2:ℝ)| ≤ 1/2 by rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)])
  norm_num at ht
  exact ht

set_option maxHeartbeats 600000 in
theorem accel_estimate (hq : Pair Q H 2 1 d) (hv : Pair P R (1/32) 1 d) (hd : 0 ≤ d)
    (hs : |s| ≤ 1/128) :
    Pair (acceleration s Q P) (acceleration s H R) (3/512) (1/4) d := by
  have h₁ := ((hv.mul hv.adj).mul hq).scale (show |-(1:ℝ)| ≤ 1 by norm_num)
  have h₂ := hq.force_bound.scale (show |s^2| ≤ (1/128:ℝ)^2 by
    rw [← sq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg s) hs 2)
  have ht := (h₁.minus h₂).enlarge (b' := 3/512) (c' := 1/4) hd (by norm_num) (by norm_num)
  exact ht

def rhs (X : Frame N) (s : ℝ) (P : Motion N) := acceleration s (position X P) P

def step (X Y : Frame N) (s : ℝ) (P : Motion N) := fix (Y-X) + green (rhs X s P)

theorem position_bound (hx : ‖X‖ ≤ 3/2) (hp : ‖P‖ ≤ 1/32) : ‖position X P‖ ≤ 2 :=
  (norm_add_le ..).trans (by linarith only [(fix_le _).trans hx,(int_le _).trans hp])

theorem rhs_estimate (hx : ‖X‖ ≤ 3/2) (hs : |s| ≤ 1/128) (hp : ‖P‖ ≤ 1/32)
    (hr : ‖R‖ ≤ 1/32) : Pair (rhs X s P) (rhs X s R) (3/512) (1/4) ‖P-R‖ := by
  exact accel_estimate
    ⟨position_bound hx hp,position_bound hx hr,
      by rw [one_mul]; exact position_sub X P R⟩ ⟨hp,hr,by rw [one_mul]⟩ (norm_nonneg _) hs

theorem step_le (hx : ‖X‖ ≤ 3/2) (hy : ‖Y-X‖ ≤ 1/128) (hs : |s| ≤ 1/128)
    (hp : ‖P‖ ≤ 1/32) : ‖step X Y s P‖ ≤ 5/256 := by
  refine (norm_add_le ..).trans ?_
  linarith only [(fix_le _).trans hy,green_le (rhs X s P),(rhs_estimate hx hs hp hp).left]

theorem step_sub (hx : ‖X‖ ≤ 3/2) (Y : Frame N) (hs : |s| ≤ 1/128)
    (hp : ‖P‖ ≤ 1/32) (hr : ‖R‖ ≤ 1/32) :
    ‖step X Y s P - step X Y s R‖ ≤ (1/2:ℝ)*‖P-R‖ := by
  rw [step,step,add_sub_add_left_eq_sub,← map_sub]
  refine (green_le _).trans ?_
  linarith only [(rhs_estimate hx hs hp hr).sub]

end KS.Microscopic.Path
