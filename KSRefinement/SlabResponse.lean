import KSRefinement.SlabMaxwell

/-!
# The convergent velocity correction on an infinite slab

The spatial norm may include an exponential weight. Every site has a
convergent series in the Banach space of continuous time curves. The
whole series converges in the product topology as well.
-/

noncomputable section
namespace KS.SlabTime
open Cover (Site)

variable {w : Site → ℝ} {A c : ℝ} {X Y : Velocity}

def term (c : ℝ) (X : Velocity) : ℕ → Velocity
  | 0 => X
  | n+1 => feedback c (term c X n)

def resolve (c : ℝ) (X : Velocity) : Velocity := ∑' n, term c X n

theorem term_le (hc : Short c) (hw : Weight w) (ha : 0 ≤ A) (hx : Bound w A X) (n : ℕ) :
    Bound w ((1/2:ℝ)^n * A) (term c X n) := by
  induction n with
  | zero => simpa [term]
  | succ n ih =>
    rw [term,show (1/2:ℝ)^(n+1) * A = ((1/2:ℝ)^n*A)/2 by ring]
    exact feedback_le hc hw (by positivity) ih

theorem series_sum (z : ℝ) : HasSum (fun n : ℕ => (1/2:ℝ)^n*z) (2*z) := by
  simpa only [show (1-(1/2:ℝ))⁻¹ = 2 by norm_num] using (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_right z

theorem series (hc : Short c) (hw : Weight w) (ha : 0 ≤ A) (hx : Bound w A X) :
    Summable (term c X) := by
  apply Pi.summable.mpr
  intro x
  apply Summable.of_norm_bounded (series_sum (A*w x)).summable
  intro n
  rw [← mul_assoc]
  exact term_le hc hw ha hx n x

theorem resolve_le (hc : Short c) (hw : Weight w) (ha : 0 ≤ A) (hx : Bound w A X) :
    Bound w (2*A) (resolve c X) := by
  intro x
  have hs := series hc hw ha hx
  have hn : Summable (fun n => ‖term c X n x‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (series_sum (A*w x)).summable
    intro n
    rw [← mul_assoc]
    exact term_le hc hw ha hx n x
  rw [resolve,Pi.tsum_apply hs,mul_assoc,← (series_sum (A*w x)).tsum_eq]
  refine (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum ?_ (series_sum (A*w x)).summable)
  intro n
  rw [← mul_assoc]
  exact term_le hc hw ha hx n x

theorem resolve_eq (hc : Short c) (hw : Weight w) (ha : 0 ≤ A) (hx : Bound w A X) :
    resolve c X = X + feedback c (resolve c X) := by
  have hs := series hc hw ha hx
  unfold resolve
  rw [hs.map_tsum _ (feedback_continuous _)]
  exact hs.tsum_eq_zero_add

theorem zero_response (c : ℝ) : resolve c 0 = 0 := by
  have h (n : ℕ) : term c 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [term,ih,map_zero]
  simp only [resolve,h,tsum_zero]

theorem response_unique (hc : Short c) (hw : Weight w) (ha : 0 ≤ A)
    (hx : Bound w A X) (he : X = feedback c X) : X = 0 := by
  have ht (n : ℕ) : term c X n = X := by
    induction n with
    | zero => rfl
    | succ n ih => rw [term,ih,← he]
  have hs := series hc hw ha hx
  funext x
  have hm := (Pi.summable.mp hs x).tendsto_atTop_zero
  simp only [ht] at hm
  exact tendsto_nhds_unique tendsto_const_nhds hm

def field (B : Flux) (E : Velocity) := B + integrate E
def source (c : ℝ) (B : Flux) (E : Velocity) := correction c (field B E)
def speed (c : ℝ) (B : Flux) (E : Velocity) := E + resolve c (source c B E)
def magnetic (c : ℝ) (B : Flux) (E : Velocity) := field B (speed c B E)

theorem speed_eq (hc : Short c) (hw : Weight w) (ha : 0 ≤ A)
    {B : Flux} {E : Velocity} (hx : Bound w A (source c B E)) :
    speed c B E = E + correction c (magnetic c B E) := by
  have hh := integrate_sub (speed c B E) E
  rw [speed,add_sub_cancel_left] at hh
  have he : correction c (magnetic c B E) - source c B E =
      feedback c (resolve c (source c B E)) := by
    rw [source,← correction_sub,magnetic,field,field,add_sub_add_left_eq_sub,
      speed,← hh]
    rfl
  exact congrArg (E+·) ((resolve_eq hc hw ha hx).trans (by
    rw [← he,add_sub_cancel]))

end KS.SlabTime
