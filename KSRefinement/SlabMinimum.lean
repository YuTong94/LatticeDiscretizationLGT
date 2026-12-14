import KSRefinement.SlabFinite

/-!
# The unique quadratic minimum for a coarse point input

A competitor is specified by its continuous time velocity at every
site. Its integral fixes the displacement. The magnetic field at
time t is the initial curl plus the spatial curl of the integrated
velocity. The proof includes all finite kinetic energy competitors.
-/

noncomputable section
namespace KS.SlabTime
open Cover (Site Edge)
open Finset

variable {N : ℕ} {c : ℝ} {V H : Velocity} {W : Flux}

def localAction (c : ℝ) (V : Velocity) (W : Flux) (x : Site) :=
  1 / (2*c) * (kinetic (V x).1 + kinetic (V x).2) + c/2 * kinetic (W x)

def action (c : ℝ) (V : Velocity) (W : Flux) := ∑' x, localAction c V W x

def feasible (N : ℕ) (c : ℝ) (a : Edge) (U : Velocity) :=
  squareSpeed U ∧ ∀ x, mean (U x).1 = face N c a x 0 1 ∧ mean (U x).2 = face N c a x 0 2

theorem diagonal (c : ℝ) (N : ℕ) (x : Site) (a : Edge) :
    density N c x a a = localAction c (electric N c a) (spatial N c a) x := by
  rw [density,Fin.sum_univ_three,show channel N c a x 2 = (electric N c a x).2 from rfl]
  norm_num [localAction,kinetic,pairing,channel,factor,show (2:Fin 3) ≠ 0 by decide]
  ring

theorem local_nonneg (hc : 0 < c) (V : Velocity) (W : Flux) (x : Site) :
    0 ≤ localAction c V W x :=
  add_nonneg (mul_nonneg (by positivity) (add_nonneg (kinetic_nonneg _) (kinetic_nonneg _)))
    (mul_nonneg (by positivity) (kinetic_nonneg _))

theorem local_zero (hc : 0 < c) {x : Site} (h : localAction c V W x = 0) : V x = 0 := by
  have he := kinetic_nonneg (V x).1
  have hf := kinetic_nonneg (V x).2
  have hz : kinetic (V x).1 + kinetic (V x).2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < 1 / (2*c))
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ c/2)
      (kinetic_nonneg (W x)))).trans h.le
  apply Prod.ext
  · by_contra hn
    exact not_lt_of_ge hz (add_pos_of_pos_of_nonneg (kinetic_pos hn) hf)
  by_contra hn
  exact not_lt_of_ge hz (add_pos_of_nonneg_of_pos he (kinetic_pos hn))

theorem action_sum (c : ℝ) (hv : squareSpeed V) (hw : Square W) :
    HasSum (localAction c V W) (action c V W) :=
  (Summable.add ((Summable.add hv.1 hv.2).mul_left (1/(2*c))) (Summable.mul_left (c/2) hw)).hasSum

theorem action_nonneg (hc : 0 < c) (V : Velocity) (W : Flux) : 0 ≤ action c V W :=
  tsum_nonneg (local_nonneg hc V W)

theorem action_zero (hc : 0 < c) (hv : squareSpeed V) (hw : Square W)
    (he : action c V W = 0) : V = 0 := by
  funext x
  apply local_zero hc (W := W)
  exact le_antisymm (((action_sum c hv hw).summable.le_tsum x
    (fun y _ => local_nonneg hc V W y)).trans he.le) (local_nonneg hc V W x)

theorem local_gap (hc : 0 < c) (V : Velocity) (W : Flux) (H : Velocity) (x : Site) :
    localAction c (V+H) (W + integrate H) x =
      localAction c V W x + localAction c H (integrate H) x + mixed c V W H x / c := by
  simp only [localAction,Pi.add_apply,Prod.fst_add,Prod.snd_add,kinetic_add,mixed]
  field_simp
  ring

theorem point_feasible (hc : Short c) (hN : 0 < N) (a : Edge) :
    feasible N c a (electric N c a) := by
  refine ⟨square_electric hc hN a,fun x => ?_⟩
  simpa only [electric,endpoint,mean_constant] using (local_data hc.1 hN a).mean_speed hc x

theorem feasible_field (hc : Short c) (hN : 0 < N) (a : Edge) (hv : feasible N c a V) :
    Square (field (base N c a) V) :=
  (square_of_bound hc.1 hN (base_bound hc.1 hN a)).add hv.1.integrate

theorem gap (hc : Short c) (hN : 0 < N) (a : Edge) (hv : feasible N c a V) :
    action c V (field (base N c a) V) =
      action c (electric N c a) (spatial N c a) +
        action c (V-electric N c a) (integrate (V-electric N c a)) := by
  let H := V - electric N c a
  have h0 := point_feasible hc hN a
  have hh : squareSpeed H := hv.1.sub h0.1
  have hf : fixedEnds H := by
    intro x
    simp only [H,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,mean_sub,(hv.2 x).1,(hv.2 x).2,
      (h0.2 x).1,(h0.2 x).2,sub_self,and_self]
  have hs : HasSum (mixed c (electric N c a) (spatial N c a) H) 0 :=
    stationary hc (local_data hc.1 hN a) (fun x => ⟨_,_,rfl⟩) (square_spatial hc hN a) hh hf
  have ha := ((action_sum c h0.1 (square_spatial hc hN a)).add
    (action_sum c hh hh.integrate)).add (hs.div_const c)
  rw [zero_div,add_zero] at ha
  refine (action_sum c hv.1 (feasible_field hc hN a hv)).unique (ha.congr_fun ?_)
  intro x
  have h₁ : electric N c a + H = V := add_sub_cancel _ _
  have h₂ : spatial N c a + integrate H = field (base N c a) V := by
    rw [← h₁,field,integrate_add,← add_assoc]
    rfl
  rw [← local_gap hc.1 _ _ _ _,h₁,h₂]

theorem minimum (hc : Short c) (hN : 0 < N) (a : Edge) (hv : feasible N c a V) :
    action c (electric N c a) (spatial N c a) ≤ action c V (field (base N c a) V) := by
  rw [gap hc hN a hv]
  exact le_add_of_nonneg_right (action_nonneg hc.1 _ _)

theorem unique (hc : Short c) (hN : 0 < N) (a : Edge) (hv : feasible N c a V)
    (he : action c V (field (base N c a) V) ≤ action c (electric N c a) (spatial N c a)) :
    V = electric N c a := by
  rw [gap hc hN a hv,add_le_iff_nonpos_right] at he
  have hh := hv.1.sub (square_electric hc hN a)
  exact sub_eq_zero.mp (action_zero hc.1 hh hh.integrate
    (le_antisymm he (action_nonneg hc.1 _ _)))

end KS.SlabTime
