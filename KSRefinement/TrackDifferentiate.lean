import KSRefinement.TrackStationary

/-!
# Differentiating the action in a family of paths

Use differentiability in the continuous-function norm and evaluate
at one time to identify the derivative. The integration functional
can then be applied directly.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

open Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x : E}
  {A B C D : ℝ} {f g : E → Motion N} {a : E → ℝ}

variable {p : Data N} {v : ℝ → Motion N} {l : ℝ}

variable {q : ℝ → Motion N} {τ : ℝ → ℝ}

theorem track_deriv {F : ℝ → Track E} {d : Track E}
    (hf : DifferentiableAt ℝ F l)
    (he : ∀ t : Time, HasDerivAt (fun a => F a t) (d t) l) :
    HasDerivAt F d l := by
  have h : deriv F l = d := by
    apply ContinuousMap.ext
    intro t
    have hi := (ContinuousMap.evalCLM ℝ t).hasFDerivAt.comp_hasDerivAt l hf.hasDerivAt
    exact hi.unique (he t)
  rw [← h]
  exact hf.hasDerivAt

theorem time_deriv (h : HasDerivAt q Q l) (t : Time) :
    HasDerivAt (fun a => atTime t (q a)) (atTime t Q) l :=
  (atTime (N := N) t).hasFDerivAt.comp_hasDerivAt l h

theorem bond_deriv (h : HasDerivAt q Q l) (e : Link N) (t : Time) :
    HasDerivAt (fun a => q a e t) (Q e t) l :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link N => Quat) e).hasFDerivAt.comp_hasDerivAt
    l (time_deriv h t)

theorem tangent_deriv (h : HasDerivAt q H l) (hu : ∀ᶠ a in 𝓝 l, Unit (q a)) :
    Tangent (q l) H := by
  intro e t
  have hv := bond_deriv h e t
  have he : (fun a => ⟪q a e t,q a e t⟫) =ᶠ[𝓝 l] fun _ => (1:ℝ) := by
    filter_upwards [hu] with a ha
    rw [real_inner_self_eq_norm_sq,ha,one_pow]
  have hi := (hv.inner ℝ hv).unique ((hasDerivAt_const l (1:ℝ)).congr_of_eventuallyEq he)
  rw [real_inner_comm (q l e t) (H e t)] at hi
  linarith only [hi]

theorem kinetic_deriv (h : HasDerivAt v R l) :
    HasDerivAt (fun a => kinetic (v a)) ((2:ℝ) • pairing (v l) R) l := by
  have hc := (AtBound.identity (le_refl ‖v l‖) 1).smooth
  have hs : DifferentiableAt ℝ kinetic (v l) :=
    (pairing_smooth hc hc).differentiableAt (by norm_num)
  refine track_deriv (hs.comp l h.differentiableAt) fun t => ?_
  simp only [kinetic,pairing_at,ContinuousMap.smul_apply,innerSum,at_time,
    smul_eq_mul,mul_sum]
  refine HasDerivAt.sum fun e _ => ?_
  have hv := bond_deriv h e t
  have ht := hv.inner ℝ hv
  rw [real_inner_comm (v l e t) (R e t),← two_mul] at ht
  exact ht

theorem spatial_deriv (h : HasDerivAt q H l) :
    HasDerivAt (fun a => spatial (q a)) (-pairing (staple (q l)) H) l := by
  have hs : DifferentiableAt ℝ spatial (q l) :=
    (spatial_smooth (AtBound.identity (le_refl ‖q l‖) 1)).differentiableAt (by norm_num)
  refine track_deriv (hs.comp l h.differentiableAt) fun t => ?_
  simp only [spatial_at,ContinuousMap.neg_apply,pairing_at]
  exact magnetic_deriv (F := fun a => atTime t (q a)) (Y := atTime t H)
    fun e => bond_deriv h e t

theorem principal_deriv (hc : Critical (τ l) (q l) (v l))
    (hk : Moves H R) (ht : Tangent (q l) H)
    (hq : HasDerivAt q H l) (hv : HasDerivAt v R l) (hτ : HasDerivAt τ r l) :
    HasDerivAt (fun a => principal (τ a) (q a) (v a))
      (4 * (pairing (v l) H 1 - pairing (v l) H 0) +
        8 * τ l * r * mean (spatial (q l))) l := by
  have h1 := mean.hasFDerivAt.comp_hasDerivAt l (kinetic_deriv hv)
  have h2 := mean.hasFDerivAt.comp_hasDerivAt l (spatial_deriv hq)
  have he := (h1.const_mul 2).add (((hτ.pow 2).const_mul 4).mul h2)
  rw [map_smul,map_neg,smul_eq_mul] at he
  rw [← hc.first_variation hk ht]
  convert he using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Function.comp_apply]
  ring

end KS.Microscopic.Path
