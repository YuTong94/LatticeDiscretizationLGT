import KSRefinement.WilsonPicardError

/-!
# Closing the bootstrap for the physical Wilson flow

The weighted correction is zero at the initial endpoint. Before its
first possible crossing it controls the true chart, so that Duhamel's
formula applies to the moving gauge at every earlier time.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set Real
variable {K t u τ A : ℝ} {f g : Data N} {a : Vertex N}
variable {Y : ℝ → Data N}
open MeasureTheory
variable {V : ℝ → Config N}

theorem picard_split (hd : Forced Y (fun u => nonlinear (Y u)) (Icc 0 t))
    (ht : 0 ≤ t) (h₀ : Y 0 = f) :
    Y t - P N t f = secondFlow (stencil N) f t + error f Y t := by
  have hq := (stencil N).continuous.comp (P_cont f)
  rw [Function.comp_def] at hq
  have hh := hd.picard ht
  rw [h₀] at hh
  have he := picard_sub hd.forcing hq.continuousOn ht
  rw [hh,add_comm]
  exact (congrArg (· + secondFlow (stencil N) f t) he).trans
    (sub_add_cancel _ _) |>.symm

theorem Initial.improve (h : Initial f K) (ht : Short K t) (hb : Bootstrap f Y K t)
    (hd : Forced Y (fun u => nonlinear (Y u)) (Icc 0 t))
    (h₀ : Y 0 = f) (hp : 0 < t) (ha : step a) :
    weighted a t (Y t - P N t f) < K^4 := by
  have hk := h.scale.large
  have he := (h.H6 ht hb hd.continuous hp ha).trans
    (ht.small h.scale (by norm_num) (by norm_num))
  rw [picard_split hd ht.nn h₀]
  refine (weighted_add a ht.nn _ _).trans_lt
    ((add_le_add (h.prepared.second_bound ha hp ht.unit)
      ((weighted_le_para _ ht.nn ht.unit _).trans
        (mul_le_mul_of_nonneg_left he zero_le_two))).trans_lt ?_)
  have h₂ : 1 ≤ K^2 := one_le_pow₀ h.scale.one
  have h₄ := mul_le_mul_of_nonneg_right
    (show 2000 ≤ K^2 by nlinarith only [hk]) (sq_nonneg K)
  linarith only [h₂,h₄]

theorem Initial.forced (h : Initial f K) (ht : Short K t)
    (H : Framed V 0 0 τ) (hv : Evolves V ((N:ℝ)^2) 0) (hi : V 0 = links f) (htτ : t ≤ τ)
    (hb : Bootstrap f H.field K t) :
    Forced H.field (fun u => nonlinear (H.field u)) (Icc 0 t) := by
  have hs : Icc 0 t ⊆ Icc 0 τ := Icc_subset_Icc_right htτ
  refine ⟨(nonlinear_continuous N).comp_continuousOn ((H.continuous hv).mono hs),fun u hu => ?_⟩
  have h₀ : Inside (V 0) := by
    rw [hi]
    exact h.scale.chart.inside (h.mesh_small.start h.scale h.prepared)
  exact (H.parabolic hv (hs hu) (H.inside hv h.scale.chart h₀ (hs hu)
    (fun v hv' => h.chart ht hb (Icc_subset_Icc_right hu.2 hv')))).mono hs

theorem Initial.field_zero (h : Initial f K) (H : Framed V 0 0 τ) (hi : V 0 = links f) :
    H.field 0 = f := by
  rw [H.field_initial,hi,h.scale.chart.coord_links (h.mesh_small.start h.scale h.prepared)]

theorem Initial.bootstrap (h : Initial f K) (ht : Short K τ)
    (H : Framed V 0 0 τ) (hv : Evolves V ((N:ℝ)^2) 0) (hi : V 0 = links f) :
    Bootstrap f H.field K τ := by
  let F := fun t (a : Directions N) => weighted a.1 t (H.field t - P N t f)
  have hc (a : Directions N) : ContinuousOn (fun t => F t a) (Icc 0 τ) :=
    weighted_cont a.1 ((H.continuous hv).sub (P_cont f).continuousOn)
  have h₀ := h.field_zero H hi
  have hi₀ (a : Directions N) : F 0 a < K^4 := by
    unfold F
    rw [P_zero,h₀,sub_self,weighted_zero]
    exact pow_pos h.scale.pos _
  have hm (t : ℝ) (hu : t ∈ Ioc 0 τ) (hh : ∀ u ∈ Icc 0 t, ∀ a, F u a ≤ K^4)
      (a : Directions N) : F t a < K^4 := by
    have hb : Bootstrap f H.field K t := fun u hv _ ha => hh u hv ⟨_,ha⟩
    have hs := ht.mono hu.1.le hu.2
    exact h.improve hs hb (h.forced hs H hv hi hu.2 hb) h₀ hu.1 a.2
  exact fun t hu a ha => (finite_barrier hc hi₀ hm t hu ⟨a,ha⟩).le

end KS.SpatialFlow.Local
