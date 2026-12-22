import KSRefinement.WilsonShortTime

/-!
# The time-integrable nonlinear forcing

The difference from the quadratic source of the linear heat trajectory
has exponent -159/200. Both terms containing a difference and the cubic
remainder have this same exponent.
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

structure Initial (f : Data N) (K : ℝ) : Prop where
  scale : Scale K
  mesh_small : Short K (mesh N)
  prepared : Prepared (stencil N) f K

def Bootstrap (f : Data N) (Y : ℝ → Data N) (K t : ℝ) : Prop :=
  ∀ u ∈ Icc 0 t, SmallCorrection (Y u - P N u f) u (K^4)

theorem Initial.chart (h : Initial f K) (ht : Short K t) (hb : Bootstrap f Y K t)
    (hu : u ∈ Icc 0 t) : mesh N * ‖Y u‖ ≤ K⁻¹ :=
  h.mesh_small.physical h.scale hu.1 (hb _ hu) (prepared_mesh h.prepared hu.1 (hu.2.trans ht.unit))

theorem Initial.value (h : Initial f K) (ht : Short K t) (hb : Bootstrap f Y K t)
    (hu : u ∈ Ioc 0 t) : ‖Y u‖ ≤ K^2*u^(-53/200:ℝ) :=
  (ht.mono hu.1.le hu.2).correction h.scale hu.1 (hb _ ⟨hu.1.le,hu.2⟩)
    (h.prepared.value hu.1 (hu.2.trans ht.unit))

theorem Initial.gradient (h : Initial f K) (ht : Short K t) (hb : Bootstrap f Y K t)
    (hu : u ∈ Ioc 0 t) : Slope (Y u) (K^2*u^(-153/200:ℝ)) :=
  (ht.mono hu.1.le hu.2).gradient h.scale hu.1 (hb _ ⟨hu.1.le,hu.2⟩)
    (fun _ ha => h.prepared.gradient hu.1 (hu.2.trans ht.unit) ha)

set_option maxHeartbeats 600000 in
private theorem combine (k : Scale K) (hu : 0 < u) :
    K * (K^2*u^(-53/200:ℝ) * (K^4*u^(-53/100:ℝ)) +
        K^4*u^(-3/100:ℝ) * (2*K*u^(-153/200:ℝ))) + K*(K^2*u^(-53/200:ℝ))^3 ≤
      K^8 * u^(-159/200:ℝ) := by
  rw [mul_mul_mul_comm (K^2),mul_mul_mul_comm (K^4) (u^(-3/100:ℝ)),mul_pow (K^2),
    ← Real.rpow_add hu,← Real.rpow_add hu,← Real.rpow_mul_natCast hu.le]
  rw [show (-53/200:ℝ)+(-53/100) = -159/200 by norm_num,
    show (-3/100:ℝ)+(-153/200) = -159/200 by norm_num,
    show (-53/200:ℝ)*(↑(3:ℕ)) = -159/200 by norm_num]
  have hh : 2*K^7 + 2*K^6 ≤ K^8 := by
    have h₁ : K^6 ≤ K^7 := pow_le_pow_right₀ k.one (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right (show 4 ≤ K by linarith only [k.large])
      (pow_nonneg k.pos.le 7)
    linarith only [h₁,h₂]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hu.le (-159/200)))
  exact le_of_eq (by ring)

def forcing (f : Data N) (Y : ℝ → Data N) (t : ℝ) :=
  nonlinear (Y t) - (stencil N).eval (P N t f)

theorem forcing_continuous (f : Data N) {s : Set ℝ} (h : ContinuousOn Y s) :
    ContinuousOn (forcing f Y) s := by
  unfold forcing
  apply ContinuousOn.fun_sub
  · exact (nonlinear_continuous N).comp_continuousOn h
  have hc := (stencil N).continuous.comp (P_cont f)
  rw [Function.comp_def] at hc
  exact hc.continuousOn

theorem Initial.forcing_bound (h : Initial f K) (ht : Short K t) (hb : Bootstrap f Y K t)
    (hu : u ∈ Ioo 0 t) : ‖forcing f Y u‖ ≤ K^8 * u^(-159/200:ℝ) := by
  have hp := h.scale.pos
  have h₀ := hu.1
  have he := h.chart ht hb (Ioo_subset_Icc_self hu)
  have hc := hb _ (Ioo_subset_Icc_self hu)
  have hg : Slope (P N u f) (2*K*u^(-153/200:ℝ)) :=
    fun _ ha => h.prepared.gradient hu.1 (hu.2.le.trans ht.unit) ha
  refine (h.scale.smooth.quadratic_compare (he.trans h.scale.chart.unit)
    hg (hc.gradient hu.1)).trans (le_trans ?_ (combine h.scale hu.1))
  have hv := h.value ht hb (Ioo_subset_Ioc_self hu)
  have hh := hc.value hu.1
  have hm := h.scale.stencil_mass
  gcongr

def error (f : Data N) (Y : ℝ → Data N) (t : ℝ) := Flow.picard (P N) (forcing f Y) t

theorem Initial.H6 (h : Initial f K) (ht : Short K t) (hb : Bootstrap f Y K t)
    (hc : ContinuousOn Y (Icc 0 t)) (hp : 0 < t) (ha : step a) :
    para a t (error f Y t) ≤ K^9 * t^(41/200:ℝ) := by
  have he := Flow.H6 (P_contraction N) (heatDerivative ha) (by norm_num) hp ht.unit
    (by positivity : 0 ≤ K^8) (conv_measurable (forcing_continuous f hc))
    (fun _ hu => h.forcing_bound ht hb hu)
  refine he.trans ?_
  have hh := mul_le_mul_of_nonneg_right h.scale.large
    (show 0 ≤ K^8 * t^(41/200:ℝ) by positivity)
  linarith only [hh,show 0 ≤ K^8 * t^(41/200:ℝ) by positivity]

end KS.SpatialFlow.Local
