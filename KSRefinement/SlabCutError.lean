import KSRefinement.UniformTime

/-!
# A cutoff density in the domain of the physical Hamiltonian

The candidate is an exponential with a time-independent cutoff.
We require the logarithmic residual only where the cutoff is nonzero.
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}

variable {f g : Config N → ℝ} {e : Link N} {j : Fin 3}

variable {χ : Config N → ℝ} {L Y : ℝ → Config N → ℝ}

structure LogTime (L Y : ℝ → Config N → ℝ) : Prop where
  spatial : ∀ s, Regular (L s)
  slope : ∀ s, Continuous (Y s)
  joint : ∀ s, 0 < s → ∀ W,
    ContinuousAt (uncurry L) (s,W) ∧ ContinuousAt (uncurry Y) (s,W)
  derivative : ∀ s, 0 < s → ∀ W, HasDerivAt (fun r => L r W) (Y s W) s

namespace LogTime
variable (k : LogTime L Y) (h : Regular χ)
include k h

def wave (s : ℝ) : CF N := complexify (h.mul (k.spatial s).exp).cont

def slopeWave (s : ℝ) : CF N := complexify
  ((h.mul (k.spatial s).exp).cont.mul (k.slope s))

omit [NeZero N] in
theorem wave_re (s : ℝ) (W : Config N) : (k.wave h s W).re = χ W * exp (L s W) := rfl

omit [NeZero N] in
theorem wave_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (k.wave h) (k.slopeWave h s) s := by
  apply uniform_time_derivative
  · intro W
    exact Complex.continuous_ofReal.continuousAt.comp
      (((h.cont.comp continuous_snd).continuousAt.mul (k.joint s hs W).1.rexp).mul
        (k.joint s hs W).2)
  filter_upwards [lt_mem_nhds hs] with r hr
  intro W
  have hd := ((k.derivative r hr W).exp.const_mul (χ W)).ofReal_comp
  rw [← mul_assoc] at hd
  exact hd

omit [NeZero N] in
theorem continuous : ContinuousOn (k.wave h) (Ioc 0 t) :=
  fun _ hs => (k.wave_deriv h hs.1).continuousAt.continuousWithinAt

theorem error {U : Config N} {s A : ℝ} (G a : ℝ)
    (hn : ∀ W, 0 ≤ χ W)
    (hb : ∀ W, χ W ≠ 0 → |logarithmic G a (L s) (Y s) W| ≤ (Micro.edges N:ℝ) * C)
    (he : ∀ (e : Link N) V W, Axial.cost ((U e.1 e.2)⁻¹ * W e.1 e.2) ≤ r →
      |cutoffTerm G χ (L s) e V| ≤ A * (χ (Hamiltonian.Poly.Bond.take e V W) *
        exp (L s (Hamiltonian.Poly.Bond.take e V W)))) :
    ∃ v : CF N, Graph G a (k.wave h s) v ∧
      Nonempty (LocalError U (fun W => (k.wave h s W).re)
        (fun W => (k.slopeWave h s W).re + (v W).re) r C A) := by
  refine ⟨_,(h.mul (k.spatial s).exp).graph G a,
    ⟨⟨fun e W => |cutoffTerm G χ (L s) e W|,
      fun e => (cutoffTerm_cont h (k.spatial s) G e).abs,fun e W => abs_nonneg _,?_,he⟩⟩⟩
  intro W
  let F := χ * fun V => exp (L s V)
  change |F W * Y s W + operator G a F W| ≤ (Micro.edges N:ℝ) * C * F W + _
  have hp : 0 ≤ F W := mul_nonneg (hn _) (exp_pos _).le
  have hl := cutoff_operator h (k.spatial s) G a (Y s) W
  dsimp only at hl
  unfold F
  rw [hl]
  refine (abs_add_le ..).trans (add_le_add ?_ (abs_sum_le_sum_abs _ _))
  rw [abs_mul,abs_of_nonneg hp,mul_comm]
  by_cases hw : χ W = 0
  · simp [F,hw]
  exact mul_le_mul_of_nonneg_right (hb W hw) hp

theorem build {U V : Config N} {A δ : ℝ} (G a : ℝ)
    (h₀ : StartsAt (k.wave h) V)
    (hn : ∀ W, 0 ≤ χ W) (hu : χ U = 1)
    (hb : ∀ s ∈ Ioo 0 t, ∀ W, χ W ≠ 0 →
      |logarithmic G a (L s) (Y s) W| ≤ (Micro.edges N:ℝ) * (C*G*(G*t)^4))
    (he : ∀ s ∈ Ioo 0 t, ∀ (e : Link N) W Z, Axial.cost ((U e.1 e.2)⁻¹ * Z e.1 e.2) ≤ r →
      |cutoffTerm G χ (L s) e W| ≤ (A * exp (-(2*δ)/(G*s))) *
        (χ (Bond.take e W Z) * exp (L s (Bond.take e W Z)))) :
    Nonempty (Approximation G a t U V (exp (L t U)) C A δ r) := by
  refine ⟨⟨k.wave h,h₀,by rw [k.wave_re,hu,one_mul],k.continuous h,?_,?_⟩⟩
  · exact fun _ _ W => mul_nonneg (hn W) (exp_pos _).le
  intro s hs
  obtain ⟨v,hv,hy⟩ := k.error h G a hn (hb s hs) (he s hs)
  exact ⟨_,v,k.wave_deriv h hs.1,hv,hy⟩

end LogTime
end KS.Microscopic
