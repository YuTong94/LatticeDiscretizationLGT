import KSRefinement.SlabSeed

/-!
# The microscopic law comparison from real transport and rooted coefficients

The aspect threshold is chosen before the microscopic level. It depends
only on the chart radius and the uniform bounds.
-/
noncomputable section
namespace KS.Microscopic.WKB
open Wilson Energy Real MeasureTheory Function Filter Topology Finset
open Tile Trial Block Hamiltonian.Poly Cube
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T : ℕ} [NeZero N] [NeZero T] {G a c t r D C b δ d H μ : ℝ}
  {p : PhysicalParameters N} {v : Jets}

def Uniform (p : PhysicalParameters N) (T : ℕ) (d D : ℝ) (P : Mesh N) : Prop :=
  ∀ᶠ i in atTop, ∀ V, ∃ A Y, (P i V).Bounds V 4 D d (p.aspect T) A Y

theorem small_time (p : PhysicalParameters N) (T : ℕ) [NeZero T]
    (hd : 0 ≤ D) (hδ : 0 < δ) (hc : D*(p.aspect T)^2 ≤ δ/2) :
    ∀ᶠ i : ℕ in atTop, let z := p.G * ((p.a₀/2^i)*p.aspect T); z ≤ 1 ∧ D*(p.aspect T)^2 + 5*D*z ≤ δ := by
  have hp := p.aspect_pos T
  obtain ⟨m,hm⟩ := small_coupling N (p.G*p.L)
    (show 0 < min 1 (δ/2/(1+5*D)) / p.aspect T by positivity)
  filter_upwards [eventually_ge_atTop m] with i hi
  have hh := (le_div_iff₀ hp).mp (hm i hi)
  rw [localCoupling,p.coupling_at,mul_assoc] at hh
  have hg := p.coupling_pos
  have ha := p.spacing_pos
  have he := (le_div_iff₀ (by positivity : 0 < 1+5*D)).mp (le_min_iff.mp hh).2
  exact ⟨(le_min_iff.mp hh).1,by
    linarith only [he,hc,show 0 ≤ p.G * ((p.a₀/2^i)*p.aspect T) by positivity]⟩

theorem start_of_width {P : Mesh N} (hw : LinkBox d) (hd : 0 ≤ D)
    (w : Collar.Width d b r δ) (hc : D*(p.aspect T)^2 ≤ δ/2)
    (hs : 16*(p.aspect T)^2 ≤ δ) (hm : 0 < μ) (hu : Uniform p T d D P)
    (he : Identified p T μ v P) : Start p T μ v := by
  obtain ⟨K,hk,hK⟩ := Collar.bound b
  have hC : 0 ≤ Slab.residualConstant 4 (loss D) := by
    have := loss_nonneg hd
    unfold Slab.residualConstant
    positivity
  refine Start.of_local hm (weights p T d P) w.radius hC
    (Collar.price_nonneg p.coupling_pos hk (show 0 ≤ 6*D by positivity) w.loss)
    w.loss w.radius hs ?_ (he.log_error hm d)
  filter_upwards [hu,small_time p T hd w.loss hc] with i hi ht
  exact Fields.test hw w p.coupling_pos (div_pos p.spacing_pos (by positivity)) hd hk hK
    ht.1 ht.2 hi

theorem start (hw : LinkBox d) (hd : 0 ≤ D) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {N T : ℕ} [NeZero N] [NeZero T] {p : PhysicalParameters N}
      {μ : ℝ} {v : Jets} {P : Mesh N}, p.aspect T ≤ c₀ → 0 < μ → Uniform p T d D P →
        Identified p T μ v P → Start p T μ v := by
  obtain ⟨b,r,δ,w⟩ := Collar.choose hw.pos
  have hl := w.loss
  refine ⟨min 1 (δ / (2*(16+D))),by positivity,?_⟩
  intro N T _ _ p μ v P hp hm hu he
  have hc := p.aspect_pos T
  have ha := (le_div_iff₀ (by positivity : 0 < 2*(16+D))).mp (le_min_iff.mp hp).2
  have hh : (p.aspect T)^2 ≤ p.aspect T := by nlinarith [(le_min_iff.mp hp).1]
  have hf := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(16+D) by positivity)
  have hx := mul_nonneg hd (sq_nonneg (p.aspect T))
  exact start_of_width hw hd w (by linarith only [ha,hf,sq_nonneg (p.aspect T)])
    (by linarith only [ha,hf,hx,hl]) hm hu he

end KS.Microscopic.WKB
