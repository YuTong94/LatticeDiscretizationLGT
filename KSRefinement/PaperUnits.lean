import KSRefinement.PaperTrace
import KSRefinement.WilsonPhysicalTime
import KSRefinement.SlabTrace

/-!
# Length units in the thermal observable

We use the same discrete vertices, links and contours. Dividing lengths
by L multiplies the Hamiltonian by L and divides the inverse temperature
by L. Spatial smoothing times scale by the square of the length unit.
-/

noncomputable section
namespace KS.Paper
open Wilson Hamiltonian Set MeasureTheory
variable {N : ℕ} [NeZero N] {G L a : ℝ}

/-- The electric term and the plaquette multiplier scale together. -/
theorem scaled_hamiltonian (hL : 0 < L) (f : Wave N) :
    H (G*L) (a/L) f = L • H G a f := by
  have he : G*L/2 = L*(G/2) := by ring
  have hm : 4 / (G*L*(a/L)^2) = L*(4/(G*a^2)) := by
    rw [div_pow,← mul_div_assoc,div_div_eq_mul_div]
    rw [show G*L*a^2 = (G*a^2)*L by ring,show 4*L^2 = L*4*L by ring,
      mul_div_mul_right _ _ hL.ne',mul_div_assoc]
  funext U
  rw [Pi.smul_apply,H,H,smul_add,smul_smul,smul_smul,he,hm,mul_assoc]

private theorem test_original (hL : 0 < L) {f : Wave N}
    (h : Test (G*L) (a/L) f) : Test G a f := by
  refine ⟨h.continuous,h.domain,?_⟩
  have hc : Continuous (L⁻¹ • H (G*L) (a/L) f) := h.image.const_smul L⁻¹
  rwa [scaled_hamiltonian hL,inv_smul_smul₀ hL.ne'] at hc

private theorem evolve_scaled (K : Heat N G a) (hL : 0 < L)
    (f : Wave N) (t : ℝ) (U : Config N) :
    evolve (fun s => K.kernel (L*s)) f t U = evolve K.kernel f (L*t) U := by
  simp [evolve,mul_eq_zero,hL.ne']

private theorem evolve_smul (K : Heat N G a) (c : ℝ) (f : Wave N) (t : ℝ) (U : Config N) :
    evolve K.kernel (c • f) t U = c • evolve K.kernel f t U := by
  by_cases ht : t = 0
  · simp [evolve,ht]
  simp only [evolve,ite_eq_right ht,Pi.smul_apply,mul_smul_comm,integral_smul]

/-- Change the clock on the continuous heat kernel, including the
right derivative at the identity semigroup element. -/
private def scaledHeat (K : Heat N G a) (hL : 0 < L) : Heat N (G*L) (a/L) where
  kernel t := K.kernel (L*t)
  continuous t ht := K.continuous _ (mul_pos hL ht)
  positive t ht := K.positive _ (mul_pos hL ht)
  symmetric t ht := K.symmetric _ (mul_pos hL ht)
  invariant t ht := K.invariant _ (mul_pos hL ht)
  generator f hf U t ht := by
    simp only [evolve_scaled K hL,scaled_hamiltonian hL,evolve_smul,← smul_neg]
    have hd : HasDerivWithinAt (fun s => L*s) L (Ici 0) t := by
      simpa using ((hasDerivAt_id' t).const_mul L).hasDerivWithinAt (s := Ici 0)
    exact (K.generator f (test_original hL hf) U _ (mul_nonneg hL.le ht)).scomp t hd
      (fun _ hs => mul_nonneg hL.le hs)

theorem scaled_kernel {b t : ℝ} (hL : 0 < L) (hG : 0 < G) (hb : b = a/L)
    (K : Heat N G a) (K' : Heat N (G*L) b) (ht : 0 < t) :
    K'.kernel t = K.kernel (L*t) := by
  subst b
  exact K'.unique (scaledHeat K hL) (mul_pos hG hL) ht

/-- Express the given physical data in units of the side of the torus. -/
def unitSquare (p : PhysicalParameters N) : PhysicalParameters N where
  L := 1
  a₀ := p.a₀/p.L
  β := p.β/p.L
  G := p.G*p.L
  length_pos := one_pos
  spacing_pos := div_pos p.spacing_pos p.length_pos
  beta_pos := div_pos p.beta_pos p.length_pos
  coupling_pos := mul_pos p.coupling_pos p.length_pos
  grid := by rw [one_div,inv_div,p.grid]

variable (p : PhysicalParameters N)

theorem scaled_spacing (n : ℕ) :
    (unitSquare p).a₀/2^n = (p.a₀/2^n)/p.L := div_right_comm ..

/-- Spacetime aspect, bare coupling and the logarithm in (P). -/
theorem scaled_parameters (T : ℕ) (n : ℕ) :
    (unitSquare p).aspect T = p.aspect T ∧
    (unitSquare p).G * ((unitSquare p).a₀/2^n) = p.G * (p.a₀/2^n) ∧
    Real.log ((unitSquare p).L / ((unitSquare p).a₀/2^n)) =
      Real.log (p.L / (p.a₀/2^n)) := by
  have h := p.length_pos.ne'
  rw [scaled_spacing]
  change p.β / p.L / (T * (p.a₀ / p.L)) = p.β / (T * p.a₀) ∧
    p.G*p.L * (p.a₀/2^n / p.L) = p.G*(p.a₀/2^n) ∧
    Real.log (1 / (p.a₀/2^n / p.L)) = _
  rw [← mul_div_assoc,div_div_div_cancel_right₀ h,mul_assoc,mul_div_cancel₀ _ h,one_div,inv_div]
  exact ⟨rfl,rfl,rfl⟩

theorem scaled_law (T : ℕ) [NeZero T] (n : ℕ) :
    (((unitSquare p).model.lattice T).laws n) = (p.model.lattice T).laws n := by
  let m := T * 2^n
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  have ht := div_pos (unitSquare p).beta_pos hm
  have ht' : p.L * ((unitSquare p).β / m) = p.β / m := by
    change p.L * (p.β/p.L / m) = _
    rw [← mul_div_assoc,mul_div_cancel₀ _ p.length_pos.ne']
  have hK := scaled_kernel p.length_pos p.coupling_pos (scaled_spacing p n)
    (p.model.heat n) ((unitSquare p).model.heat n) ht
  rw [ht'] at hK
  change ((unitSquare p).model.heat n).law m (unitSquare p).beta_pos =
    (p.model.heat n).law m p.beta_pos
  unfold Heat.law
  simp only [hK]

def scaledRectangle (r : Rectangle) : Rectangle :=
  { r with time := r.time/p.L^2, positive := div_pos r.positive (pow_pos p.length_pos _) }

theorem scaled_flow (n : ℕ) (U : Config (N*2^n)) {s : ℝ} (hs : 0 ≤ s) :
    (unitSquare p).model.flow n (s/p.L^2) U = p.model.flow n s U := by
  have h := WilsonHeat.flow_solves p.model n
  have h' := WilsonHeat.flow_solves (unitSquare p).model n
  let V := fun t => p.model.flow n (p.L^2*t) U
  have h₀ : (unitSquare p).model.flow n 0 U = V 0 := by
    rw [h'.initial]
    simp only [V,mul_zero,h.initial]
  have he : (unitSquare p).model.flow n (s/p.L^2) U = V (s/p.L^2) := by
    refine Energy.trajectory_unique ((unitSquare p).a₀/2^n)
      (fun t => (unitSquare p).model.flow n t U) V h₀ (h'.ode U) ?_
      (div_nonneg hs (sq_nonneg _))
    intro t ht
    have hd : HasDerivWithinAt (fun r => p.L^2*r) (p.L^2) (Ici 0) t := by
      simpa using ((hasDerivAt_id' t).const_mul (p.L^2)).hasDerivWithinAt (s := Ici 0)
    have hc := (h.ode U _ (mul_nonneg (sq_nonneg p.L) ht)).scomp t hd
      (fun _ hr => mul_nonneg (sq_nonneg p.L) hr)
    apply hc.congr_deriv
    have rate (x : ℝ) : p.L^2 * -(4/x^2) = -(4/(x/p.L)^2) := by
      rw [div_pow,div_div_eq_mul_div,mul_neg,← mul_div_assoc,mul_comm (p.L^2)]
    rw [smul_smul,scaled_spacing,rate]
    rfl
  simpa only [V,mul_div_cancel₀ _ (pow_ne_zero 2 p.length_pos.ne')] using he

theorem scaled_insertion (γ : List Rectangle) (n : ℕ) :
    (unitSquare p).model.insertion (γ.map (scaledRectangle p)) n =
      p.model.insertion γ n := by
  funext U
  simp only [Model.insertion,observable,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro r _
  change normalizedTrace (holonomy ((unitSquare p).model.flow n (r.time/p.L^2) U)
    (r.onMesh N n).path) = normalizedTrace
      (holonomy (p.model.flow n r.time U) (r.onMesh N n).path)
  rw [scaled_flow p n U r.positive.le]

/-- The correlation in units of the spatial side, with independent
basis choices for each of the four traces. -/
theorem scaled_thermal (γ : List Rectangle) (n : ℕ)
    (b d : Basis p n) (b' d' : Basis (unitSquare p) n) :
    thermal (unitSquare p) (γ.map (scaledRectangle p)) n b' d' =
      thermal p γ n b d := by
  rw [thermal_eq,thermal_eq,Model.euclidean _ 1,Model.euclidean _ 1,
    scaled_law p,scaled_insertion p]

end KS.Paper
