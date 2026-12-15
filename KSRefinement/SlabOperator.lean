import KSRefinement.SlabCalculus

/-!
# The real operator and the linkwise cutoff terms

The operator is exactly the one appearing in the physical graph.
The last identity separates the logarithmic transport residual from
the derivatives of the fixed cutoff.
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}

variable {f g : Config N → ℝ} {e : Link N} {j : Fin 3}

def complexify {f : Config N → ℝ} (hc : Continuous f) : CF N :=
  ⟨fun U => (f U : ℂ),Complex.continuous_ofReal.comp hc⟩

omit [NeZero N] in
@[simp] theorem complexify_apply (hc : Continuous f) (U : Config N) :
    complexify hc U = (f U : ℂ) := rfl

theorem Regular.op_cont (h : Regular f) (G a : ℝ) : Continuous (operator G a f) :=
  (continuous_const.mul (continuous_finset_sum _ fun e _ =>
    continuous_finset_sum _ fun j _ => h.second e j)).add ((potential_cont _ _).mul h.cont)

omit [NeZero N] in
theorem Regular.first_complex (h : Regular f) (e : Link N) (j : Fin 3) :
    Hamiltonian.D e j (complexify h.cont) = fun U => (diff e j f U : ℂ) :=
  funext fun U => (h.at_zero e j U).ofReal_comp.deriv

omit [NeZero N] in
theorem Regular.second_complex (h : Regular f) (e : Link N) (j : Fin 3) (U : Config N) :
    Hamiltonian.D e j (Hamiltonian.D e j (complexify h.cont)) U =
      (diff e j (diff e j f) U : ℂ) := by
  rw [h.first_complex]
  exact (h.twice e j U).ofReal_comp.deriv

theorem Regular.graph (h : Regular f) (G a : ℝ) :
    Graph G a (complexify h.cont) (complexify (h.op_cont G a)) := by
  constructor
  · intro e j U
    refine ⟨(h.at_zero e j U).ofReal_comp.differentiableAt,?_⟩
    rw [h.first_complex]
    exact (h.twice e j U).ofReal_comp.differentiableAt
  funext U
  simp only [Hamiltonian.H,Hamiltonian.casimir,h.second_complex,complexify_apply,operator,lap,
    Complex.real_smul,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_sum,sum_neg_distrib,potential]
  ring

def logarithmic (G a : ℝ) (L dL : Config N → ℝ) (U : Config N) :=
  dL U + potential G a U - G/2 * (lap L U + pairing L L U)

def cutoffTerm (G : ℝ) (χ L : Config N → ℝ) (e : Link N) (U : Config N) :=
  -(G/2) * Real.exp (L U) *
    ∑ j, (diff e j (diff e j χ) U + 2 * (diff e j χ U * diff e j L U))

omit [NeZero N] in
theorem cutoffTerm_cont {χ L : Config N → ℝ} (h : Regular χ) (k : Regular L)
    (G : ℝ) (e : Link N) : Continuous (cutoffTerm G χ L e) :=
  (continuous_const.mul k.cont.rexp).mul (continuous_finset_sum _ fun j _ =>
    (h.second e j).add (continuous_const.mul ((h.first e j).mul (k.first e j))))

theorem cutoff_operator {χ L : Config N → ℝ} (h : Regular χ) (k : Regular L)
    (G a : ℝ) (dL : Config N → ℝ) (U : Config N) :
    let F := χ * fun V => exp (L V)
    F U * dL U + operator G a F U =
      F U * logarithmic G a L dL U + ∑ e, cutoffTerm G χ L e U := by
  have hp : pairing χ (fun V => exp (L V)) U = exp (L U) * pairing χ L U := by
    simp only [pairing,k.diff_exp,mul_sum]
    refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
    ring
  dsimp only
  rw [operator,h.lap_mul k.exp,k.lap_exp,hp]
  simp only [Pi.mul_apply,logarithmic,cutoffTerm,lap,pairing,sum_add_distrib,← mul_sum]
  ring

end KS.Microscopic
