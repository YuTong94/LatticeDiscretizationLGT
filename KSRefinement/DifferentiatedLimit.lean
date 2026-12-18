import KSRefinement.PhysicalSector
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Passing the link derivatives through the cutoff limit

We differentiate along each one-parameter subgroup. Uniform convergence
on configuration space implies uniform convergence along its entire orbit.
The closed resolvent equation then identifies the differential expression.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Filter Topology MeasureTheory

variable {N : ℕ} [NeZero N]

def toCF (N : ℕ) [NeZero N] : core N →ₗ[ℂ] CF N where
  toFun := rep
  map_add' p q := ContinuousMap.ext (congrFun (rep_add p q))
  map_smul' a p := ContinuousMap.ext (congrFun (rep_smul a p))

def Along (p : ℕ → core N) (f : CF N) : Prop :=
  Tendsto (fun n => rep (p n)) atTop (𝓝 f)

variable {p : ℕ → core N} {f g : CF N} {e : Link N} {j : Fin 3}

theorem Along.lift (h : Along p f) :
    Tendsto (fun n => (p n).val) atTop (𝓝 (liftC N f)) := by
  have hl := ((liftC N).continuous.tendsto f).comp h
  simpa only [Function.comp_def,lift_rep] using hl

theorem Along.deriv (h : Along p f) (hd : Along (fun n => derivative e j (p n)) g)
    (U : Config N) : HasDerivAt (fun t => f (turn e j t U)) (g U) 0 := by
  let c := fun t => turn e j t U
  have h' := (ContinuousMap.tendsto_iff_tendstoUniformly.mp hd).comp c
  have hv : ∀ᶠ n in atTop, ∀ t : ℝ, HasDerivAt (rep (p n) ∘ c)
      (rep (derivative e j (p n)) (c t)) t := by
    refine Eventually.of_forall fun n t => ?_
    rw [derivative_rep]
    exact (diff (rep_mem (p n)).choose_spec).at_time e j U t
  have hh := hasDerivAt_of_tendstoUniformly h' hv
    ((ContinuousMap.tendsto_iff_tendstoUniformly.mp h).comp c).tendsto_at 0
  simpa only [Function.comp_def,c,turn_zero] using hh

abbrev Diagonal (N : ℕ) := Link N → Fin 3 → CF N

def twice (p : core N) : Diagonal N :=
  fun e j => rep (derivative e j (derivative e j p))

def mag (N : ℕ) [NeZero N] (G a : ℝ) : CF N :=
  ⟨fun U => (potential G a U : ℂ),Complex.continuous_ofReal.comp (potential_cont _ _)⟩

def assemble (G a : ℝ) (f : CF N) (q : Diagonal N) : CF N :=
  ((G/2:ℝ) : ℂ) • (∑ e, -∑ j, q e j) + mag N G a * f

theorem assemble_apply (G a : ℝ) (q : Diagonal N)
    (h : ∀ e j, (q e j : Wave N) = D e j (D e j f)) (U : Config N) :
    assemble G a f q U = H G a f U := by
  simp only [assemble,add_apply,smul_apply,sum_apply,
    neg_apply,h,mul_apply,mag,ContinuousMap.coe_mk,H,casimir]
  rfl

theorem assemble_core (G a : ℝ) (p : core N) (U : Config N) :
    assemble G a (rep p) (twice p) U = H G a (rep p) U := by
  apply assemble_apply
  intro e j
  rw [twice,derivative_rep,derivative_rep]

variable {G a : ℝ} {q : Diagonal N}

theorem shift_lift (hG : 0 < G) (a : ℝ) (p : core N) :
    (model N hG a).shift p = p.val + liftC N (assemble G a (rep p) (twice p)) := by
  rw [Graded.shift_eq (model N hG a) p,add_assoc]
  apply congrArg (p.val + ·)
  change (model N hG a).coreOp p = _
  apply Lp.ext
  filter_upwards [core_action hG a p,lift_ae (assemble G a (rep p) (twice p))]
    with U h₁ h₂
  exact h₁.trans ((assemble_core G a p U).symm.trans h₂.symm)

theorem Along.assemble_limit (hf : Along p f)
    (hq : ∀ e j, Along (fun n => derivative e j (derivative e j (p n))) (q e j))
    (G a : ℝ) :
    Tendsto (fun n => assemble G a (rep (p n)) (twice (p n))) atTop
      (𝓝 (assemble G a f q)) := by
  unfold assemble
  exact (Tendsto.const_smul
    (tendsto_finsetSum _ fun e _ =>
      (tendsto_finsetSum _ fun j _ => hq e j).neg) _).add
        (tendsto_const_nhds.mul hf)

theorem Along.resolvent (hf : Along p f)
    (hq : ∀ e j, Along (fun n => derivative e j (derivative e j (p n))) (q e j))
    (hG : 0 < G) (a : ℝ) :
    (model N hG a).R (liftC N f + liftC N (assemble G a f q)) = liftC N f := by
  have hs := hf.lift.add (((liftC N).continuous.tendsto _).comp (hf.assemble_limit hq G a))
  have hr := ((model N hG a).R.continuous.tendsto _).comp hs
  simp only [Function.comp_def,← shift_lift hG a] at hr
  have he (n : ℕ) : (model N hG a).R ((model N hG a).shift (p n)) = (p n).val :=
    (model N hG a).solve (p n)
  simp only [he] at hr
  exact tendsto_nhds_unique hr hf.lift

theorem Along.regular (hf : Along p f) {r : Diagonal N}
    (hr : ∀ e j, Along (fun n => derivative e j (p n)) (r e j))
    (hq : ∀ e j, Along (fun n => derivative e j (derivative e j (p n))) (q e j)) :
    Domain (f : Wave N) ∧ ∀ e j, (q e j : Wave N) = D e j (D e j f) := by
  have h (e j) : D e j f = (r e j : Wave N) :=
    funext fun U => (hf.deriv (hr e j) U).deriv
  constructor
  · intro e j U
    rw [h]
    exact ⟨(hf.deriv (hr e j) U).differentiableAt,
      ((hr e j).deriv (hq e j) U).differentiableAt⟩
  intro e j
  rw [h]
  exact funext fun U => ((hr e j).deriv (hq e j) U).deriv.symm

end KS.Hamiltonian.Poly
