import KSRefinement.PhysicalExistence

/-!
# Differentiating between the electric and the interacting evolution

At spacing parameter zero the real-valued expression for the potential
vanishes by the convention for division in the field. This gives the
free electric semigroup using the same spectral construction. Zero here
is only a code for switching off the multiplier at fixed lattice size.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Real Set Topology

variable {N : ℕ} [NeZero N] {G a t s : ℝ} {hG : 0 < G}

def valCF (N : ℕ) [NeZero N] (G a : ℝ) : CF N :=
  ⟨fun U => (potential G a U : ℂ),cont (potential_mem G a)⟩

theorem valCF_apply (U : Config N) : valCF N G a U = (potential G a U : ℂ) := rfl

theorem Graph.insertPotential {f h : CF N} (hf : Graph G 0 f h) (a : ℝ) :
    Graph G a f (h + valCF N G a * f) := by
  refine ⟨hf.domain,?_⟩
  funext U
  rw [ContinuousMap.add_apply,ContinuousMap.mul_apply,valCF_apply,← hf.apply]
  simp [H,potential,Complex.real_smul]

namespace Family
variable (B : Family N hG a) (P : Family N hG 0)

def bridge (t : ℝ) (f : CF N) (U : Config N) (s : ℝ) :=
  B.S s (P.S (t-s) f) U

def slope (t : ℝ) (f : CF N) (U : Config N) (s : ℝ) :=
  -(B.S s (valCF N G a * P.S (t-s) f) U)

theorem bridge_eigen (i : ℕ) (U : Config N) (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (B.bridge P t (P.φ i) U) (B.slope P t (P.φ i) U s) (Icc 0 t) s := by
  have h := B.generator ((P.eigen_pair i).graph.insertPotential a) U hs.1
  have hd := (((((hasDerivAt_id' s).const_sub t).neg.mul_const
    (P.energy i)).exp.ofReal_comp).hasDerivWithinAt).mul (h.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))
  have he (r : ℝ) (hr : r ∈ Icc 0 t) : B.bridge P t (P.φ i) U r =
      (exp (-(t-r)*P.energy i) : ℂ) * B.S r (P.φ i) U := by
    rw [bridge,P.diagonal_action (sub_nonneg.mpr hr.2),map_smul,
      ContinuousMap.smul_apply,smul_eq_mul]
  apply (hd.congr he (he s hs)).congr_deriv
  simp only [slope,P.diagonal_action (sub_nonneg.mpr hs.2),mul_smul_comm,map_add,
    map_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one]
  ring

theorem bridge_band {f : CF N} (hf : f ∈ P.band) (U : Config N) (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (B.bridge P t f U) (B.slope P t f U s) (Icc 0 t) s := by
  unfold bridge slope
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    exact B.bridge_eigen P i U hs
  | zero =>
    simp only [bridge,slope,map_zero,mul_zero,ContinuousMap.zero_apply,neg_zero]
    exact hasDerivWithinAt_const _ _ _
  | add _ _ _ _ hf hg =>
    simpa only [bridge,slope,map_add,mul_add,ContinuousMap.add_apply,neg_add]
      using hf.add hg
  | smul c _ _ hf =>
    simpa only [bridge,slope,map_smul,mul_smul_comm,ContinuousMap.smul_apply,smul_eq_mul,mul_neg]
      using hf.const_mul c

def tilt (t : ℝ) (f : CF N) (U : Config N) (s : ℝ) :=
  (exp ((s-t)*potential G a U) : ℂ) * B.bridge P t f U s

def defect (t : ℝ) (f : CF N) (U : Config N) (s : ℝ) :=
  (exp ((s-t)*potential G a U) : ℂ) *
    B.S s (((potential G a U:ℂ) • (1:CF N) - valCF N G a) * P.S (t-s) f) U

theorem tilt_derivative {f : CF N} (hf : f ∈ P.band) (U : Config N) (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (B.tilt P t f U) (B.defect P t f U s) (Icc 0 t) s := by
  have h := ((((hasDerivAt_id' s).sub_const t).mul_const
    (potential G a U)).exp.ofReal_comp).hasDerivWithinAt.mul (B.bridge_band P hf U hs)
  apply h.congr_deriv
  simp only [bridge,slope,defect,sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,
    ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  ring

end Family
end KS.Hamiltonian.Poly
