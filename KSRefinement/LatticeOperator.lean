import KSRefinement.ElectricGap
import KSRefinement.PolynomialEnergy
import KSRefinement.SpectralSum

/-!
# The full interacting finite-lattice Hamiltonian

We realize the magnetic energy by bounded multiplication on all of L².
The graded construction now applies without a spin cutoff. In particular
the closure of the concrete polynomial operator equals its adjoint and
has a compact shifted inverse.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy MeasureTheory
open scoped InnerProductSpace LinearPMap

variable {N : ℕ} [NeZero N]

namespace Multiplier
variable (v : C(Config N, ℝ))

omit [NeZero N] in
private theorem point (U : Config N) (z : ℂ) :
    ‖(v U : ℂ) * z‖ ≤ ‖v‖ * ‖z‖ := by
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm U) (norm_nonneg z)

private theorem mem (x : SpatialL2 N) :
    MemLp (fun U => (v U : ℂ) * x U) 2 (spatialHaar N) :=
  (Lp.memLp x).of_le_mul (c := ‖v‖)
    ((Complex.continuous_ofReal.comp v.continuous).aestronglyMeasurable.mul (Lp.memLp x).aestronglyMeasurable)
    (ae_of_all _ fun U => point v U _)

private def lin : SpatialL2 N →ₗ[ℂ] SpatialL2 N where
  toFun x := (mem v x).toLp _
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(mem v (x+y)).coeFn_toLp,(mem v x).coeFn_toLp,(mem v y).coeFn_toLp,
      Lp.coeFn_add x y,Lp.coeFn_add ((mem v x).toLp _) ((mem v y).toLp _)]
      with U h h₁ h₂ hx hy
    exact h.trans (by rw [hx,Pi.add_apply,mul_add,← h₁,← h₂]; exact hy.symm)
  map_smul' a x := by
    apply Lp.ext
    filter_upwards [(mem v (a • x)).coeFn_toLp,(mem v x).coeFn_toLp,
      Lp.coeFn_smul a x,Lp.coeFn_smul a ((mem v x).toLp _)] with U h h₁ hx hy
    refine h.trans (Eq.trans ?_ hy.symm)
    rw [hx,Pi.smul_apply,Pi.smul_apply,h₁,smul_eq_mul,smul_eq_mul,mul_left_comm]

def op : SpatialL2 N →L[ℂ] SpatialL2 N :=
  (lin v).mkContinuous ‖v‖ (by
    intro x
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(mem v x).coeFn_toLp] with U h
    exact (congrArg norm h).le.trans (point v _ _))

theorem apply (x : SpatialL2 N) :
    ∀ᵐ U ∂spatialHaar N, op v x U = (v U : ℂ) * x U := (mem v x).coeFn_toLp

theorem symmetric : (op v).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪op v x,y⟫_ℂ = ⟪x,op v y⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [apply v x,apply v y] with U hx hy
  rw [hx,hy]
  change ⟪(v U : ℂ) • x U,y U⟫_ℂ = ⟪x U,(v U : ℂ) • y U⟫_ℂ
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem positive (hv : ∀ U, 0 ≤ v U) (x : SpatialL2 N) : 0 ≤ (⟪x,op v x⟫_ℂ).re := by
  have h : ⟪x,op v x⟫_ℂ = ((∫ U, v U * ‖x U‖^2 ∂spatialHaar N : ℝ) : ℂ) := by
    rw [L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [apply v x] with U hx
    rw [hx]
    change ⟪x U,(v U : ℂ) • x U⟫_ℂ = _
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K,Complex.ofReal_mul,Complex.ofReal_pow]
    rfl
  rw [h,Complex.ofReal_re]
  exact integral_nonneg fun U => mul_nonneg (hv U) (sq_nonneg _)

theorem lift (f : CF N) : op v (liftC N f) =
    liftC N ⟨fun U => (v U : ℂ) * f U,
      (Complex.continuous_ofReal.comp v.continuous).mul f.continuous⟩ := by
  apply Lp.ext
  filter_upwards [apply v (liftC N f),lift_ae f,lift_ae
    (⟨fun U => (v U : ℂ) * f U,
      (Complex.continuous_ofReal.comp v.continuous).mul f.continuous⟩ : CF N)] with U hm hx hy
  rw [hm,hx,hy]
  rfl

end Multiplier

def V (N : ℕ) [NeZero N] (G a : ℝ) : SpatialL2 N →L[ℂ] SpatialL2 N :=
  Multiplier.op ⟨potential G a,potential_cont G a⟩

theorem band (G a : ℝ) (n : ℕ) (x : SpatialL2 N) (hx : x ∈ F N n) :
    V N G a x ∈ F N (n+4) := by
  obtain ⟨f,hf,rfl⟩ := hx
  change V N G a (liftC N f) ∈ _
  rw [V,Multiplier.lift,mem_F,add_comm n]
  exact mul_mem (potential_mem G a) (show (f : Wave N) ∈ space N n from hf)

variable {G : ℝ}

def model (N : ℕ) [NeZero N] (hG : 0 < G) (a : ℝ) : Graded (SpatialL2 N) where
  F n := F N n
  finite := fun n => finite_F N n
  mono := F_mono N
  D := core N
  core := mem_core
  dense := dense_core N
  A := (core N).subtype.comp (K G)
  kinetic := fun p q => K_symmetric G p q
  stable := fun _ p hp => K_stable G p hp
  gap := G/8
  gap_pos := by positivity
  lower := form_pos hG
  high := high hG
  V := V N G a
  symmetric := Multiplier.symmetric _
  positive := Multiplier.positive _ (potential_nonneg hG)
  width := 4
  band := band G a

theorem growth (N : ℕ) [NeZero N] (hG : 0 < G) (a : ℝ) :
    (model N hG a).Growth (Fintype.card (Index N)) := fun n => F_rank N n

theorem core_action (hG : 0 < G) (a : ℝ) (p : core N) :
    ∀ᵐ U ∂spatialHaar N, (model N hG a).coreOp p U = H G a (rep p) U := by
  let v : C(Config N, ℝ) := ⟨potential G a,potential_cont G a⟩
  change ∀ᵐ U ∂spatialHaar N, ((K G p).val + Multiplier.op v p.val) U = _
  have hrep (p : core N) : ∀ᵐ U ∂spatialHaar N, p.val U = rep p U := by
    have h := lift_ae (rep p)
    rwa [lift_rep] at h
  filter_upwards [Lp.coeFn_add (K G p).val (Multiplier.op v p.val),
    hrep (K G p),Multiplier.apply v p.val,hrep p] with U h hK hv hp
  rw [h,Pi.add_apply,hK,hv,hp,K_rep,electric_apply]
  rfl

theorem selfadjoint (N : ℕ) [NeZero N] (hG : 0 < G) (a : ℝ) :
    (model N hG a).coreOp.closure† = (model N hG a).coreOp.closure := by
  rw [Graded.closure,Graded.selfadjoint]

theorem compact (N : ℕ) [NeZero N] (hG : 0 < G) (a : ℝ) :
    IsCompactOperator (model N hG a).R := (model N hG a).R_compact

end KS.Hamiltonian.Poly
