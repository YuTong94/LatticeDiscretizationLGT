import KSRefinement.Homogeneous
import KSRefinement.RootedJets

/-!
# Weighted coefficients as continuous multilinear forms

A field in the Banach space below stores its components divided by
(1+distance)^p. The exponential coefficient weight absorbs all k
polynomial factors simultaneously, for any fixed growth degree p.
-/

noncomputable section
namespace KS.Rooted
open Finset Real Envelope

abbrev Ambient (L : Type) := lp (fun _ : L => ℝ) ⊤

variable {L : Type} {r : L → ℕ} {μ : ℝ} {p k : ℕ}

def growth (p : ℕ) (r : L → ℕ) (i : L) := (1 + (r i:ℝ))^p

theorem growth_one (p : ℕ) (r : L → ℕ) (i : L) : 1 ≤ growth p r i :=
  one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem growth_pos (p : ℕ) (r : L → ℕ) (i : L) : 0 < growth p r i :=
  zero_lt_one.trans_le (growth_one _ _ _)

def proj (i : L) : Ambient L →L[ℝ] ℝ :=
  LinearMap.mkContinuous (⟨⟨fun x => x i,fun _ _ => rfl⟩,fun _ _ => rfl⟩ :
    Ambient L →ₗ[ℝ] ℝ) 1 fun x =>
    (lp.norm_apply_le_norm (by simp) x i).trans_eq (one_mul _).symm

def monomial (p : ℕ) (r : L → ℕ) (x : Fin k → L) : Form (Ambient L) k :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
    fun i => growth p r (x i) • proj (x i)

theorem monomial_apply (p : ℕ) (r : L → ℕ) (x : Fin k → L) (v : Fin k → Ambient L) :
    monomial p r x v = ∏ i, growth p r (x i) * v i (x i) := rfl

theorem monomial_bound (p : ℕ) (r : L → ℕ) (x : Fin k → L) :
    ‖monomial p r x‖ ≤ (1 + (radius r x:ℝ))^(p*k) := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [monomial_apply,norm_prod,pow_mul]
  have he : ((1 + (radius r x:ℝ))^p) ^ k = ∏ _i : Fin k, (1 + (radius r x:ℝ))^p := by
    rw [prod_const,card_univ,Fintype.card_fin]
  rw [he,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_mul,Real.norm_of_nonneg (growth_pos _ _ _).le]
  apply mul_le_mul _ (lp.norm_apply_le_norm (by simp) _ _) (norm_nonneg _) (by positivity)
  exact pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (r (x i):ℝ))
    (add_le_add_left (by exact_mod_cast le_radius r x i) _) _

def allowance (hμ : 0 < μ) (n : ℕ) :=
  (Compression.reserve n hμ (by norm_num : (4:ℝ)<8) 0).choose

theorem allowance_pos (hμ : 0 < μ) (n : ℕ) : 0 < allowance hμ n :=
  (Compression.reserve n hμ (by norm_num : (4:ℝ)<8) 0).choose_spec.1

theorem allowance_bound (hμ : 0 < μ) (n D : ℕ) :
    (1+(D:ℝ))^n ≤ allowance hμ n * exp (μ*D) := by
  have hh := (Compression.reserve n hμ (by norm_num : (4:ℝ)<8) 0).choose_spec.2 D
    (Nat.cast_nonneg _)
  exact (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))).trans hh

def basisForm (μ : ℝ) (p : ℕ) (r : L → ℕ) (x : Fin k → L) :=
  (weight μ (radius r) x)⁻¹ • monomial p r x

theorem basis_bound (hμ : 0 < μ) (p : ℕ) (r : L → ℕ) (x : Fin k → L) :
    ‖basisForm μ p r x‖ ≤ allowance hμ (p*k) := by
  have hw := weight_pos μ (radius r) x
  rw [basisForm,norm_smul (weight μ (radius r) x)⁻¹ (monomial p r x),Real.norm_of_nonneg (inv_pos.mpr hw).le,inv_mul_le_iff₀ hw,mul_comm]
  exact (monomial_bound p r x).trans (allowance_bound hμ _ _)

theorem form_mass (hμ : 0 < μ) (p : ℕ) (r : L → ℕ) (v : Coeff L k) :
    Mass (fun x => ‖v x • basisForm μ p r x‖) (allowance hμ (p*k) * ‖v‖) := by
  have h : Mass (fun x => |v x|) ‖v‖ :=
    ⟨fun _ => abs_nonneg _,summable_array _,(norm_array v).symm.le⟩
  refine (h.scale (allowance_pos hμ _).le).smaller (fun _ => norm_nonneg _) ?_
  intro x
  rw [norm_smul (v x) (basisForm μ p r x),Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (basis_bound hμ p r x) (abs_nonneg _)

def formLin (hμ : 0 < μ) (p : ℕ) (r : L → ℕ) (k : ℕ) :
    Coeff L k →ₗ[ℝ] Form (Ambient L) k where
  toFun v := ∑' x, v x • basisForm μ p r x
  map_add' v w := by
    simp only [lp.coeFn_add,Pi.add_apply,add_smul]
    exact (form_mass hμ p r v).summable.of_norm.tsum_add (form_mass hμ p r w).summable.of_norm
  map_smul' c v := by
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_assoc,RingHom.id_apply]
    rw [(form_mass hμ p r v).summable.of_norm.tsum_const_smul]

def form (hμ : 0 < μ) (p : ℕ) (r : L → ℕ) (k : ℕ) :
    Coeff L k →L[ℝ] Form (Ambient L) k :=
  (formLin hμ p r k).mkContinuous (allowance hμ (p*k)) fun v =>
    (norm_tsum_le_tsum_norm (form_mass hμ p r v).summable).trans (form_mass hμ p r v).bound

theorem form_bound (hμ : 0 < μ) (p : ℕ) (r : L → ℕ) (v : Coeff L k) :
    ‖form hμ p r k v‖ ≤ allowance hμ (p*k) * ‖v‖ :=
  (norm_tsum_le_tsum_norm (form_mass hμ p r v).summable).trans (form_mass hμ p r v).bound

theorem form_sum (hμ : 0 < μ) (p : ℕ) (r : L → ℕ) (v : Coeff L k) (w : Fin k → Ambient L) :
    HasSum (fun x => v x * ((weight μ (radius r) x)⁻¹ *
      ∏ i, growth p r (x i) * w i (x i))) (form hμ p r k v w) :=
  ContinuousMultilinearMap.hasSum_eval (form_mass hμ p r v).summable.of_norm.hasSum w

end KS.Rooted
