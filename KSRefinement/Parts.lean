import KSRefinement.PolynomialCore
import KSRefinement.LeadingDegree
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Haar integration by parts for the electric energy

Differentiating the inner product of two translated polynomials is
legitimate because their derivatives are continuous and bounded on
the compact configuration space. The translated integral is constant.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy MeasureTheory Set Filter
open scoped InnerProductSpace

variable {N : ℕ}

theorem turn_mul (e : Link N) (j : Fin 3) (t : ℝ) (U : Config N) :
    turn e j t U = (turn e j t 1) * U := by
  funext x i
  by_cases h : (x,i) = e <;> simp [turn,h]

theorem continuous_turn (e : Link N) (j : Fin 3) (t : ℝ) : Continuous (turn e j t) := by
  rw [funext (turn_mul e j t)]
  exact continuous_const.mul continuous_id

variable [NeZero N]

theorem integral_by_parts {f g : Wave N} {m n : ℕ}
    (hf : f ∈ space N m) (hg : g ∈ space N n) (e : Link N) (j : Fin 3) :
    (∫ U, ⟪f U,D e j g U⟫_ℂ ∂spatialHaar N) =
      -∫ U, ⟪D e j f U,g U⟫_ℂ ∂spatialHaar N := by
  let I := fun U => ⟪f U,g U⟫_ℂ
  let L := fun U => ⟪f U,D e j g U⟫_ℂ + ⟪D e j f U,g U⟫_ℂ
  have ha : Continuous (fun U => ⟪f U,D e j g U⟫_ℂ) :=
    (cont hf).inner (cont (D_mem hg _ _))
  have hb : Continuous (fun U => ⟪D e j f U,g U⟫_ℂ) :=
    (cont (D_mem hf _ _)).inner (cont hg)
  have hL : Continuous L := ha.add hb
  have hI (t : ℝ) : Continuous (fun U => I (turn e j t U)) :=
    ((cont hf).inner (𝕜 := ℂ) (cont hg)).comp (continuous_turn _ _ _)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hL.continuousOn
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := (0:ℝ))
    (μ := spatialHaar N) (bound := fun _ => C)
    (F := fun t U => I (turn e j t U)) (F' := fun t U => L (turn e j t U))
    Filter.univ_mem (Eventually.of_forall fun t => (hI t).aestronglyMeasurable)
    ((hI 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hL.comp (continuous_turn e j 0)).aestronglyMeasurable)
    (ae_of_all _ fun _ _ _ => hC _ (mem_univ _)) (integrable_const _)
    (ae_of_all _ fun U t _ => ((diff hf).at_time e j U t).inner ℂ ((diff hg).at_time e j U t))
  have he (t : ℝ) :
      (∫ U, I (turn e j t U) ∂spatialHaar N) = ∫ U, I U ∂spatialHaar N := by
    rw [funext (turn_mul e j t)]
    exact integral_mul_left_eq_self I _
  have h0 := hd.2
  simp only [he,turn_zero] at h0
  have hz := h0.unique (hasDerivAt_const _ _)
  unfold L at hz
  rw [integral_add (ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hz
  exact eq_neg_of_add_eq_zero_left hz

def make {d : ℕ} {f : Wave N} (hf : f ∈ space N d) : core N :=
  ⟨liftC N ⟨f,cont hf⟩,(mem_core _).mpr ⟨d,lift_mem (f := ⟨f,cont hf⟩) hf⟩⟩

theorem rep_make {d : ℕ} {f : Wave N} (hf : f ∈ space N d) :
    (rep (make hf) : Wave N) = f := by
  have h : rep (make hf) = ⟨f,cont hf⟩ := lift_inj N (lift_rep _)
  rw [h]
  rfl

theorem rep_inj : Function.Injective (fun p : core N => (rep p : Wave N)) := by
  intro p q h
  have he : rep p = rep q := DFunLike.coe_injective h
  exact Subtype.ext (by rw [← lift_rep p, ← lift_rep q, he])

theorem rep_add (p q : core N) : (rep (p+q) : Wave N) = rep p + rep q := by
  have h : rep (p+q) = rep p + rep q := lift_inj N (by simp)
  rw [h]
  rfl

theorem rep_smul (a : ℂ) (p : core N) : (rep (a • p) : Wave N) = a • rep p := by
  have h : rep (a • p) = a • rep p := lift_inj N (by simp)
  rw [h]
  rfl

theorem inner_rep (p q : core N) :
    ⟪p.val,q.val⟫_ℂ = ∫ U, ⟪rep p U,rep q U⟫_ℂ ∂spatialHaar N :=
  by rw [← lift_inner,lift_rep,lift_rep]

def derivative (e : Link N) (j : Fin 3) : core N →ₗ[ℂ] core N where
  toFun p := make (D_mem (rep_mem p).choose_spec e j)
  map_add' p q := by
    apply rep_inj
    simp only [rep_add,rep_make]
    rw [(diff (rep_mem p).choose_spec).add_rule (diff (rep_mem q).choose_spec)]
  map_smul' a p := by
    apply rep_inj
    simp only [rep_smul,rep_make,RingHom.id_apply]
    rw [(diff (rep_mem p).choose_spec).scale]

theorem derivative_rep (e : Link N) (j : Fin 3) (p : core N) :
    (rep (derivative e j p) : Wave N) = D e j (rep p) :=
  rep_make (D_mem (rep_mem p).choose_spec e j)

theorem derivative_mem (e : Link N) (j : Fin 3) (p : core N) {d : ℕ}
    (h : p.val ∈ F N d) : (derivative e j p).val ∈ F N d := by
  rw [← rep_cut,derivative_rep]
  exact D_mem (rep_cut.mpr h) e j

theorem skew (e : Link N) (j : Fin 3) (p q : core N) :
    ⟪p.val,(derivative e j q).val⟫_ℂ = -⟪(derivative e j p).val,q.val⟫_ℂ := by
  rw [inner_rep,inner_rep,derivative_rep,derivative_rep]
  exact integral_by_parts (rep_mem p).choose_spec (rep_mem q).choose_spec _ _

end KS.Hamiltonian.Poly
