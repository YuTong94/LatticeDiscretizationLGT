import KSRefinement.Parts

/-!
# The electric quadratic form on the dense core

Each link derivative is skew symmetric for Haar measure. The quadratic
form is therefore an explicit sum of squared L² norms, with the same
normalization as the differential expression.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ} [NeZero N]

def repL (N : ℕ) [NeZero N] : core N →ₗ[ℂ] Wave N where
  toFun := fun p => rep p
  map_add' := rep_add
  map_smul' := rep_smul

def K (G : ℝ) : core N →ₗ[ℂ] core N :=
  ((G/2 : ℝ) : ℂ) • ∑ e : Link N, -∑ j : Fin 3, (derivative e j).comp (derivative e j)

theorem K_apply (G : ℝ) (p : core N) :
    K G p = ((G/2 : ℝ) : ℂ) • ∑ e : Link N, -∑ j : Fin 3, derivative e j (derivative e j p) := by
  simp only [K,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.neg_apply,LinearMap.comp_apply]

theorem K_rep (G : ℝ) (p : core N) :
    (rep (K G p) : Wave N) = electric G (rep p) := by
  change repL N (K G p) = _
  rw [K_apply]
  have h (q : core N) : repL N q = (rep q : Wave N) := rfl
  simp only [map_smul,map_sum,map_neg]
  simp only [h,derivative_rep,electric,casimir_eq]

theorem K_stable (G : ℝ) (p : core N) {d : ℕ} (hp : p.val ∈ F N d) :
    (K G p).val ∈ F N d := by
  rw [← rep_cut,K_rep]
  exact electric_mem (rep_cut.mpr hp) G

theorem form (G : ℝ) (p q : core N) :
    ⟪p,K G q⟫_ℂ = ((G/2 : ℝ) : ℂ) *
      ∑ e : Link N, ∑ j : Fin 3, ⟪derivative e j p,derivative e j q⟫_ℂ := by
  have h (e : Link N) (j : Fin 3) :
      ⟪p,derivative e j (derivative e j q)⟫_ℂ = -⟪derivative e j p,derivative e j q⟫_ℂ :=
    skew _ _ _ _
  rw [K_apply]
  refine (inner_smul_right p _ ((G/2 : ℝ) : ℂ)).trans ?_
  simp only [inner_sum,inner_neg_right,h,Finset.sum_neg_distrib,neg_neg]

theorem K_symmetric (G : ℝ) : (K (N := N) G).IsSymmetric := by
  intro p q
  rw [← inner_conj_symm,form,form]
  simp only [map_mul,map_sum,Complex.conj_ofReal,inner_conj_symm]

theorem form_sq (G : ℝ) (p : core N) :
    (⟪p,K G p⟫_ℂ).re = G/2 *
      ∑ e : Link N, ∑ j : Fin 3, ‖derivative e j p‖^2 := by
  have h (x : core N) : ⟪x,x⟫_ℂ = ((‖x‖^2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
  simp only [form,h,← Complex.ofReal_sum, ← Complex.ofReal_mul,Complex.ofReal_re]

theorem form_pos {G : ℝ} (hG : 0 < G) (p : core N) : 0 ≤ (⟪p,K G p⟫_ℂ).re := by
  rw [form_sq]
  positivity

theorem derivative_bound {G : ℝ} (hG : 0 < G) (e : Link N) (j : Fin 3) (p : core N) :
    G/2 * ‖derivative e j p‖^2 ≤ (⟪p,K G p⟫_ℂ).re := by
  rw [form_sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Finset.single_le_sum (f := fun k => ‖derivative e k p‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun f : Link N => ∑ k, ‖derivative f k p‖^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ e))

def basisWord (w : Word N) : core N := make (mon_mem (w := w) le_rfl)

theorem basisWord_rep (w : Word N) : (rep (basisWord w) : Wave N) = mon w :=
  rep_make (mon_mem (w := w) le_rfl)

theorem basisWord_mem (w : Word N) {d : ℕ} (h : w.length ≤ d) :
    (basisWord w).val ∈ F N d := by
  rw [← rep_cut,basisWord_rep]
  exact mon_mem h

theorem lower_degree (G : ℝ) (w : Word N) :
    (K G (basisWord w) - (cost G w : ℂ) • basisWord w).val ∈ F N (w.length - 1) := by
  rw [← rep_cut]
  change repL N _ ∈ _
  rw [map_sub,map_smul]
  change (rep (K G (basisWord w)) : Wave N) - (cost G w : ℂ) • (rep (basisWord w) : Wave N) ∈ _
  rw [K_rep,basisWord_rep]
  exact leading G w

/-- A linear identity known for all words extends to their span. -/
theorem span_cut {P : core N → Prop} {d : ℕ}
    (hw : ∀ w, w.length ≤ d → P (basisWord w)) (hz : P 0)
    (ha : ∀ p q, P p → P q → P (p+q))
    (hs : ∀ (c : ℂ) p, P p → P (c • p)) (p : core N) (hp : p.val ∈ F N d) : P p := by
  have h := rep_cut.mpr hp
  have hx : ∀ {f : Wave N} (hf : f ∈ space N d), P (make hf) := by
    intro f hf
    induction hf using induction with
    | word w hw' =>
      have he : make (mon_mem hw') = basisWord w := by
        apply rep_inj
        simp only [rep_make,basisWord_rep]
      rw [he]
      exact hw w hw'
    | zero =>
      have he : make ((space N d).zero_mem) = 0 := by
        apply rep_inj
        dsimp only
        rw [rep_make]
        exact (map_zero (repL N)).symm
      rw [he]
      exact hz
    | add f g hf hg a b =>
      have he : make ((space N d).add_mem hf hg) = make hf + make hg := by
        apply rep_inj
        dsimp only
        rw [rep_add,rep_make,rep_make,rep_make]
      rw [he]
      exact ha _ _ a b
    | smul c f hf a =>
      have he : make ((space N d).smul_mem c hf) = c • make hf := by
        apply rep_inj
        dsimp only
        rw [rep_smul,rep_make,rep_make]
      rw [he]
      exact hs _ _ a
  exact (show make h = p from rep_inj (rep_make h)) ▸ hx h

end KS.Hamiltonian.Poly
