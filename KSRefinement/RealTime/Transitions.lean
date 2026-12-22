import KSRefinement.RealTime.Ensemble

/-!
# Spectral transitions for two insertions

The first index of a pair is the final energy eigenstate and the second
is the initial state. The Gibbs square root is attached to the initial state.
Swapping the two indices gives detailed balance, including degeneracies.
-/
noncomputable section
namespace KS.RealTime.Ensemble
open Real ComplexConjugate
open scoped InnerProductSpace
variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (M : Ensemble α E)

def jump (p : ℕ × ℕ) := M.H.energy p.1 - M.H.energy p.2

def amplitude (a : α) (p : ℕ × ℕ) : ℂ :=
  (M.amp 0 p.2 : ℂ) * ⟪M.H.b p.1,M.A a (M.H.b p.2)⟫_ℂ

def mass (a : α) (p : ℕ × ℕ) := ‖M.amplitude a p‖^2

theorem mass_eq (a : α) (p : ℕ × ℕ) :
    M.mass a p = M.weight p.2 / M.Z * ‖⟪M.H.b p.1,M.A a (M.H.b p.2)⟫_ℂ‖^2 := by
  rw [mass,amplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    sq (M.amp _ _),amp_mul,sub_zero,sub_zero,weight]

theorem jump_swap (p : ℕ × ℕ) : M.jump p.swap = -M.jump p := by
  simp [jump]

theorem amplitude_swap (a : α) (p : ℕ × ℕ) :
    M.amplitude a p.swap = phase (M.β/2:ℝ) (M.jump p) * conj (M.amplitude a p) := by
  simp only [amplitude,Prod.fst_swap,Prod.snd_swap,map_mul,Complex.conj_ofReal,
    inner_conj_symm,M.symmetric]
  rw [← mul_assoc,show phase (M.β/2:ℝ) (M.jump p) = (exp (-(M.β/2)*M.jump p):ℂ) by
    simp [phase],← Complex.ofReal_mul,amp,amp,← mul_div_assoc,← Real.exp_add]
  unfold jump
  ring_nf

def term (a b : α) (z : ℂ) (p : ℕ × ℕ) :=
  phase z (M.jump p) * (conj (M.amplitude a p) * M.amplitude b p)

theorem balance (a b : α) (z : ℂ) (p : ℕ × ℕ) :
    M.term a b z p.swap = M.term b a (M.β-z) p := by
  rw [term,term,M.jump_swap,M.amplitude_swap,M.amplitude_swap,map_mul,phase_conj,
    Complex.conj_ofReal,starRingEnd_self_apply]
  have he : phase z (-M.jump p) * phase (M.β/2:ℝ) (M.jump p) * phase (M.β/2:ℝ) (M.jump p) =
      phase (M.β-z) (M.jump p) := by
    simp only [phase,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat,
      ← Complex.exp_add]
    ring_nf
  rw [← he]
  ring

theorem norm_term (a b : α) (z : ℂ) (p : ℕ × ℕ) :
    ‖M.term a b z p‖ = exp (-z.re*M.jump p) * (‖M.amplitude a p‖*‖M.amplitude b p‖) := by
  rw [term,norm_mul,norm_mul,Complex.norm_conj,phase_norm]

theorem term_self (a : α) (u : ℝ) (p : ℕ × ℕ) :
    M.term a a u p = (↑(exp (-u*M.jump p) * M.mass a p) : ℂ) := by
  simp only [term,phase,Complex.conj_mul',mass,Complex.ofReal_mul,
    Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow]

section Columns
variable [CompleteSpace E]

theorem amplitude_eq (a : α) (p : ℕ × ℕ) :
    M.amplitude a p = ⟪M.system.L.b p,M.system.A a M.system.Ω⟫_ℂ := by
  rcases p with ⟨i,j⟩
  change _ = ⟪M.H.liouville.b (i,j),Columns.left (M.A a) M.vacuum⟫_ℂ
  rw [M.H.entry,Columns.left_apply]
  change _ = ⟪M.H.b i,M.A a ((M.amp 0 j:ℂ) • M.H.b j)⟫_ℂ
  rw [map_smul,inner_smul_right]
  rfl

theorem vacuum_unit : ‖M.system.Ω‖ = 1 := by
  have h : ⟪M.system.Ω,M.system.Ω⟫_ℂ = 1 := by
    change M.system.correlation [] = 1
    rw [M.spectral]
    change (∑' i, (M.weight i:ℂ) * ⟪M.H.b i,M.H.b i⟫_ℂ) / (M.Z:ℂ) = 1
    simp [inner_self_eq_norm_sq_to_K,M.H.b.orthonormal.norm_eq_one,← Complex.ofReal_tsum]
    exact div_self (Complex.ofReal_ne_zero.mpr M.Z_pos.ne')
  have h' := congrArg norm h
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),norm_one] at h'
  nlinarith [norm_nonneg M.system.Ω]

theorem term_initial (a b : α) :
    HasSum (M.term a b 0) ⟪M.system.A a M.system.Ω,M.system.A b M.system.Ω⟫_ℂ := by
  have h := (M.system.L.b.summable_inner_mul_inner (M.system.A a M.system.Ω)
    (M.system.A b M.system.Ω)).hasSum
  rw [M.system.L.b.tsum_inner_mul_inner] at h
  apply h.congr_fun
  intro p
  simp [term,phase,M.amplitude_eq]

end Columns

theorem mass_unit (a : α) : Summable (M.mass a) ∧ ∑' p, M.mass a p ≤ 1 := by
  let : CompleteSpace E := M.H.b.repr.toIsometryEquiv.completeSpace
  let x := M.system.A a M.system.Ω
  have h : HasSum (fun p => (M.mass a p:ℂ)) ⟪x,x⟫_ℂ := by
    apply (M.term_initial a a).congr_fun
    intro p
    rw [← Complex.ofReal_zero,term_self,neg_zero,zero_mul,exp_zero,one_mul]
  have he := h.tsum_eq
  rw [← Complex.ofReal_tsum,inner_self_eq_norm_sq_to_K] at he
  change (↑(∑' p, M.mass a p) : ℂ) = (‖x‖:ℂ)^2 at he
  rw [← Complex.ofReal_pow,Complex.ofReal_inj] at he
  refine ⟨Complex.summable_ofReal.mp h.summable,he.le.trans ?_⟩
  exact pow_le_one₀ (norm_nonneg _) ((M.system.contract a _).trans_eq M.vacuum_unit)

end KS.RealTime.Ensemble
