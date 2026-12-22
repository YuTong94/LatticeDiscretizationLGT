import KSRefinement.RealTime.Diagonal

/-!
# Thermal strip bounds from two real samples

For each matrix coefficient the modulus anywhere in the strip is
dominated by the sum of its moduli at the two real endpoints. This
gives an absolutely summable majorant and a uniform bound directly
from Parseval, even when individual energy differences have either sign.
-/
noncomputable section
namespace KS.RealTime.Diagonal
open Real ComplexConjugate
open scoped InnerProductSpace

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {L : Diagonal E ι} {x : E} {D : ℝ}

structure Ready (L : Diagonal E ι) (D : ℝ) (x : E) : Prop where
  unit : ‖x‖ ≤ 1
  domain : L.Acts ((2*D:ℝ):ℂ) x (L.move (2*D:ℝ) x)
  far : ‖L.move (2*D:ℝ) x‖ ≤ 1

theorem phase_bound {z : ℂ} (hz : z ∈ strip D) (t : ℝ) :
    ‖phase z t‖ ≤ 1 + ‖phase (2*D:ℝ) t‖ := by
  rw [phase_norm,phase_norm,Complex.ofReal_re]
  rcases le_total 0 t with h|h
  · exact (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hz.1.le) h)).trans (le_add_of_nonneg_right (exp_pos _).le)
  exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_right
    (neg_le_neg hz.2.le) h)).trans (le_add_of_nonneg_left zero_le_one)

theorem Ready.at_point (h : L.Ready D x) {z : ℂ} (hz : z ∈ strip D) :
    L.Acts z x (L.move z x) ∧ ‖L.move z x‖ ≤ 2 := by
  let y := L.move (2*D:ℝ) x
  have H := L.of_bound z x (v := (L.b.repr x).toNorm + (L.b.repr y).toNorm) (fun i => by
    change _ ≤ ‖‖(L.b.repr x) i‖ + ‖(L.b.repr y) i‖‖
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),HilbertBasis.repr_apply_apply,
      HilbertBasis.repr_apply_apply,h.domain i,norm_mul,norm_mul]
    simpa only [add_mul,one_mul] using
      mul_le_mul_of_nonneg_right (phase_bound hz (L.energy i)) (norm_nonneg ⟪L.b i,x⟫_ℂ))
  refine ⟨H.1,H.2.trans ((norm_add_le _ _).trans ?_)⟩
  rw [lp.norm_toNorm,lp.norm_toNorm,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  exact (add_le_add h.unit h.far).trans_eq (by norm_num)

theorem spectral_series (L : Diagonal E ι) (a : ι → ℂ)
    (h₀ : Summable a) (h₁ : Summable fun i => phase (2*D:ℝ) (L.energy i) * a i) :
    DifferentiableOn ℂ (fun z => ∑' i, phase z (L.energy i) * a i) (strip D) := by
  apply Complex.differentiableOn_tsum_of_summable_norm
    (F := fun i z => phase z (L.energy i) * a i) (h₀.norm.add h₁.norm)
  · intro i
    unfold phase
    fun_prop
  · exact isOpen_Ioo.preimage Complex.continuous_re
  intro i z hz
  simp only [norm_mul]
  simpa only [add_mul,one_mul] using
    mul_le_mul_of_nonneg_right (phase_bound hz (L.energy i)) (norm_nonneg (a i))

theorem Ready.right (h : L.Ready D x) (v : E) :
    DifferentiableOn ℂ (fun z => ⟪v,L.move z x⟫_ℂ) (strip D) := by
  refine (L.spectral_series _ (L.b.summable_inner_mul_inner v x) ?_).congr ?_
  · apply (L.b.summable_inner_mul_inner v (L.move (2*D:ℝ) x)).congr
    intro i
    rw [h.domain i]
    ring
  intro z hz
  rw [← L.b.tsum_inner_mul_inner]
  apply tsum_congr
  intro i
  rw [(h.at_point hz).1 i]
  ring

theorem Ready.left (h : L.Ready D x) (v : E) :
    DifferentiableOn ℂ (fun z => ⟪L.move (conj z) x,v⟫_ℂ) (strip D) := by
  refine (L.spectral_series _ (L.b.summable_inner_mul_inner x v) ?_).congr ?_
  · apply (L.b.summable_inner_mul_inner (L.move (2*D:ℝ) x) v).congr
    intro i
    rw [← inner_conj_symm,h.domain i,map_mul,phase_conj,Complex.conj_ofReal,inner_conj_symm]
    ring
  intro z hz
  have hc : conj z ∈ strip D := hz
  rw [← L.b.tsum_inner_mul_inner]
  apply tsum_congr
  intro i
  rw [← inner_conj_symm,(h.at_point hc).1 i,map_mul,phase_conj,starRingEnd_self_apply,
    inner_conj_symm,mul_assoc]

theorem Acts.shift {u : ℝ} (h : L.Acts u x (L.move u x)) (t : ℝ) :
    L.move (u + imaginary t) x = L.U t (L.move u x) := by
  rw [add_comm]
  exact (h.add (L.U_acts t _)).eq

theorem Acts.reflection {u : ℝ}
    (h : L.Acts u x (L.move u x)) (h₂ : L.Acts (2*u:ℝ) x (L.move (2*u:ℝ) x)) :
    ‖x-L.move u x‖^2 = (⟪x,x⟫_ℂ - 2*⟪x,L.move u x⟫_ℂ + ⟪x,L.move (2*u:ℝ) x⟫_ℂ).re := by
  have ha : L.Acts (u:ℂ) (L.move u x) (L.move (2*u:ℝ) x) := by
    intro i
    rw [h₂ i,h i, two_mul,Complex.ofReal_add,phase_add,mul_assoc]
  have he : ⟪L.move u x,L.move u x⟫_ℂ = ⟪x,L.move (2*u:ℝ) x⟫_ℂ := by
    have h' := h.inner (v := L.move u x) (by rw [Complex.conj_ofReal]; exact ha.move)
    rwa [Complex.conj_ofReal,ha.eq] at h'
  rw [← he,norm_sub_sq (𝕜 := ℂ),inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K (L.move _ _)]
  simp [← Complex.ofReal_pow]

end KS.RealTime.Diagonal
