import KSRefinement.SpectralExistence

/-!
# Uniform density of finite sums of full-space eigenfunctions

Repeated application of the shifted differential operator to a polynomial
stays in the polynomial domain. Its L² norm controls all spectral coefficients
with arbitrarily large powers of the energy. This compensates for both the
growth of eigenfunction sup norms and eigenvalue multiplicities.
-/

noncomputable section
namespace KS
open Filter Topology Set
open scoped InnerProductSpace

namespace Graded
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] (H : Graded X)

omit [CompleteSpace X] in
theorem shift_mem (p : H.D) : H.shift p ∈ H.D := by
  obtain ⟨n,hn⟩ := (H.core p.val).mp p.property
  rw [H.shift_eq]
  exact H.D.add_mem (H.D.add_mem p.property (H.mem (H.stable n p hn)))
    (H.mem (H.band n _ hn))

theorem coeff_growth (p : H.D) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {e : ℝ} {u : X}, H.State e u → (1+e)^k * ‖⟪u,p.val⟫_ℂ‖ ≤ C := by
  induction k generalizing p with
  | zero =>
    refine ⟨‖p.val‖,norm_nonneg _,fun {e u} hu => ?_⟩
    simpa only [pow_zero,one_mul,hu.norm] using norm_inner_le_norm u p.val
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih ⟨H.shift p,H.shift_mem p⟩
    refine ⟨C,hC,fun {e u} hu => ?_⟩
    have hw := H.R_weak p (((1+e : ℝ) : ℂ) • u)
    rw [hu.solve,inner_smul_right] at hw
    have hs : ‖⟪u,H.shift p⟫_ℂ‖ = (1+e) * ‖⟪u,p.val⟫_ℂ‖ := by
      rw [norm_inner_symm,hw,norm_mul,Complex.norm_real,Real.norm_of_nonneg
        (add_nonneg zero_le_one hu.nonneg),norm_inner_symm]
    rw [pow_succ,mul_assoc,← hs]
    exact h hu

end Graded

namespace Hamiltonian.Poly.Family
open Wilson Energy

variable {N : ℕ} [NeZero N] {G a : ℝ} {hG : 0 < G} (B : Family N hG a)

theorem nonneg (i : ℕ) : 0 ≤ B.energy i := (B.state i).nonneg

@[simp] theorem lift (i : ℕ) : liftC N (B.φ i) = B.b i := (B.represents i).lift

def band : Submodule ℂ (CF N) := Submodule.span ℂ (range B.φ)

theorem mem_band (i : ℕ) : B.φ i ∈ B.band := Submodule.subset_span (mem_range_self i)

theorem expand (p : core N) :
    HasSum (fun i => ⟪B.b i,p.val⟫_ℂ • B.φ i) (rep p) := by
  obtain ⟨C,hC,h⟩ := (model N hG a).coeff_growth p (order N + (degrees N + 2))
  let f := fun i => ⟪B.b i,p.val⟫_ℂ • B.φ i
  have hs : Summable f := by
    apply Summable.of_norm_bounded _
      ((B.toBasis.summable_inverse (growth N hG a)).mul_left (B.C*C))
    intro i
    have he := B.nonneg i
    have hB := B.pos
    unfold f
    rw [norm_smul,mul_one_div,le_div_iff₀ (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (B.bound i) (norm_nonneg _)) (by positivity))
    have ht := h (B.state i)
    rw [pow_add] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hB.le)
    exact le_of_eq (by ring)
  have hx := hs.hasSum.map (liftC N) (liftC N).continuous
  have hy := B.b.hasSum_repr p.val
  simp only [f,Function.comp_def,map_smul,lift] at hx
  simp only [HilbertBasis.repr_apply_apply] at hy
  have he : (∑' i, f i) = rep p := lift_inj _ ((hx.unique hy).trans (lift_rep p).symm)
  exact he ▸ hs.hasSum

theorem dense : Dense (B.band : Set (CF N)) := by
  intro f
  refine closure_minimal ?_ isClosed_closure (dense_algebra N f)
  intro p hp
  let q : core N := ⟨liftC N p,⟨p,hp,rfl⟩⟩
  have hq : rep q = p := lift_inj _ (lift_rep q)
  rw [← hq]
  apply isClosed_closure.mem_of_tendsto (B.expand q).tendsto_sum_nat
  exact Eventually.of_forall fun n => subset_closure
    (B.band.sum_mem fun i _ => B.band.smul_mem _ (B.mem_band i))

end Hamiltonian.Poly.Family
end KS
