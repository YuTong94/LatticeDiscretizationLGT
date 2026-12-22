import KSRefinement.RealTime.KernelVectors

/-!
# Trace of a product of two square-summable column families

Only one fixed energy basis is used for the two families of columns.
The diagonal defining the trace may use any orthonormal basis.
-/
noncomputable section
namespace KS.RealTime
open MeasureTheory Wilson Hamiltonian ContinuousLinearMap
open scoped InnerProductSpace

theorem trace_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : HilbertBasis ℕ ℂ E) (F H : E →L[ℂ] E) (y : ℕ → E)
    (h : ∀ i v, ⟪y i,v⟫_ℂ = ⟪e i,H v⟫_ℂ)
    (hF : Summable fun i => ‖F (e i)‖^2) (hy : Summable fun i => ‖y i‖^2) :
    Gibbs.HasTrace (F * H) (∑' i, ⟪y i,F (e i)⟫_ℂ) := by
  let : CompleteSpace E := e.repr.toIsometryEquiv.completeSpace
  intro b
  let f := fun p : ℕ × ℕ => ⟪y p.1,b p.2⟫_ℂ * ⟪b p.2,F (e p.1)⟫_ℂ
  let g := fun p : ℕ × ℕ => ‖⟪y p.1,b p.2⟫_ℂ‖^2 + ‖⟪F (e p.1),b p.2⟫_ℂ‖^2
  have hg (i : ℕ) : HasSum (fun j => g (i,j)) (‖y i‖^2+‖F (e i)‖^2) :=
    (Parseval.squares b (y i)).add (Parseval.squares b (F (e i)))
  have hs : Summable g := by
    refine (summable_prod_of_nonneg (f := g)
      (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).mpr ⟨fun i => (hg i).summable,?_⟩
    change Summable (fun i => ∑' j, g (i,j))
    simp_rw [fun i => (hg i).tsum_eq]
    exact hy.add hF
  have hf : Summable f := by
    refine Summable.of_norm_bounded hs ?_
    rintro ⟨i,j⟩
    simp only [g,f,norm_mul,norm_inner_symm (b j) (F (e i))]
    nlinarith [sq_nonneg (‖⟪y i,b j⟫_ℂ‖ - ‖⟪F (e i),b j⟫_ℂ‖)]
  have hr (i : ℕ) : HasSum (fun j => f (i,j)) ⟪y i,F (e i)⟫_ℂ :=
    b.hasSum_inner_mul_inner (y i) (F (e i))
  have hc (j : ℕ) : HasSum (fun i => f (i,j)) ⟪b j,(F * H) (b j)⟫_ℂ := by
    change HasSum _ ⟪b j,F (H (b j))⟫_ℂ
    rw [← adjoint_inner_left]
    refine (e.hasSum_inner_mul_inner (adjoint F (b j)) (H (b j))).congr_fun fun i => ?_
    dsimp only [f]
    rw [h,adjoint_inner_left,mul_comm]
  rw [(hf.hasSum.prod_fiberwise hr).tsum_eq]
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hf.hasSum).prod_fiberwise hc

theorem kernel_trace {N : ℕ} [NeZero N] {G a : ℝ} {B : Spectrum N G a}
    {P Q : SlabKernel N} {y : ℕ → B.sector} (F H : B.sector →L[ℂ] B.sector)
    (hp : KernelColumns B P (fun i => F (B.basis i))) (hq : KernelColumns B Q y)
    (h : ∀ i v, ⟪y i,v⟫_ℂ = ⟪B.basis i,H v⟫_ℂ) :
    Gibbs.HasTrace (F * H) ((∫ U, ∫ V, Q U V * P U V
      ∂spatialHaar N ∂spatialHaar N : ℝ):ℂ) := by
  rw [← column_pair hq hp]
  exact trace_pair B.basis F H y h hp.finite hq.finite

end KS.RealTime
