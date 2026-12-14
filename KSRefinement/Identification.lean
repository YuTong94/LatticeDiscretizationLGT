import KSRefinement.PhysicalExistence

/-!
# Identification and uniqueness at fixed cutoff

Every continuous test function with continuous image belongs to the
self-adjoint graph. The physical basis of any Spectrum diagonalizes the
restriction of that graph. The kernel is unique at every positive time,
so the slab law is independent of the eigenbasis and kernel choices.
-/

noncomputable section
namespace KS.Hamiltonian
open Wilson Energy MeasureTheory Filter Topology
open scoped InnerProductSpace LinearPMap

variable {N : ℕ} [NeZero N] {G a t : ℝ}

namespace Poly

theorem Graph.solve {f h : CF N} (hf : Graph G a f h) (hG : 0 < G) :
    (model N hG a).R (liftC N (f+h)) = liftC N f := by
  obtain ⟨B⟩ := family N hG a
  obtain ⟨p,q,hpq,hp,hq⟩ := B.approximate hf
  have ht := (((model N hG a).R.comp (liftC N)).continuous.tendsto _).comp (hp.add hq)
  have hl := ((liftC N).continuous.tendsto _).comp hp
  exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall fun n => (hpq n).solves)) hl

theorem Graph.in_operator {f h : CF N} (hf : Graph G a f h) (hG : 0 < G) :
    (liftC N f,liftC N h) ∈ (model N hG a).coreOp.closure.graph := by
  rw [Graded.closure,Graded.operator,Realization.graph]
  simpa only [map_add,add_comm] using hf.solve hG

end Poly

open Poly

namespace Spectrum
variable (D : Spectrum N G a)

theorem sector_eq : D.sector = Poly.sector N := by
  ext x
  exact (D.physical x).trans (Poly.physical x).symm

def vector (i : ℕ) : Poly.sector N :=
  ⟨(D.basis i).val,D.sector_eq ▸ (D.basis i).property⟩

theorem vector_eq (i : ℕ) :
    (D.vector i).val = liftC N ⟨D.ψ i,D.regular i⟩ := by
  apply Lp.ext
  filter_upwards [D.representative i,lift_ae (⟨D.ψ i,D.regular i⟩ : CF N)] with U h h'
  exact h.trans h'.symm

theorem physical_eigen (hG : 0 < G) (i : ℕ) :
    (D.vector i,(D.energy i : ℂ) • D.vector i) ∈ (physicalOp N hG a).graph := by
  let f : CF N := ⟨D.ψ i,D.regular i⟩
  have h : Graph G a f ((D.energy i:ℂ) • f) := ⟨D.domain i,funext (D.eigen i)⟩
  rw [physicalOp,Realization.graph]
  apply Subtype.ext
  change (model N hG a).R ((D.energy i:ℂ) • (D.vector i).val + (D.vector i).val) =
    (D.vector i).val
  rw [vector_eq]
  simpa only [map_add,map_smul,add_comm] using h.solve hG

end Spectrum

namespace Heat

def complexKernel (K : Heat N G a) (ht : 0 < t) : CK N :=
  ⟨fun x => (K.kernel t x.1 x.2 : ℂ),Complex.continuous_ofReal.comp (K.continuous t ht)⟩

theorem unique (K K' : Heat N G a) (hG : 0 < G) (ht : 0 < t) :
    K.kernel t = K'.kernel t := by
  obtain ⟨B⟩ := family N hG a
  have hop : Poly.Kernel.op (K.complexKernel ht) = Poly.Kernel.op (K'.complexKernel ht) := by
    apply B.op_ext
    intro i
    ext U : 1
    rw [Poly.Kernel.integral,Poly.Kernel.integral]
    exact (K.action_of_eigen _ (B.represents i).test (B.represents i).eigen U ht).trans
      (K'.action_of_eigen _ (B.represents i).test (B.represents i).eigen U ht).symm
  funext U V
  have he : (K.complexKernel ht).curry U = (K'.complexKernel ht).curry U :=
    row_ext fun f => DFunLike.congr_fun (DFunLike.congr_fun hop f) U
  exact Complex.ofReal_injective (DFunLike.congr_fun he V)

theorem law_unique (K K' : Heat N G a) (hG : 0 < G) (T : ℕ) [NeZero T]
    {β : ℝ} (hβ : 0 < β) : K.law T hβ = K'.law T hβ := by
  have ht := div_pos hβ (Nat.cast_pos.mpr (NeZero.pos T) : (0:ℝ) < T)
  unfold law
  simp only [K.unique K' hG ht]

end Heat

end KS.Hamiltonian

namespace KS.Model
open Wilson

variable {N : ℕ} [NeZero N] (M M' : Model N)

/-- Changes of spectral or heat data at fixed physical parameters do not
change the exact transfer measure on any dyadic mesh. -/
theorem laws_eq (ha : M.a₀ = M'.a₀) (hβ : M.β = M'.β) (hG : M.G = M'.G)
    (T : ℕ) [NeZero T] (n : ℕ) : (M.lattice T).laws n = (M'.lattice T).laws n := by
  rcases M with ⟨L,a,β,G,hL,ha₁,hβ₁,hG₁,hg,B,K⟩
  rcases M' with ⟨L',a',β',G',hL',ha₂,hβ₂,hG₂,hg',B',K'⟩
  change a = a' at ha
  change β = β' at hβ
  change G = G' at hG
  subst a' β' G'
  exact (K n).law_unique (K' n) hG₁ (T * 2^n) hβ₁

theorem trace_independent (ha : M.a₀ = M'.a₀) (hβ : M.β = M'.β) (hG : M.G = M'.G)
    (γ : List Rectangle) (n : ℕ) (b : HilbertBasis ℕ ℂ (M.Space n))
    (b' : HilbertBasis ℕ ℂ (M'.Space n)) :
    M.traceRatio γ n b = M'.traceRatio γ n b' := by
  have hi : M.insertion γ n = M'.insertion γ n := by
    unfold insertion flow
    simp only [ha]
  rw [M.trace_ratio,M'.trace_ratio,M.euclidean 1,M'.euclidean 1,hi,
    M.laws_eq M' ha hβ hG]

end KS.Model
