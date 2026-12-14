import KSRefinement.InfiniteSector
import KSRefinement.UniformEvaluation
import KSRefinement.SeriesLimit
import KSRefinement.DifferentiatedLimit

/-!
# Existence of regular finite-lattice spectra

The resolvent eigenvectors have continuous representatives in the
pointwise differential domain. These representatives solve the original
Hamiltonian equation on every configuration. All constants in this
construction may depend on the fixed lattice and its couplings.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Filter Topology MeasureTheory

variable {N : ℕ} [NeZero N] {G a E : ℝ} {u : SpatialL2 N}

def order (N : ℕ) [NeZero N] := degrees N + 2

structure Represents (G a E : ℝ) (u : SpatialL2 N) (f : CF N) : Prop where
  lift : liftC N f = u
  domain : Domain (f : Wave N)
  eigen : ∀ U, H G a f U = (E : ℂ) * f U

theorem Represents.ae {f : CF N} (h : Represents G a E u f) :
    ∀ᵐ U ∂spatialHaar N, u U = f U := h.lift ▸ lift_ae f

theorem Represents.test {f : CF N} (h : Represents G a E u f) :
    Test G a (f : Wave N) := by
  refine ⟨f.continuous,h.domain,?_⟩
  rw [funext h.eigen]
  exact continuous_const.mul f.continuous

private theorem first {hG : 0 < G} (hu : (model N hG a).State E u)
    (e : Link N) (j : Fin 3) :
    ∃ g, Along (fun n => derivative e j ((model N hG a).trunc n u)) g := by
  let L := (toCF N).comp (derivative e j)
  have hL : ∀ n (p : core N), p.val ∈ F N n → ‖L p‖ ≤ (1+(n:ℝ))^(degrees N + 1) * ‖p‖ := by
    intro n p hp
    refine (uniform _ (derivative_mem e j p hp)).trans ?_
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (diff_le p hp e j) (by positivity)
  obtain ⟨_,_,h⟩ := (model N hG a).extend_bound _ L hL
  exact (h hu).imp fun _ hv => hv.1

private theorem second {hG : 0 < G} (hu : (model N hG a).State E u)
    (e : Link N) (j : Fin 3) :
    ∃ g, Along (fun n => derivative e j (derivative e j ((model N hG a).trunc n u))) g := by
  let L := ((toCF N).comp (derivative e j)).comp (derivative e j)
  have hL : ∀ n (p : core N), p.val ∈ F N n → ‖L p‖ ≤ (1+(n:ℝ))^(degrees N + 2) * ‖p‖ := by
    intro n p hp
    have hd := derivative_mem e j p hp
    refine (uniform _ (derivative_mem e j _ hd)).trans ?_
    rw [pow_add,mul_assoc,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((diff_le _ hd e j).trans
      (mul_le_mul_of_nonneg_left (diff_le p hp e j) (by positivity))) (by positivity)
  obtain ⟨_,_,h⟩ := (model N hG a).extend_bound _ L hL
  exact (h hu).imp fun _ hv => hv.1

private theorem identify {hG : 0 < G} (hu : (model N hG a).State E u)
    {f : CF N} (hf : Along (fun n => (model N hG a).trunc n u) f) :
    Represents G a E u f := by
  choose r hr using first hu
  choose q hq using second hu
  obtain ⟨hd,hD⟩ := hf.regular hr hq
  have hl : liftC N f = u := tendsto_nhds_unique hf.lift ((model N hG a).tendsto_lo u)
  have hr' := hf.resolvent hq hG a
  rw [hl] at hr'
  have hs := (model N hG a).R_injective (hr'.trans hu.solve.symm)
  rw [Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul] at hs
  have he : assemble G a f q = (E:ℂ) • f := by
    apply lift_inj N
    rw [map_smul,hl]
    exact add_left_cancel hs
  refine ⟨hl,hd,fun U => ?_⟩
  rw [← assemble_apply G a q hD,he]
  rfl

theorem regularity (N : ℕ) [NeZero N] (hG : 0 < G) (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : ℝ} {u : SpatialL2 N}, (model N hG a).State E u →
      ∃ f : CF N, Represents G a E u f ∧ ‖f‖ ≤ C * (1+E)^order N := by
  obtain ⟨C,hC,h⟩ := (model N hG a).extend_bound (degrees N) (toCF N)
    (fun _ p hp => uniform p hp)
  refine ⟨C,hC,fun {E u} hu => ?_⟩
  obtain ⟨f,hf,hb⟩ := h hu
  exact ⟨f,identify hu hf,hb⟩

structure Family (N : ℕ) [NeZero N] (hG : 0 < G) (a : ℝ)
    extends (model N hG a).Basis where
  φ : ℕ → CF N
  represents : ∀ i, Represents G a (energy i) (b i) (φ i)
  C : ℝ
  pos : 0 < C
  bound : ∀ i, ‖φ i‖ ≤ C * (1+energy i)^order N

theorem family (N : ℕ) [NeZero N] (hG : 0 < G) (a : ℝ) :
    Nonempty (Family N hG a) := by
  obtain ⟨b⟩ := full_basis N hG a
  obtain ⟨C,hC,h⟩ := regularity N hG a
  choose f hf hb using fun i => h (b.state i)
  exact ⟨⟨b,f,hf,C,hC,hb⟩⟩

theorem spectrum (N : ℕ) [NeZero N] (hG : 0 < G) (a : ℝ) :
    Nonempty (Spectrum N G a) := by
  obtain ⟨b,e,he⟩ := physical_basis N hG a
  obtain ⟨_,_,h⟩ := regularity N hG a
  choose f hf _ using fun i => h (he i)
  exact ⟨⟨sector N,physical,b,fun i => f i,fun i => (hf i).ae,fun i => (f i).continuous,
    fun i => (hf i).domain,e,fun i => (hf i).eigen⟩⟩

end KS.Hamiltonian.Poly
