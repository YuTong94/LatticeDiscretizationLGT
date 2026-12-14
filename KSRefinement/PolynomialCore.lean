import KSRefinement.Physical
import KSRefinement.WordRank
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Dense polynomial subspaces of spatial L²

Polynomials separate configurations and form a star algebra. Uniform
density followed by density of continuous functions gives the core. Full
support of product Haar measure supplies unique continuous representatives.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy MeasureTheory Module Set
open scoped InnerProductSpace

abbrev CF (N : ℕ) := C(Config N, ℂ)

variable {N : ℕ}

def algebra (N : ℕ) : StarSubalgebra ℂ (CF N) where
  carrier := {f | ∃ d, (f : Wave N) ∈ space N d}
  add_mem' := by
    rintro f g ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨max m n,(space _ _).add_mem (mono (le_max_left _ _) hm) (mono (le_max_right _ _) hn)⟩
  mul_mem' := by
    rintro f g ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨_,mul_mem hm hn⟩
  algebraMap_mem' c := by
    refine ⟨0,?_⟩
    exact const_mem (N := N) 0 c
  star_mem' := by
    rintro f ⟨m,hm⟩
    exact ⟨m,star_mem hm⟩

theorem separates (N : ℕ) : (algebra N).SeparatesPoints := by
  intro U V h
  by_contra hl
  apply h
  funext x l
  apply Subtype.ext
  apply ext_inner_left ℝ
  intro v
  apply Complex.ofReal_injective
  by_contra he
  let a : Letter N := ((x,l),v)
  exact hl ⟨X a,⟨⟨X a,cont_X a⟩,⟨1,X_mem a⟩,rfl⟩,he⟩

theorem dense_algebra (N : ℕ) : Dense (algebra N : Set (CF N)) := by
  intro f
  change f ∈ (algebra N).topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (separates N)]
  simp

def cut (N d : ℕ) : Submodule ℂ (CF N) :=
  (space N d).comap (ContinuousMap.coeFnLinearMap ℂ)

variable [NeZero N]

scoped instance prob (N : ℕ) [NeZero N] : IsProbabilityMeasure (spatialHaar N) :=
  Projection.config_probability N

scoped instance leftHaar (N : ℕ) [NeZero N] : (spatialHaar N).IsMulLeftInvariant :=
  Parseval.spatial_left N

scoped instance rightHaar (N : ℕ) [NeZero N] : (spatialHaar N).IsMulRightInvariant :=
  Parseval.spatial_right N

scoped instance support (N : ℕ) [NeZero N] : (spatialHaar N).IsOpenPosMeasure :=
  isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ
    (by rw [measure_univ]; exact one_ne_zero)

def liftC (N : ℕ) [NeZero N] : CF N →L[ℂ] SpatialL2 N :=
  ContinuousMap.toLp 2 (spatialHaar N) ℂ

theorem lift_ae (f : CF N) :
    ∀ᵐ U ∂spatialHaar N, liftC N f U = f U := ContinuousMap.coeFn_toLp _ _

theorem lift_inj (N : ℕ) [NeZero N] : Function.Injective (liftC N) :=
  ContinuousMap.toLp_injective _

theorem lift_dense (N : ℕ) [NeZero N] : DenseRange (liftC N) :=
  ContinuousMap.toLp_denseRange ℂ (spatialHaar N) ℂ (by norm_num)

theorem separable (N : ℕ) [NeZero N] : TopologicalSpace.SeparableSpace (SpatialL2 N) :=
  (lift_dense N).separableSpace (liftC N).continuous

theorem lift_inner (f g : CF N) :
    ⟪liftC N f,liftC N g⟫_ℂ = ∫ U, ⟪f U,g U⟫_ℂ ∂spatialHaar N := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lift_ae f,lift_ae g] with U hf hg
  rw [hf,hg]

theorem lift_sq (f : CF N) :
    ‖liftC N f‖^2 = ∫ U, ‖f U‖^2 ∂spatialHaar N := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← integral_complex_ofReal]
  have h := lift_inner f f
  rw [inner_self_eq_norm_sq_to_K] at h
  exact h.trans (integral_congr_ae (ae_of_all _ fun U => by
    change ⟪f U,f U⟫_ℂ = ((‖f U‖^2 : ℝ) : ℂ)
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl))

def F (N d : ℕ) [NeZero N] : Submodule ℂ (SpatialL2 N) :=
  (cut N d).map (liftC N).toLinearMap

def core (N : ℕ) [NeZero N] : Submodule ℂ (SpatialL2 N) :=
  (algebra N).toSubalgebra.toSubmodule.map (liftC N).toLinearMap

theorem lift_mem {d : ℕ} {f : CF N} (hf : (f : Wave N) ∈ space N d) :
    liftC N f ∈ F N d := ⟨f,hf,rfl⟩

theorem mem_F {d : ℕ} {f : CF N} : liftC N f ∈ F N d ↔ (f : Wave N) ∈ space N d := by
  refine ⟨?_,lift_mem⟩
  rintro ⟨g,hg,he⟩
  exact (lift_inj _ he : g = f) ▸ (show (g : Wave N) ∈ space N d from hg)

theorem F_mono (N : ℕ) [NeZero N] : Monotone (fun n => F N n) := by
  rintro m n h _ ⟨f,hf,rfl⟩
  exact lift_mem (f := f) (mono h hf)

theorem mem_core (x : SpatialL2 N) : x ∈ core N ↔ ∃ n, x ∈ F N n := by
  constructor
  · rintro ⟨f,⟨d,hf⟩,rfl⟩
    exact ⟨d,f,hf,rfl⟩
  rintro ⟨d,f,hf,rfl⟩
  exact ⟨f,⟨d,hf⟩,rfl⟩

theorem dense_core (N : ℕ) [NeZero N] : Dense (core N : Set (SpatialL2 N)) :=
  (lift_dense N).dense_image (liftC N).continuous (dense_algebra N)

def intoSpace (N d : ℕ) : cut N d →ₗ[ℂ] space N d where
  toFun f := ⟨f.val,f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NeZero N] in
theorem intoSpace_inj (d : ℕ) : Function.Injective (intoSpace N d) := by
  intro f g h
  exact Subtype.ext (ContinuousMap.ext (congrFun (congrArg Subtype.val h)))

instance finite_cut (N d : ℕ) [NeZero N] : FiniteDimensional ℂ (cut N d) :=
  FiniteDimensional.of_injective _ (intoSpace_inj d)

instance finite_F (N d : ℕ) [NeZero N] : FiniteDimensional ℂ (F N d) := by
  unfold F
  infer_instance

theorem F_rank (N d : ℕ) [NeZero N] :
    finrank ℂ (F N d) ≤ (1+d)^Fintype.card (Index N) :=
  (Submodule.finrank_map_le _ _).trans
    ((LinearMap.finrank_le_finrank_of_injective (intoSpace_inj d)).trans (rank N d))

def rep (p : core N) : CF N := p.property.choose

theorem rep_mem (p : core N) : ∃ d, (rep p : Wave N) ∈ space N d :=
  p.property.choose_spec.1

@[simp] theorem lift_rep (p : core N) : liftC N (rep p) = p.val :=
  p.property.choose_spec.2

theorem rep_cut {p : core N} {d : ℕ} : (rep p : Wave N) ∈ space N d ↔ p.val ∈ F N d := by
  rw [← mem_F,lift_rep]

end KS.Hamiltonian.Poly
