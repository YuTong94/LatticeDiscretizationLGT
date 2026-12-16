import KSRefinement.PaperHaar
import KSRefinement.WilsonLoopOperators

/-!
# Matrix-valued link operators and the scalar physical insertion

Use the vector-valued L² realization of the kinematic space tensored
with the defining two-dimensional representation. Ordered path products
act on that same space before the two diagonal entries are added.
-/

noncomputable section
namespace KS.Paper
open Wilson MeasureTheory
open scoped InnerProductSpace Matrix

abbrev Spinor := EuclideanSpace ℂ (Fin 2)
abbrev SpinorL2 (N : ℕ) [NeZero N] := Lp Spinor 2 (spatialHaar N)

def spin (q : SU2) : Spinor →ₗ[ℂ] Spinor := Matrix.toEuclideanLin (fundamental q)

theorem spin_norm (q : SU2) (v : Spinor) : ‖spin q v‖ = ‖v‖ := by
  have h := Matrix.mem_unitaryGroup_iff'.mp
    (Matrix.mem_specialUnitaryGroup_iff.mp (fundamental_mem q)).1
  rw [Matrix.star_eq_conjTranspose] at h
  have e : ⟪spin q v,spin q v⟫_ℂ = ⟪v,v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      spin, Matrix.piLp_equiv_toEuclideanLin_apply, dotProduct_comm, Matrix.star_mulVec,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec, dotProduct_comm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), e]

theorem spin_mul (p q : SU2) (v : Spinor) :
    spin (p*q) v = spin p (spin q v) := by
  apply (WithLp.equiv 2 (Fin 2 → ℂ)).injective
  simp only [spin, Matrix.piLp_equiv_toEuclideanLin_apply, fundamental_mul, Matrix.mulVec_mulVec]

theorem spin_one (v : Spinor) : spin 1 v = v := by
  have h : fundamental 1 = 1 := congrArg Subtype.val (map_one fundamentalEquiv)
  apply (WithLp.equiv 2 (Fin 2 → ℂ)).injective
  rw [spin, Matrix.piLp_equiv_toEuclideanLin_apply, h, Matrix.one_mulVec]

theorem continuous_spin : Continuous (fun p : SU2 × Spinor => spin p.1 p.2) :=
  (PiLp.continuous_equiv_symm 2 (fun _ : Fin 2 => ℂ)).comp
    ((continuous_fundamental.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_equiv 2 (fun _ : Fin 2 => ℂ)).comp continuous_snd))

variable {N : ℕ} [NeZero N]

namespace SpinorL2

variable (g : Config N → SU2) (hg : Continuous g)

private theorem measure_pair (hg : Continuous g) (x : SpinorL2 N) :
    AEStronglyMeasurable (fun U => (g U, x U)) (spatialHaar N) := by
  have ht : AEStronglyMeasurable g (spatialHaar N) := hg.aestronglyMeasurable
  exact ht.prodMk (Lp.memLp x).1

private theorem measurable_action (A : SU2 → Spinor →ₗ[ℂ] Spinor)
    (hA : Continuous fun p : SU2 × Spinor => A p.1 p.2)
    (hg : Continuous g) (x : SpinorL2 N) :
    AEStronglyMeasurable (fun U => A (g U) (x U)) (spatialHaar N) :=
  hA.comp_aestronglyMeasurable (measure_pair g hg x)

private theorem integrable (hg : Continuous g) (x : SpinorL2 N) :
    MemLp (fun U => spin (g U) (x U)) 2 (spatialHaar N) := by
  apply (Lp.memLp x).of_le (measurable_action g spin continuous_spin hg x)
  exact ae_of_all _ fun U => (spin_norm (g U) (x U)).le

def applySpin (x : SpinorL2 N) := (integrable g hg x).toLp _

theorem pointwise (x : SpinorL2 N) :
    ∀ᵐ U ∂spatialHaar N, applySpin g hg x U = spin (g U) (x U) :=
  (integrable g hg x).coeFn_toLp

private def linear : SpinorL2 N →ₗ[ℂ] SpinorL2 N where
  toFun := applySpin g hg
  map_add' x y := by
    apply Lp.ext
    filter_upwards [pointwise g hg (x+y), pointwise g hg x, pointwise g hg y,
      Lp.coeFn_add x y, Lp.coeFn_add (applySpin g hg x) (applySpin g hg y)] with U h h₁ h₂ hx hy
    exact h.trans (by rw [hx, Pi.add_apply, map_add, ← h₁, ← h₂]; exact hy.symm)
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [pointwise g hg (c • x), pointwise g hg x, Lp.coeFn_smul c x,
      Lp.coeFn_smul c (applySpin g hg x)] with U h h₁ hx hy
    exact h.trans (by rw [hx, Pi.smul_apply, map_smul, ← h₁]; exact hy.symm)

def multiplier : SpinorL2 N →L[ℂ] SpinorL2 N :=
  (linear g hg).mkContinuous 1 (by
    intro x
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [pointwise g hg x] with U h
    change ‖applySpin g hg x U‖ ≤ ‖x U‖
    rw [h,spin_norm])

theorem multiplier_apply (x : SpinorL2 N) :
    ∀ᵐ U ∂spatialHaar N, multiplier g hg x U = spin (g U) (x U) :=
  pointwise g hg x

end SpinorL2

namespace SpinorL2

variable {x y z : Vertex N} (V : Config N → Config N) (hV : Continuous V)

omit [NeZero N] in
private theorem path_continuous (hV : Continuous V) (p : Path x y) :
    Continuous (fun U => holonomy (V U) p) :=
  ((continuous_holonomy p).comp hV).subtype_mk _

/-- Ordered parallel transport on vector-valued wave functions. -/
def pathOperator (p : Path x y) : SpinorL2 N →L[ℂ] SpinorL2 N :=
  multiplier _ (path_continuous V hV p)

theorem path_apply (p : Path x y) (f : SpinorL2 N) :
    ∀ᵐ U ∂spatialHaar N, pathOperator V hV p f U = spin (holonomy (V U) p) (f U) :=
  multiplier_apply _ (path_continuous V hV p) f

theorem link_apply (x : Vertex N) (i : Fin 2) (f : SpinorL2 N) :
    ∀ᵐ U ∂spatialHaar N, pathOperator V hV (.edge x i) f U =
      Matrix.toEuclideanLin (fundamental (V U x i)) (f U) :=
  path_apply V hV _ f

theorem path_nil (x : Vertex N) : pathOperator V hV (.nil x) = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [path_apply V hV (.nil x) f] with U h
  exact h.trans (spin_one _)

theorem path_join (p : Path x y) (q : Path y z) :
    pathOperator V hV (p.join q) = pathOperator V hV p * pathOperator V hV q := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [path_apply V hV (p.join q) f,
    path_apply V hV p (pathOperator V hV q f), path_apply V hV q f] with U h hp hq
  exact h.trans (by rw [holonomy, spin_mul, ← hq]; exact hp.symm)

theorem path_reverse (p : Path x y) :
    pathOperator V hV p * pathOperator V hV p.rev = 1 ∧
    pathOperator V hV p.rev * pathOperator V hV p = 1 := by
  rw [← path_join, ← path_join]
  constructor
  · apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [path_apply V hV (p.join p.rev) f] with U h
    exact h.trans (by rw [holonomy, holonomy, mul_inv_cancel, spin_one]; rfl)
  · apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [path_apply V hV (p.rev.join p) f] with U h
    exact h.trans (by rw [holonomy, holonomy, inv_mul_cancel, spin_one]; rfl)

end SpinorL2

namespace SpinorL2

def injection (i : Fin 2) : ℂ →L[ℂ] Spinor :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single i 1)

private theorem injection_apply (i : Fin 2) (z : ℂ) :
    injection i z = z • (EuclideanSpace.single i 1 : Spinor) := rfl

private theorem spin_basis (q : SU2) (i : Fin 2) :
    spin q (EuclideanSpace.single i 1) = (WithLp.equiv 2 (Fin 2 → ℂ)).symm
      ((fundamental q).transpose i) := by
  apply (WithLp.equiv 2 (Fin 2 → ℂ)).injective
  rw [spin, Matrix.piLp_equiv_toEuclideanLin_apply, WithLp.equiv_single,
    Matrix.mulVec_single_one, Equiv.apply_symm_apply]

private theorem spin_diagonal (q : SU2) (i : Fin 2) (z : ℂ) :
    (spin q (injection i z)) i = fundamental q i i * z := by
  rw [injection_apply, map_smul, spin_basis, PiLp.smul_apply, smul_eq_mul, mul_comm]
  rfl

def diagonal (A : SpinorL2 N →L[ℂ] SpinorL2 N) (i : Fin 2) :
    SpatialL2 N →L[ℂ] SpatialL2 N :=
  ((EuclideanSpace.proj i : Spinor →L[ℂ] ℂ).compLpL 2 (spatialHaar N)).comp
    (A.comp ((injection i).compLpL 2 (spatialHaar N)))

/-- Half of the trace in the two-dimensional factor only. -/
def halfTrace (A : SpinorL2 N →L[ℂ] SpinorL2 N) : SpatialL2 N →L[ℂ] SpatialL2 N :=
  (2:ℂ)⁻¹ • (diagonal A 0 + diagonal A 1)

variable {x y : Vertex N} (V : Config N → Config N) (hV : Continuous V)

theorem diagonal_apply (p : Path x y) (i : Fin 2) (f : SpatialL2 N) :
    ∀ᵐ U ∂spatialHaar N, diagonal (pathOperator V hV p) i f U =
        fundamental (holonomy (V U) p) i i * f U := by
  let v := (injection i).compLpL 2 (spatialHaar N) f
  let A := pathOperator V hV p
  let πi : Spinor →L[ℂ] ℂ := EuclideanSpace.proj i
  filter_upwards [(injection i).coeFn_compLpL f, path_apply V hV p v, πi.coeFn_compLpL (A v)]
    with U hf hp hπ
  refine hπ.trans ?_
  change (pathOperator V hV p v U) i = _
  rw [hp]
  have hv : v U = injection i (f U) := hf
  rw [hv,spin_diagonal]

theorem halfTrace_apply (p : Path x y) (f : SpatialL2 N) :
    ∀ᵐ U ∂spatialHaar N, halfTrace (pathOperator V hV p) f U =
      (fundamental (holonomy (V U) p)).trace / 2 * f U := by
  let A := pathOperator V hV p
  filter_upwards [diagonal_apply V hV p 0 f, diagonal_apply V hV p 1 f,
    Lp.coeFn_add (diagonal A 0 f) (diagonal A 1 f),
    Lp.coeFn_smul ((2:ℂ)⁻¹) (diagonal A 0 f + diagonal A 1 f)] with U h₀ h₁ ha hs
  refine hs.trans ?_
  change (2:ℂ)⁻¹ * ((diagonal A 0 f + diagonal A 1 f) U) = _
  rw [ha,Pi.add_apply,h₀,h₁,Matrix.trace_fin_two]
  ring

end SpinorL2

variable (M : Model N) (n : ℕ)

private theorem continuous_at_time (s : ℝ) : Continuous (M.flow n s) :=
  (Energy.exists_continuous_flow (N*2^n)
    (show 0 < M.a₀ / 2^n from div_pos M.spacing_pos (by positivity))).choose_spec.2 s

/-- The color trace is taken separately for each rectangle. -/
def tracedLoop (r : Rectangle) : SpatialL2 (N * 2^n) →L[ℂ] SpatialL2 (N * 2^n) :=
  SpinorL2.halfTrace (SpinorL2.pathOperator (M.flow n r.time) (continuous_at_time M n r.time)
    (r.onMesh N n).path)

theorem tracedLoop_restrict (r : Rectangle) (f : M.Space n) :
    (M.insertionOperator [r] n f).val = tracedLoop M n r f.val := by
  apply Lp.ext
  filter_upwards [M.loop_multiplier n r f, SpinorL2.halfTrace_apply (M.flow n r.time)
    (continuous_at_time M n r.time) (r.onMesh N n).path f.val] with U hm ht
  exact hm.trans ht.symm

/-- Full-space product on the original wave function equals the
physical insertion used in the numerator of the thermal trace. -/
theorem tracedLoop_product (γ : List Rectangle) (f : M.Space n) :
    ((γ.map (fun r => M.insertionOperator [r] n)).prod f).val =
      (γ.map (tracedLoop M n)).prod f.val := by
  induction γ with
  | nil => rfl
  | cons r γ ih =>
    simp only [List.map_cons,List.prod_cons,ContinuousLinearMap.mul_apply]
    rw [tracedLoop_restrict,ih]

end KS.Paper
