import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Equal-time Wilson observables on a periodic square lattice

Each link is a unit quaternion. In this model of SU(2), the normalized fundamental
trace is the real part. An indexed path records its endpoints, so a closed
observable cannot accidentally include an open Wilson line.

We treat the spatial flow as a family of maps on whole configurations. The
pointwise estimate is independent of the flow. Invariance and measurability
use the corresponding hypotheses on these maps.
-/

noncomputable section

namespace KS.Wilson

/-- The group of quaternions satisfying both unitary identities. -/
abbrev SU2 := ↥(unitary (Quaternion ℝ))

/-- Use the Borel σ-algebra for each unit quaternion and the product σ-algebra for links. -/
instance instMeasurableSpaceSU2 : MeasurableSpace SU2 := borel SU2

instance instBorelSpaceSU2 : BorelSpace SU2 := ⟨rfl⟩

instance instSecondCountableTopologySU2 : SecondCountableTopology SU2 := by
  haveI : SecondCountableTopology (Quaternion ℝ) :=
    Quaternion.linearIsometryEquivTuple.isometry.isEmbedding.secondCountableTopology
  have emb : Topology.IsEmbedding (fun q : SU2 => (q : Quaternion ℝ)) :=
    Topology.IsEmbedding.subtypeVal
  exact emb.secondCountableTopology

/-- Half the fundamental trace in unit-quaternion coordinates. -/
def normalizedTrace (q : SU2) : ℝ := (q : Quaternion ℝ).re

theorem normSq_eq_one (q : SU2) : Quaternion.normSq (q : Quaternion ℝ) = 1 := by
  rw [Quaternion.normSq_def, unitary.mul_star_self_of_mem q.property, Quaternion.one_re]

/-- The two-dimensional complex representation of the unit quaternions. -/
def fundamental (q : SU2) : Matrix (Fin 2) (Fin 2) ℂ :=
  let u := q.val
  !![⟨u.re, u.imI⟩, ⟨u.imJ, u.imK⟩; ⟨-u.imJ, u.imK⟩, ⟨u.re, -u.imI⟩]

theorem fundamental_trace (q : SU2) :
    (fundamental q).trace = 2 * (normalizedTrace q : ℂ) := by
  rw [fundamental, Matrix.trace_fin_two_of]
  apply Complex.ext <;> simp [normalizedTrace, two_mul]

theorem fundamental_mul (p q : SU2) : fundamental (p * q) = fundamental p * fundamental q := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [fundamental, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem fundamental_mem (q : SU2) :
    fundamental q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h := normSq_eq_one q
  rw [Quaternion.normSq_def'] at h
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [fundamental, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Matrix.one_apply, Complex.star_def] <;> ring_nf <;> linarith
  · rw [fundamental, Matrix.det_fin_two_of]
    apply Complex.ext <;> simp <;> ring_nf
    linarith

theorem fundamental_injective : Function.Injective fundamental := by
  intro p q heq
  have h₁ := congrArg (fun A => A 0 0) heq
  have h₂ := congrArg (fun A => A 0 1) heq
  apply Subtype.ext
  exact Quaternion.ext (a := p.val) (b := q.val) (congrArg Complex.re h₁) (congrArg Complex.im h₁)
    (congrArg Complex.re h₂) (congrArg Complex.im h₂)

theorem fundamental_onto {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ q : SU2, fundamental q = A := by
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hA
  have hstar : star A = A.adjugate :=
    left_inv_eq_right_inv hu.1 (by rw [Matrix.mul_adjugate, hd, one_smul])
  have h₁ := congrArg (fun B => B 0 0) hstar
  have h₂ := congrArg (fun B => B 1 0) hstar
  simp [Matrix.star_apply, Matrix.adjugate_fin_two, Complex.star_def] at h₁ h₂
  let u : Quaternion ℝ := ⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩
  have hn : Quaternion.normSq u = 1 := by
    have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => (B 0 0).re) hu.2
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.star_def] at h
    rw [Quaternion.normSq_def']
    simp only [u]
    linarith
  have hunit : u ∈ unitary (Quaternion ℝ) := by
    simp [unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, hn]
  refine ⟨⟨u, hunit⟩, ?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [fundamental, u, ← h₁, ← neg_eq_iff_eq_neg.mpr h₂]

/-- The quaternion coordinates give precisely the special unitary matrices of size two. -/
def fundamentalEquiv : SU2 ≃* ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  let f : SU2 → ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    fun q => ⟨fundamental q, fundamental_mem q⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => fundamental_injective (congrArg Subtype.val h)
    · intro A
      obtain ⟨q, hq⟩ := fundamental_onto A.property
      exact ⟨q, Subtype.ext hq⟩
  exact { Equiv.ofBijective f hf with
    map_mul' := fun p q => Subtype.ext (fundamental_mul p q) }

theorem abs_normalizedTrace_le_one (q : SU2) : |normalizedTrace q| ≤ 1 := by
  have hnorm : ‖(q : Quaternion ℝ)‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, normSq_eq_one, Real.sqrt_one]
  simpa only [Quaternion.inner_def, star_one, mul_one, hnorm, norm_one, normalizedTrace]
    using abs_real_inner_le_norm (q : Quaternion ℝ) (1 : Quaternion ℝ)

theorem normalizedTrace_mul_comm (p q : SU2) :
    normalizedTrace (p * q) = normalizedTrace (q * p) := by
  change ((p : Quaternion ℝ) * (q : Quaternion ℝ)).re =
    ((q : Quaternion ℝ) * (p : Quaternion ℝ)).re
  simp only [Quaternion.mul_re, mul_comm]

theorem normalizedTrace_conj (g q : SU2) :
    normalizedTrace (g * q * g⁻¹) = normalizedTrace q := by
  rw [normalizedTrace_mul_comm (g * q) _, inv_mul_cancel_left]

/-- The lattice has n sites in each direction for positive n. -/
abbrev Vertex (n : ℕ) := ZMod n × ZMod n

/-- Each site stores exactly two positively oriented links. -/
abbrev Config (n : ℕ) := Vertex n → Fin 2 → SU2

abbrev Gauge (n : ℕ) := Vertex n → SU2

variable {n : ℕ}

def axis (i : Fin 2) : Vertex n :=
  if i = 0 then (1, 0) else (0, 1)

def gauge (g : Gauge n) (U : Config n) : Config n :=
  fun x i => g x * U x i * (g (x + axis i))⁻¹

/-- Path composition is allowed only at a common endpoint. -/
inductive Path {n : ℕ} : Vertex n → Vertex n → Type where
  | nil (x : Vertex n) : Path x x
  | edge (x : Vertex n) (i : Fin 2) : Path x (x + axis i)
  | rev {x y : Vertex n} : Path x y → Path y x
  | join {x y z : Vertex n} : Path x y → Path y z → Path x z

/-- Reversing a path inverts its parallel transport. -/
def holonomy (U : Config n) : {x y : Vertex n} → Path x y → SU2
  | _, _, .nil _ => 1
  | _, _, .edge x i => U x i
  | _, _, .rev p => (holonomy U p)⁻¹
  | _, _, .join p q => holonomy U p * holonomy U q

theorem holonomy_gauge (g : Gauge n) (U : Config n) {x y : Vertex n} (p : Path x y) :
    holonomy (gauge g U) p = g x * holonomy U p * (g y)⁻¹ := by
  induction p with
  | nil x => simp [holonomy]
  | edge x i => rfl
  | rev p ih => simp [holonomy, ih, mul_assoc]
  | join p q ihp ihq => simp [holonomy, ihp, ihq, mul_assoc]

/-- Continuity of the underlying quaternion is enough for the observable. -/
theorem continuous_holonomy {x y : Vertex n} (p : Path x y) :
    Continuous (fun U : Config n => (holonomy U p : Quaternion ℝ)) := by
  induction p with
  | nil x => exact continuous_const
  | edge x i => exact continuous_subtype_val.comp ((continuous_apply i).comp (continuous_apply x))
  | rev p ih => exact ih.star
  | join p q ihp ihq => exact ihp.mul ihq

theorem measurable_trace_holonomy {x y : Vertex n} (p : Path x y) :
    Measurable (fun U : Config n => normalizedTrace (holonomy U p)) := by
  haveI : Countable (ZMod n) := by
    cases n with
    | zero => change Countable ℤ; infer_instance
    | succ k => infer_instance
  exact (Quaternion.continuous_re.comp (continuous_holonomy p)).measurable

/-- A straight side consists of k individual links on this mesh. -/
def straight (x : Vertex n) (i : Fin 2) : (k : ℕ) → Path x (x + k • axis i)
  | 0 => by simpa using Path.nil x
  | k + 1 => by
    simpa only [succ_nsmul, add_assoc] using
      Path.join (straight x i k) (Path.edge (x + k • axis i) i)

/-- Traverse the bottom and right edges, then the top and left in reverse. -/
def rectangle (x : Vertex n) (width height : ℕ) : Path x x := by
  let east := width • axis (n := n) 0
  let north := height • axis (n := n) 1
  have p : Path x (x + east + north) :=
    .join (straight x 0 width) (straight (x + east) 1 height)
  have q : Path x (x + east + north) := by
    rw [add_right_comm x east north]
    exact .join (straight x 1 height) (straight (x + north) 0 width)
  exact .join p (.rev q)

/-- An insertion is a closed path and a strictly positive physical flow time. -/
structure Loop (n : ℕ) where
  base : Vertex n
  path : Path base base
  time : ℝ
  positive : 0 < time

/-- Positions and lengths are given in units of the initial mesh. -/
structure Rectangle where
  x : ℕ
  y : ℕ
  width : ℕ
  height : ℕ
  time : ℝ
  positive : 0 < time

/-- Refinement subdivides every side while keeping the physical flow time fixed. -/
def Rectangle.onMesh (n₀ j : ℕ) (r : Rectangle) : Loop (n₀ * 2^j) :=
  let base : Vertex (n₀ * 2^j) := (↑(r.x * 2^j), ↑(r.y * 2^j))
  ⟨base, rectangle base (r.width * 2^j) (r.height * 2^j), r.time, r.positive⟩

/-- A time parameter acts on the entire spatial configuration. -/
abbrev Flow (n : ℕ) := ℝ → Config n → Config n

def Equivariant (Φ : Flow n) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ (g : Gauge n) (U : Config n),
    Φ s (gauge g U) = gauge g (Φ s U)

def loopValue (Φ : Flow n) (ℓ : Loop n) (U : Config n) : ℝ :=
  normalizedTrace (holonomy (Φ ℓ.time U) ℓ.path)

theorem abs_loopValue_le_one (Φ : Flow n) (ℓ : Loop n) (U : Config n) :
    |loopValue Φ ℓ U| ≤ 1 :=
  abs_normalizedTrace_le_one _

theorem loopValue_gauge (Φ : Flow n) (hΦ : Equivariant Φ) (ℓ : Loop n)
    (g : Gauge n) (U : Config n) :
    loopValue Φ ℓ (gauge g U) = loopValue Φ ℓ U := by
  unfold loopValue
  rw [hΦ ℓ.time ℓ.positive, holonomy_gauge, normalizedTrace_conj]

/-- A list retains repeated loops and different flow times on the same initial slice. -/
def observable (Φ : Flow n) (loops : List (Loop n)) (U : Config n) : ℝ :=
  (loops.map (fun ℓ => loopValue Φ ℓ U)).prod

theorem abs_observable_le_one (Φ : Flow n) (loops : List (Loop n)) (U : Config n) :
    |observable Φ loops U| ≤ 1 := by
  induction loops with
  | nil => simp [observable]
  | cons ℓ loops ih =>
    change |loopValue Φ ℓ U * observable Φ loops U| ≤ 1
    rw [abs_mul]
    exact mul_le_one₀ (abs_loopValue_le_one Φ ℓ U) (abs_nonneg _) ih

theorem observable_gauge (Φ : Flow n) (hΦ : Equivariant Φ) (loops : List (Loop n))
    (g : Gauge n) (U : Config n) :
    observable Φ loops (gauge g U) = observable Φ loops U := by
  induction loops with
  | nil => rfl
  | cons ℓ loops ih =>
    change loopValue Φ ℓ (gauge g U) * observable Φ loops (gauge g U) =
      loopValue Φ ℓ U * observable Φ loops U
    rw [loopValue_gauge Φ hΦ, ih]

theorem measurable_observable (Φ : Flow n) (hΦ : ∀ s, Measurable (Φ s))
    (loops : List (Loop n)) : Measurable (observable Φ loops) := by
  induction loops with
  | nil => exact measurable_const
  | cons ℓ loops ih =>
    have h : Measurable (loopValue Φ ℓ) :=
      (measurable_trace_holonomy ℓ.path).comp (hΦ ℓ.time)
    exact h.mul ih

end KS.Wilson
