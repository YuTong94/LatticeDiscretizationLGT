import KSRefinement.Wilson
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Spatial Wilson energy and its dissipation

The spatial Wilson energy is the sum of one elementary loop term per vertex.
To differentiate on the product of unit spheres, extend path transport to
quaternion arrays by using quaternion conjugation on reversed paths. This gives
a polynomial extension even at zero. The intrinsic gradient uses orthogonal
projection onto the tangent space of each sphere.
-/

noncomputable section

namespace KS.Energy

open KS.Wilson
open scoped RealInnerProductSpace

abbrev Link (n : ℕ) := Vertex n × Fin 2
abbrev Ambient (n : ℕ) := PiLp 2 (fun _ : Link n => Quaternion ℝ)

variable {n : ℕ} [NeZero n]

/-- Each elementary square occurs once with its lower-left vertex as the base. -/
def energy (U : Config n) : ℝ :=
  ∑ x : Vertex n, (1 - normalizedTrace (holonomy U (rectangle x 1 1)))

theorem energy_gauge (g : Gauge n) (U : Config n) :
    energy (gauge g U) = energy U := by
  simp only [energy, holonomy_gauge, normalizedTrace_conj]

theorem energy_nonneg (U : Config n) : 0 ≤ energy U := by
  exact Finset.sum_nonneg fun _ _ =>
    sub_nonneg.mpr (le_trans (le_abs_self _) (abs_normalizedTrace_le_one _))

/-- Regard a link configuration as a point in a finite product of quaternion spaces. -/
def embed (U : Config n) : Ambient n :=
  (WithLp.equiv 2 _).symm (fun e : Link n => (U e.1 e.2 : Quaternion ℝ))

def transport (A : Ambient n) : {x y : Vertex n} → Path x y → Quaternion ℝ
  | _, _, .nil _ => 1
  | _, _, .edge x i => A (x, i)
  | _, _, .rev p => star (transport A p)
  | _, _, .join p q => transport A p * transport A q

omit [NeZero n] in
theorem transport_embed (U : Config n) {x y : Vertex n} (p : Path x y) :
    transport (embed U) p = (holonomy U p : Quaternion ℝ) := by
  induction p with
  | nil x => rfl
  | edge x i => rfl
  | rev p ih => rw [transport, ih]; rfl
  | join p q ihp ihq => rw [transport, ihp, ihq]; rfl

theorem differentiable_transport {x y : Vertex n} (p : Path x y) :
    Differentiable ℝ (fun A : Ambient n => transport A p) := by
  induction p with
  | nil x => exact differentiable_const _
  | edge x i =>
    exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Link n => Quaternion ℝ) (x, i)).differentiable
  | rev p ih =>
    have : StarModule ℝ (Quaternion ℝ) :=
      ⟨fun r q => by rw [star_trivial r]; exact Quaternion.star_smul r q⟩
    exact ih.star
  | join p q ihp ihq => exact ihp.mul ihq

def ambientEnergy (A : Ambient n) : ℝ :=
  ∑ x : Vertex n, (1 - (transport A (rectangle x 1 1)).re)

theorem ambientEnergy_embed (U : Config n) : ambientEnergy (embed U) = energy U := by
  simp only [ambientEnergy, energy, transport_embed, normalizedTrace]

theorem differentiable_ambientEnergy :
    Differentiable ℝ (ambientEnergy (n := n)) := by
  let re : Quaternion ℝ →L[ℝ] ℝ :=
    ⟨QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1), Quaternion.continuous_re⟩
  exact Differentiable.fun_sum (A := fun x (A : Ambient n) =>
    1 - (transport A (rectangle x 1 1)).re) fun x _ =>
      (differentiable_const _).sub (re.differentiable.comp (differentiable_transport (rectangle x 1 1)))

/-- Each tangent vector is orthogonal to the radial direction at every link. -/
def Tangent (U : Config n) (V : Ambient n) : Prop :=
  ∀ e : Link n, ⟪embed U e, V e⟫ = 0

def project (U : Config n) (V : Ambient n) : Ambient n :=
  (WithLp.equiv 2 _).symm fun e : Link n =>
    V e - ⟪embed U e, V e⟫ • embed U e

omit [NeZero n] in
theorem project_tangent (U : Config n) (V : Ambient n) : Tangent U (project U V) := by
  intro e
  change ⟪embed U e, V e - ⟪embed U e, V e⟫ • embed U e⟫ = 0
  have h : ⟪embed U e, embed U e⟫ = 1 :=
    (Quaternion.inner_self _).trans (normSq_eq_one (U e.1 e.2))
  rw [inner_sub_right, real_inner_smul_right, h, mul_one, sub_self]

theorem project_inner_tangent (U : Config n) (V W : Ambient n) (hW : Tangent U W) :
    ⟪project U V, W⟫ = ⟪V, W⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro e _
  change ⟪V e - ⟪embed U e, V e⟫ • embed U e, W e⟫ = ⟪V e, W e⟫
  rw [inner_sub_left, real_inner_smul_left, hW e, mul_zero, sub_zero]

/-- The product of Casimir metrics is four times the product of round metrics. -/
def casimir (V W : Ambient n) : ℝ := 4 * ⟪V, W⟫

/-- The Riesz representative of the ambient differential, before tangent projection. -/
def ambientGradient (U : Config n) : Ambient n :=
  (InnerProductSpace.toDual ℝ (Ambient n)).symm (fderiv ℝ ambientEnergy (embed U))

/-- Project to tangent directions and compensate for the factor four in the metric. -/
def gradient (U : Config n) : Ambient n :=
  (1 / 4 : ℝ) • project U (ambientGradient U)

theorem gradient_tangent (U : Config n) : Tangent U (gradient U) := by
  intro e
  change ⟪embed U e, (1 / 4 : ℝ) • project U (ambientGradient U) e⟫ = 0
  rw [real_inner_smul_right, project_tangent U (ambientGradient U) e, mul_zero]

/-- The constructed gradient represents the differential along every tangent vector. -/
theorem gradient_pairing (U : Config n) (V : Ambient n) (hV : Tangent U V) :
    fderiv ℝ ambientEnergy (embed U) V = casimir (gradient U) V := by
  unfold casimir gradient
  rw [real_inner_smul_left, project_inner_tangent U _ V hV]
  unfold ambientGradient
  rw [InnerProductSpace.toDual_symm_apply]
  ring

/-- The Wilson ODE in physical flow time on the nonnegative half-line. -/
structure Solves (a : ℝ) (Φ : Flow n) : Prop where
  positive : 0 < a
  initial : ∀ U, Φ 0 U = U
  ode : ∀ (U : Config n) (s : ℝ), 0 ≤ s →
    HasDerivWithinAt (fun t => embed (Φ t U))
      ((-(4 / a ^ 2)) • gradient (Φ s U)) (Set.Ici 0) s

variable {a : ℝ} {Φ : Flow n}

/-- The chain rule gives a signed derivative, including the right derivative at zero. -/
theorem energy_hasDerivWithinAt (h : Solves a Φ) (U : Config n) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => energy (Φ t U))
      (-(4 / a ^ 2) * (4 * ‖gradient (Φ s U)‖ ^ 2)) (Set.Ici 0) s := by
  have hd := (differentiable_ambientEnergy (embed (Φ s U))).hasFDerivAt
  have hc := hd.comp_hasDerivWithinAt s (h.ode U s hs)
  rw [map_smul, smul_eq_mul, gradient_pairing _ _ (gradient_tangent _),
    casimir, real_inner_self_eq_norm_sq] at hc
  exact hc.congr (fun t _ => (ambientEnergy_embed (Φ t U)).symm)
    (ambientEnergy_embed (Φ s U)).symm

/-- At a positive time dissipation is strict away from a critical configuration. -/
theorem deriv_energy_neg (h : Solves a Φ) (U : Config n) {s : ℝ} (hs : 0 < s)
    (hg : gradient (Φ s U) ≠ 0) : deriv (fun t => energy (Φ t U)) s < 0 := by
  have hd := (energy_hasDerivWithinAt h U hs.le).hasDerivAt (Ici_mem_nhds hs)
  rw [hd.deriv]
  have ha := h.positive
  have hn := norm_pos_iff.mpr hg
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

/-- Energy cannot increase along a solution of the lattice Wilson flow. -/
theorem energy_antitone (h : Solves a Φ) (U : Config n) :
    AntitoneOn (fun s => energy (Φ s U)) (Set.Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun s => -(4 / a ^ 2) * (4 * ‖gradient (Φ s U)‖ ^ 2))
    (convex_Ici (0 : ℝ)) ?_ ?_ ?_
  · exact fun _ hs => (energy_hasDerivWithinAt h U hs).continuousWithinAt
  · exact fun _ hs => (energy_hasDerivWithinAt h U (interior_subset hs)).mono interior_subset
  · intro s _
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

theorem energy_le_initial (h : Solves a Φ) (U : Config n) {s : ℝ} (hs : 0 ≤ s) :
    energy (Φ s U) ≤ energy U := by
  simpa only [h.initial] using energy_antitone h U (Set.self_mem_Ici) hs hs

end KS.Energy
