import KSRefinement.DerivativeEnvelope
import KSRefinement.TreePolynomial

/-!
# Fréchet derivatives of rooted words

The parameter space can contain all links of a torus. Each occurrence of a
letter costs its rate, including on a path that wraps around the torus.
-/
noncomputable section
namespace KS.Smooth
open Axial Wilson Cover Finset

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Letter (n : ℕ) (u : E → SU2) (a : ℝ) :=
  Bound n (fun y => (u y : Q)) 1 a

def Controlled (n : ℕ) (U : E → Links) (a : ℝ) :=
  ∀ e, Letter n (fun y => U y e) a

variable {n : ℕ} {a b : ℝ} {u v : E → SU2} {U : E → Links}

theorem Letter.const (n : ℕ) (g : SU2) : Letter n (fun _ : E => g) 0 := by
  simpa only [unit_norm, Letter] using Bound.const (E := E) n (g : Q)

theorem Letter.mono (hu : Letter n u a) (hab : a ≤ b) : Letter n u b :=
  Bound.mono hu le_rfl hab

theorem Letter.mul (hu : Letter n u a) (hv : Letter n v b) :
    Letter n (fun y => u y * v y) (a+b) := by
  have h := Bound.mul hu hv
  rw [one_mul] at h
  exact h

theorem Letter.inv (hu : Letter n u a) : Letter n (fun y => (u y)⁻¹) a := by
  let L : Q →ₗᵢ[ℝ] Q := ⟨inverse.toLinearMap,fun q => norm_star q⟩
  unfold Letter at hu
  refine ⟨zero_le_one,hu.rate,inverse.contDiff.comp hu.smooth,fun j hj y => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left hu.smooth.contDiffAt
    (i := j) (by exact_mod_cast hj)).trans_le (hu.estimate j hj y)

theorem Controlled.rate (h : Controlled n U a) : 0 ≤ a :=
  Bound.rate (h (0,0))

theorem Controlled.walk (h : Controlled n U a) (f : ℤ → Edge) (m : ℤ) :
    Letter n (fun y => Axial.walk m (fun i => U y (f i))) (m.natAbs*a) := by
  refine Int.inductionOn' m 0 ?_ ?_ ?_
  · simpa only [walk_zero, Int.natAbs_zero, Nat.cast_zero, zero_mul] using
      Letter.const (E := E) n 1
  · intro i hi ih
    simp only [walk_succ, show (i+1).natAbs = i.natAbs + 1 by omega, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    exact ih.mul (h _)
  intro i hi ih
  simp only [walk_pred, show (i-1).natAbs = i.natAbs + 1 by omega, Nat.cast_add,
    Nat.cast_one, add_mul, one_mul]
  exact ih.mul (h _).inv

theorem Controlled.path (h : Controlled n U a) (z x : Site) :
    Letter n (fun y => Axial.path z (U y) x) (3*size x*a) := by
  have hc (i : Fin 3) : ((x i).natAbs:ℝ) ≤ size x := Nat.cast_le.mpr (coord_le x i)
  refine (((h.walk (fun i => (z + point i 0 0,0)) (x 0)).mul
    (h.walk (fun i => (z + point (x 0) i 0,1)) (x 1))).mul
    (h.walk (fun i => (z + point (x 0) (x 1) i,2)) (x 2))).mono ?_
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hc 0,hc 1,hc 2]) h.rate

theorem Controlled.loop (h : Controlled n U a) (z : Site) (e : Edge) :
    Letter n (fun y => Axial.loop z (U y) e) (6*(1+(edgeRadius e:ℝ))*a) := by
  have hs : (size (step e.1 e.2):ℝ) ≤ size e.1 + (1:ℝ) := by exact_mod_cast step_size e.1 e.2
  refine (((h.path z e.1).mul (h (shift z e))).mul (h.path z (step e.1 e.2)).inv).mono ?_
  rw [← add_one_mul, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ h.rate
  unfold edgeRadius
  linarith only [hs,Nat.cast_nonneg (α := ℝ) (size e.1)]

theorem color_bound (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {U : E → Links} {a : ℝ}, Controlled n U a → ∀ z e,
        Bound n (fun y => color z e (U y)) B (6*(1+(radius e:ℝ))*a) := by
  choose b hb h using fun i => compact_bounds (isCompact_closedBall (0:Q) 1) (component_smooth i n)
  have h₀ (i) := zero_le_one.trans (hb i)
  have he (i) := single_le_sum (fun j _ => h₀ j) (mem_univ i)
  refine ⟨n.factorial * ∑ i, b i, one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos n) ((hb 0).trans (he 0)),?_⟩
  intro D _ _ V c hv z e
  refine Bound.comp (hv.loop z e.1) (component_smooth e.2 n) (sum_nonneg fun i _ => h₀ i)
    (fun i hi y => (h e.2 i hi _ ?_).trans (he _))
  rw [Metric.mem_closedBall, dist_zero_right, unit_norm]

end KS.Smooth
