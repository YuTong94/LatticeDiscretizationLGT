import KSRefinement.InverseJet

/-!
# Higher derivative bounds from an implicit Jacobian formula

The estimates here use only the Jacobian as a function of the solution.
We use the same argument for the hard constraint and the inverse Morse map.
-/
noncomputable section
namespace KS
open Smooth Filter Topology Real
open scoped Matrix

namespace Decay
variable {E I J Z : Type} [PseudoMetricSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : I → Z} {q : J → Z} {x : E} {n : ℕ} {a : KernelCost} {C D : ℝ}
  {M : E → Matrix I J ℝ}

def KernelCost.finiteRange (D C : ℝ) (hc : 0 ≤ C) : KernelCost :=
  ⟨1,C * exp D,zero_lt_one,mul_nonneg hc (exp_pos _).le⟩

theorem MatrixJet.of_band (hb : ∀ᶠ y in 𝓝 x, Band p q D (M y)) (hc : 0 ≤ C)
    (h : ∀ i j, AtBound n (fun y => M y i j) x C) :
    MatrixJet n p q (KernelCost.finiteRange D C hc) M x := by
  intro i j
  by_cases hd : dist (p i) (q j) ≤ D
  · refine (h i j).mono ?_
    simp only [KernelCost.weight,KernelCost.finiteRange,mul_assoc,← exp_add]
    exact le_mul_of_one_le_right hc (one_le_exp_iff.mpr (by linarith))
  refine (AtBound.const (c := (0 : ℝ)) (x := x) (n := n)
    (by rw [norm_zero]; exact KernelCost.weight_nonneg _ _ _)).congr ?_
  filter_upwards [hb] with y hy
  exact by_contra fun hne => hd (hy _ _ hne)

theorem MatrixJet.freeze {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {z : F} (h : MatrixJet n p q a M x) :
    MatrixJet m p q a (fun _ : F => M x) z := fun i j => AtBound.const (h i j).value

theorem MatrixJet.identity [Fintype I] [DecidableEq I] (p : I → Z) (η : ℝ) (hη : 0 < η) :
    MatrixJet n p p ⟨η,1,hη,zero_le_one⟩ (fun _ : E => (1 : Matrix I I ℝ)) x :=
  MatrixJet.const (ExpRows.one p η)

variable [Fintype I] [DecidableEq I] [Fintype J] {V : VolumeProfile}
  {f : (I → ℝ) → J → ℝ} {y : I → ℝ}

theorem MatrixJet.jacobian_band
    (hf : AtBound (n+1) f y C)
    (hb : ∀ᶠ z in 𝓝 y, Band q p D (Flat.jacobian f z)) :
    MatrixJet n q p (KernelCost.finiteRange D C hf.nonneg) (Flat.jacobian f) y := by
  refine MatrixJet.of_band hb hf.nonneg fun i j => ?_
  exact (hf.fixedDir_le (Flat.unit_norm j).le).proj i

def KernelCost.implicitCost (a : KernelCost) (V : VolumeProfile) (C : ℝ) : ℕ → ℝ
  | 0 => C
  | n+1 =>
    let A := a.implicitCost V C n
    max C (2^n * (a.comp n A).mass V * 1)

theorem KernelCost.implicit_nonneg (a : KernelCost) (V : VolumeProfile) (n : ℕ)
    (hc : 0 ≤ C) : 0 ≤ a.implicitCost V C n := by
  cases n with
  | zero => exact hc
  | succ n => exact hc.trans (le_max_left ..)

theorem MatrixJet.implicit_bound {H : (J → ℝ) → Matrix J I ℝ}
    (h : MatrixJet n q p a H (f y)) (hp : V.Controls p)
    (hs : ContDiffAt ℝ n f y) (h0 : ‖f y‖ ≤ C)
    (hd : Flat.jacobian f =ᶠ[𝓝 y] H ∘ f) :
    AtBound n f y (a.implicitCost V C n) := by
  induction n with
  | zero => exact AtBound.zero (by simpa using hs) h0
  | succ n ih =>
    have hk := Nat.le_succ n
    have hg := ih (h.lower hk) (hs.of_le (by exact_mod_cast hk))
    have hj := ((h.lower hk).comp hg).congr hd
    have hpos := (a.comp n (a.implicitCost V C n)).mass_nonneg V
    rw [KernelCost.implicitCost]
    refine AtBound.succ hs h0 (by positivity) fun u hu => ?_
    simpa only [Flat.jacobian_apply,fixedDir] using!
      hj.mulVec (AtBound.const (x := y) hu) hp

end Decay
end KS
