import KSRefinement.SlabQuadratic
import KSRefinement.Slab

/-!
# From physical logarithmic residuals to the transport calculation

Time in the jet is measured in spatial lattice units. Physical time
is a times this variable, and the dimensionless coupling is G times a.
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}

variable {f g : Config N → ℝ} {e : Link N} {j : Fin 3}

variable {h s δ b K D : ℝ} {J : ℕ} {E : Config N → ℝ} {u : ℕ → Config N → ℝ}

namespace WKB
variable {W V U : Config N}

variable {dE : Config N → ℝ} {du : ℕ → Config N → ℝ}

def dataAt (W : Config N) (E dE : Config N → ℝ) (u du : ℕ → Config N → ℝ) : Slab.Jet where
  potential := 4 * energy W
  timeE := dE W
  gradESq := pairing E E W
  lapE := lap E W
  T i := du i W + pairing E (u i) W
  lap i := lap (u i) W
  G i k := pairing (u i) (u k) W

def slope (J : ℕ) (h s : ℝ) (dE : Config N → ℝ) (du : ℕ → Config N → ℝ) :=
  series J h (-(Collar.dimension N/2)/s) dE du

theorem dim (N : ℕ) [NeZero N] : Collar.dimension N = 3 * (Micro.edges N:ℝ) := by
  simp [Collar.dimension,Micro.edges,mul_comm]

theorem dimensionless (hE : Regular E) (hu : ∀ i ≤ J, Regular (u i)) (hh : 0 < h)
    (s c : ℝ) (W : Config N) (dE : Config N → ℝ) (du : ℕ → Config N → ℝ) :
    let L := series J h c E u
    slope J h s dE du W + (4 * energy W)/h - h/2 * (lap L W + pairing L L W) =
    Slab.residual (dataAt W E dE u du) J (Micro.edges N) h s := by
  dsimp only
  rw [lap_series hE hu,square_series hE hu]
  have hm (F : ℕ → ℝ) : (∑ i ∈ range (J+1), h^(i+1) * F i) =
      h * ∑ i ∈ range (J+1), h^i * F i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [pow_succ',mul_assoc]
  have hm' (F : ℕ → ℕ → ℝ) :
      (∑ i ∈ range (J+1), ∑ k ∈ range (J+1), h^(i+k+1) * F i k) =
      h * ∑ i ∈ range (J+1), ∑ k ∈ range (J+1), h^(i+k) * F i k := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [pow_succ',mul_assoc]
  unfold slope series terms Slab.residual
  dsimp only [dataAt]
  rw [dim,hm (fun i => lap (u i) W),hm' (fun i k => pairing (u i) (u k) W)]
  simp only [mul_add,sum_add_distrib]
  have hi := mul_inv_cancel₀ hh.ne'
  have hi' : h * h⁻¹^2 = h⁻¹ := by rw [sq,← mul_assoc,hi,one_mul]
  ring_nf
  simp only [hi',hi]
  ring

theorem physical (hg : 0 < G) (ha : 0 < a) (L Y : Config N → ℝ) (W : Config N) :
    logarithmic G a L (fun X => Y X / a) W =
      (Y W + (4 * energy W)/(G*a) - (G*a)/2 * (lap L W + pairing L L W))/a := by
  unfold logarithmic Hamiltonian.Poly.potential
  field_simp
  ring

theorem interior (hE : Regular E) (hu : ∀ i ≤ J, Regular (u i))
    (hg : 0 < G) (ha : 0 < a) (hC : 0 ≤ C) (hs : 0 < s) (hst : s ≤ t/a) (ht : G*t ≤ 1)
    (H : Slab.Transport (dataAt W E dE u du) J (Micro.edges N) s)
    (L : Slab.LocalBounds (dataAt W E dE u du) J (Micro.edges N) C s) (c : ℝ) :
    |logarithmic G a (series J (G*a) c E u)
      (fun X => slope J (G*a) s dE du X / a) W| ≤
      (Micro.edges N:ℝ) * (Slab.residualConstant J C * G * (G*t)^J) := by
  have hh := mul_pos hg ha
  have he : G*a*s ≤ G*t := by
    rw [mul_assoc,mul_comm a]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).mp hst) hg.le
  rw [physical hg ha,dimensionless hE hu hh,abs_div,abs_of_pos ha]
  refine (div_le_div_of_nonneg_right (Slab.residual_bound H L hC hh.le hs.le (he.trans ht)) ha.le).trans ?_
  have hn : 0 ≤ Slab.residualConstant J C := by unfold Slab.residualConstant; positivity
  calc _ = (Micro.edges N:ℝ) * (Slab.residualConstant J C * G * (G*a*s)^J) := by
            rw [pow_succ,mul_pow (G*a)]
            field_simp
            ring
       _ ≤ _ := by gcongr

end WKB
end KS.Microscopic
