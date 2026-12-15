import KSRefinement.SlabFields

/-!
# From one-link oscillations to the collar comparison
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

namespace Fields
variable (P : Fields N)

def Oscillation (V : Config N) (J : ℕ) (D d s : ℝ) : Prop :=
  ∀ W ∈ domain V d, ∀ e Z, Bond.take e W Z ∈ domain V d →
    |P.p s (velocity V W) - P.p s (velocity V (Bond.take e W Z))| ≤ D ∧
      ∀ i ≤ J, |P.coeff V i s W - P.coeff V i s (Bond.take e W Z)| ≤ D*s^i

variable {P}

omit [NeZero N] in
theorem change_scaled (ha : 0 < a) (hg : 0 < G) (hd : 0 ≤ D)
    (ht : 0 < t) (hz : G*t ≤ 1) (hs : s = t/a)
    (x y : Angular N) (hp : |P.p s x - P.p s y| ≤ D)
    (hv : ∀ i ≤ J, |P.v i s x - P.v i s y| ≤ D*s^i) :
    (P.correction J G a t x - P.correction J G a t y) * (G*t) ≤
      D*s^2 + ((J:ℝ)+1)*D*(G*t) := by
  subst s
  have he : G*a*(t/a) = G*t := by field_simp; ring
  have h1 := sum_bound (F := fun i => P.v i (t/a) x - P.v i (t/a) y) hd
    (mul_pos hg ha) (div_pos ht ha) (he.trans_le hz) hv
  simp only [mul_sub,sum_sub_distrib] at h1
  unfold correction
  rw [add_sub_add_comm,← mul_sub,← mul_sub,add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h1)
    (mul_pos hg ht).le)
  rw [show -(G*a)⁻¹ * (t/a * (P.p (t/a) x - P.p (t/a) y)) * (G*t) =
      -(P.p (t/a) x - P.p (t/a) y) * (t/a)^2 by field_simp; ring]
  exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hp) (sq_nonneg _)

omit [NeZero N] in
theorem Oscillation.change (H : P.Oscillation V J D d (s/a))
    (ha : 0 < a) (hg : 0 < G) (hd : 0 ≤ D)
    (hs : s ∈ Ioo 0 t) (hz : G*t ≤ 1)
    (hc : D*(t/a)^2 + ((J:ℝ)+1)*D*(G*t) ≤ δ)
    (hw : W ∈ domain V d) (e : Link N) (Z : Config N)
    (hw' : Bond.take e W Z ∈ domain V d) :
    P.correction J G a s (velocity V W) - P.correction J G a s (velocity V (Bond.take e W Z))
      ≤ δ/(G*s) := by
  obtain ⟨hp,hv⟩ := H W hw e Z hw'
  have he := mul_le_mul_of_nonneg_left hs.2.le hg.le
  rw [le_div_iff₀ (mul_pos hg hs.1)]
  refine (change_scaled ha hg hd hs.1 (he.trans hz) rfl _ _ hp hv).trans (le_trans ?_ hc)
  have hh := hs.1
  have ht := hs.2.le
  gcongr

structure Bounds (P : Fields N) (V : Config N) (J : ℕ) (D d c : ℝ)
    (A : ℝ → Config N → ℝ) (Y : ℕ → ℝ → Config N → ℝ) : Prop extends
    P.Admissible V J A Y where
  transport : ∀ s ∈ Ioo 0 c, ∀ W ∈ domain V d,
    Slab.Transport (dataAt W (P.action V s) (A s) (fun i => P.coeff V i s)
      (fun i => Y i s)) J (Micro.edges N) s
  estimates : ∀ s ∈ Ioo 0 c, ∀ W ∈ domain V d,
    Pointwise (P.action V s) (fun i => P.coeff V i s) W J D s
  osc : ∀ s ∈ Ioo 0 c, P.Oscillation V J D d s

end Fields
end WKB
end KS.Microscopic
