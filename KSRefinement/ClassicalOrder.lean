import KSRefinement.CubeGerm

/-!
# Comparing classical terms below a given degree

The two charts may have different weights, radii, or interaction data.
Only the unweighted classical tensors in the indicated range are used
in the cancellation. The auxiliary quadratic normal energy drops out.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

open Rooted Iteration
open Cover (Component Site)
variable {W : Schedule} {B : Interaction W} (P : ShellChart B k) {i : ℕ}

local instance : Fintype (Degree 5) := Fintype.ofFinite _

def AgreeBelow (A : Interaction S) (B : Interaction W) (m n : ℕ) : Prop :=
  ∀ d : Degree 5, d.ell = 0 → d.k < n →
    SameTensor Cover.radius S.μ W.μ (A.atRatio m d) (B.atRatio m d)

theorem reference_below (A : Interaction S) (m : ℕ) :
    AgreeBelow A S.quadraticOnly m 3 := by
  intro d he hk
  have h : d.Gaussian := ⟨he,by have := d.minDeg; omega⟩
  rw [Schedule.quadratic_at A,ite_eq_left h]
  exact SameTensor.refl _ _ _

theorem site_order (m i : ℕ) (z : CubeSite i k) : Vanishes 2 (Q.cubeSite m i z) := by
  unfold cubeSite siteEnergy scaledRoot
  refine Vanishes.sum (u := fun d p => (0:ℝ)^d.ell *
    density S.μ (A.atRatio m d) (site z) (Q.plantedField i p)) fun d _ => ?_
  by_cases he : d.ell = 0
  · simp only [he,pow_zero,one_mul]
    exact (Q.density_order i _ S.positive _).lower d.minDeg
  simp only [zero_pow he,zero_mul]
  exact Vanishes.zero

theorem site_difference (h : AgreeBelow A B m n) (i : ℕ) (z : CubeSite i k) :
    Vanishes n (fun p => Q.cubeSite m i z p - P.cubeSite m i z p) := by
  let f (d : Degree 5) (p : CubeData i k) :=
    (0:ℝ)^d.ell * (density S.μ (A.atRatio m d) (site z) (Q.plantedField i p) -
      density W.μ (B.atRatio m d) (site z) (P.plantedField i p))
  have hh (d : Degree 5) : Vanishes n (f d) := by
    by_cases he : d.ell = 0
    · simp only [f,he,pow_zero,one_mul]
      by_cases hd : d.k < n
      · apply Vanishes.zero.congr
        filter_upwards [Q.field_germ P i] with p hp
        rw [hp,(h d he hd).density S.positive W.positive,sub_self]
      exact ((Q.density_order i _ S.positive _).sub (P.density_order i _ W.positive _)).lower
        (le_of_not_gt hd)
    simp only [f,zero_pow he,zero_mul]
    exact Vanishes.zero
  apply (Vanishes.sum (s := univ) (u := f) (fun d _ => hh d)).congr
  filter_upwards with p
  simp only [cubeSite,siteEnergy,scaledRoot,← sum_sub_distrib,f,mul_sub,plantedField]

theorem energy_difference (h : AgreeBelow A B m n) (i : ℕ) :
    Vanishes n (fun p => Q.cubeEnergy m i p - P.cubeEnergy m i p) := by
  apply (Vanishes.sum (s := univ) (u := fun z p => Q.cubeSite m i z p - P.cubeSite m i z p)
    (fun z _ => Q.site_difference P h i z)).congr
  filter_upwards with y
  change (∑ z, Q.cubeSite m i z y) + cubeNormal i k y -
    ((∑ z, P.cubeSite m i z y) + cubeNormal i k y) = _
  rw [add_sub_add_right_eq_sub,← sum_sub_distrib]

theorem energy_gradient_difference (hA : A.Regular) (hB : B.Regular)
    (h : AgreeBelow A B m (n+1)) (i : ℕ) :
    Vanishes n (fderiv ℝ (fun p => Q.cubeEnergy m i p - P.cubeEnergy m i p)) := by
  obtain ⟨s,hs,u,_,h₁⟩ := Q.cube_energy hA (n+1)
  obtain ⟨r,hr,v,_,h₂⟩ := P.cube_energy hB (n+1)
  apply (Q.energy_difference P h i).derivative (lt_min hs hr) (B := u i+v i)
  intro x hx
  exact (h₁ m i x (lt_min_iff.mp hx).1).sub (h₂ m i x (lt_min_iff.mp hx).2)

theorem site_gradient_difference (hA : A.Regular) (hB : B.Regular)
    (h : AgreeBelow A B m (n+1)) (i : ℕ) (z : CubeSite i k) :
    Vanishes n (fun p => fderiv ℝ (Q.cubeSite m i z) p - fderiv ℝ (P.cubeSite m i z) p) := by
  obtain ⟨s,hs,u,_,h₁⟩ := Q.planted_sites hA (n+1)
  obtain ⟨r,hr,v,_,h₂⟩ := P.planted_sites hB (n+1)
  have hh := (Q.site_difference P h i z).derivative (lt_min hs hr)
    (B := u i+v i) (fun x hx =>
      (h₁ m i z x (lt_min_iff.mp hx).1).sub (h₂ m i z x (lt_min_iff.mp hx).2))
  apply hh.congr
  filter_upwards [near_zero (E := CubeData i k) hs,near_zero hr] with y hy hy'
  exact (fderiv_sub ((h₁ m i z y hy).smooth.differentiableAt (by simp))
    ((h₂ m i z y hy').smooth.differentiableAt (by simp))).symm

end KS.Tile.ShellChart
