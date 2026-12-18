import KSRefinement.CenterOrder

/-!
# Exact equality under changes of the representation of the classical terms

The symmetry of the coefficient relation allows the two charts to live
at different spatial weights. In particular, their quadratic reference
energies and stationary first variations agree near the origin.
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

def SameClassical (A : Interaction S) (B : Interaction W) (m : ℕ) : Prop :=
  ∀ d : Degree 5, d.ell = 0 →
    SameTensor Cover.radius S.μ W.μ (A.atRatio m d) (B.atRatio m d)

theorem same_sites (h : SameClassical A B m) (i : ℕ) :
    ∀ᶠ p in 𝓝 (0 : CubeData i k), ∀ z, Q.cubeSite m i z p = P.cubeSite m i z p := by
  filter_upwards [Q.field_germ P i] with p hp
  intro z
  change scaledRoot S.μ 0 (A.atRatio m) (site z) (Q.plantedField i p) =
    scaledRoot W.μ 0 (B.atRatio m) (site z) (P.plantedField i p)
  rw [hp,scaledRoot,scaledRoot]
  refine sum_congr rfl fun d _ => ?_
  by_cases he : d.ell = 0
  · rw [(h d he).density S.positive W.positive]
  rw [zero_pow he,zero_mul,zero_mul]

theorem same_energies (h : SameClassical A B m) (i : ℕ) :
    Q.cubeEnergy m i =ᶠ[𝓝 0] P.cubeEnergy m i := by
  filter_upwards [Q.same_sites P h i] with p hp
  change (∑ z, Q.cubeSite m i z p) + cubeNormal i k p =
    (∑ z, P.cubeSite m i z p) + cubeNormal i k p
  simp only [hp]

theorem reference_same {μ : ℝ} (hp : 0 < μ) (hl : μ ≤ S.μ) (m : ℕ) :
    SameClassical S.quadraticOnly (S.withWeight hp hl).quadraticOnly m := by
  intro d _
  by_cases hd : d.Gaussian
  · rw [principal_of_gaussian d hd]
    change SameTensor Cover.radius S.μ μ (S.quadraticOnly.atRatio m principal)
      ((S.withWeight hp hl).quadraticOnly.atRatio m principal)
    rw [principal_value,principal_value]
    have hh := reweight_same Cover.radius hl (S.quadratic m)
    rw [S.reweight_quadratic hp hl] at hh
    exact hh
  rw [Schedule.quadratic_at S.quadraticOnly,Schedule.quadratic_at (S.withWeight hp hl).quadraticOnly,
    ite_eq_right hd,ite_eq_right hd]
  exact SameTensor.zero _ _ _ _

def centeredGradient (m i : ℕ) (z : CubeSite i k) (x : LogField) :=
  fderiv ℝ (Q.cubeSite m i z) (Q.centerPair m i x)

theorem same_gradients (hA : A.Regular) (hB : B.Regular) (h : SameClassical A B m)
    (i : ℕ) (z : CubeSite i k) :
    Q.centeredGradient m i z =ᶠ[𝓝 0] P.centeredGradient m i z := by
  have hh : Q.cubeSite m i z =ᶠ[𝓝 0] P.cubeSite m i z :=
    (Q.same_sites P h i).mono fun _ he => he z
  filter_upwards [Q.same_center P hA hB (Q.same_energies P h i),
    (P.center_order hB m i).tendsto.eventually (hh.fderiv (𝕜 := ℝ))] with x hx hx'
  rw [centeredGradient,centeredGradient,hx,hx']

def correctedSite (m i : ℕ) (z : CubeSite i k) (x : LogField) :=
  Q.cubeSite m i z (Q.centerPair m i x) -
    (reference S k).centeredGradient m i z x
      (Q.centerPair m i x - (reference S k).centerPair m i x)

theorem corrected_sum (m i : ℕ) :
    Q.stationaryAssignment.approximant m 0 i =ᶠ[𝓝 0] fun x =>
      (2:ℝ)^k * collectAt (coarseRoot (i+1) (i+1) k) (fun z => Q.correctedSite m i z x) 0 := by
  let G := reference S k
  obtain ⟨s,hs,u,_,h⟩ := G.planted_sites S.quadratic_regular 1
  filter_upwards [(G.center_order S.quadratic_regular m i).tendsto.eventually
    (near_zero hs)] with x hx
  change (Q.compensated G S.quadratic_regular (reference_adequate S k)).outputRoot
    m (cubeInput i x) 0 0 = _
  rw [compensated_zero]
  congr 1
  apply congrArg (fun f => collectAt (coarseRoot (i+1) (i+1) k) f 0)
  funext z
  have hd : DifferentiableAt ℝ (G.cubeSite m i z) (x,G.cubeCenter m i x) :=
    (h m i z _ hx).smooth.differentiableAt (by simp)
  change _ - fderiv ℝ (fun w => G.cubeSite m i z (x,w)) (G.cubeCenter m i x)
    (Q.cubeCenter m i x - G.cubeCenter m i x) = _
  rw [slice_direction hd,correctedSite,centeredGradient,centerPair,centerPair,
    Prod.mk_sub_mk,sub_self]
  rfl

end KS.Tile.ShellChart
