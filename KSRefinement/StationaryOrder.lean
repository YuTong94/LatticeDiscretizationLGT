import KSRefinement.StationaryGerm

/-!
# Cancellation in the individual classical assignments

After subtracting the reference first variation, moving the center
changes the individual site only at an order strictly higher than the
first altered classical degree. No summation over sites is needed.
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

theorem slope_order (hA : A.Regular) (m i : ℕ) (z : CubeSite i k) :
    Vanishes 1 (Q.centeredGradient m i z) := by
  obtain ⟨s,hs,u,_,h⟩ := Q.planted_sites hA 2
  exact ((Q.site_order m i z).derivative (n := 1) hs (h m i z)).comp (Q.center_order hA m i)

theorem correction_order (hA : A.Regular) (m i : ℕ) (z : CubeSite i k) :
    Vanishes 3 (fun x => Q.correctedSite m i z x - Q.cubeSite m i z (Q.centerPair m i x)) := by
  have hh := ((reference S k).slope_order S.quadratic_regular m i z).apply_map
    (Q.center_reference hA m i)
  apply (Vanishes.zero.sub hh).congr
  filter_upwards with x
  unfold correctedSite
  ring

theorem slope_gap (hA : A.Regular) (hB : B.Regular)
    (h : AgreeBelow A B m 3) (i : ℕ) (z : CubeSite i k) :
    Vanishes 2 (fun x => fderiv ℝ (Q.cubeSite m i z) (P.centerPair m i x) -
      (reference S k).centeredGradient m i z x) := by
  let G := reference S k
  have hG : S.quadraticOnly.Regular := S.quadratic_regular
  have hc : Vanishes 2 (fun x => P.centerPair m i x - G.centerPair m i x) := by
    apply ((Q.center_reference hA m i).sub (Q.center_difference P hA hB (n := 2) h i)).congr
    filter_upwards with x
    change P.centerPair m i x - G.centerPair m i x =
      Q.centerPair m i x - G.centerPair m i x - (Q.centerPair m i x - P.centerPair m i x)
    abel
  have h₁ := (Q.site_gradient_difference G hA hG (n := 2)
    (reference_below A m) i z).comp (P.center_order hB m i)
  obtain ⟨s,hs,u,_,hh⟩ := G.planted_sites hG 2
  have h₂ := Vanishes.shift hs (hh m i z) (P.center_order hB m i) (G.center_order hG m i) hc
  apply (h₁.add h₂).congr
  filter_upwards with x
  rw [sub_add_sub_cancel]
  rfl

theorem corrected_difference (hA : A.Regular) (hB : B.Regular)
    (hG : SameClassical S.quadraticOnly W.quadraticOnly m) (hn : 2 ≤ n)
    (h : AgreeBelow A B m (n+1)) (i : ℕ) (z : CubeSite i k) :
    Vanishes (n+1+1) (fun x => Q.correctedSite m i z x - P.correctedSite m i z x -
      (Q.cubeSite m i z (P.centerPair m i x) - P.cubeSite m i z (P.centerPair m i x))) := by
  let G := reference S k
  let F := reference W k
  have he := G.same_center F S.quadratic_regular W.quadratic_regular
    (G.same_energies F hG i)
  have hg := G.same_gradients F S.quadratic_regular W.quadratic_regular hG i z
  obtain ⟨s,hs,u,_,hh⟩ := Q.planted_sites hA 2
  have h₀ : AgreeBelow A B m 3 := fun d hd hd' => h d hd (by omega)
  have h₁ := Vanishes.corrected (L := G.centeredGradient m i z) hs (hh m i z)
    (Q.center_order hA m i) (P.center_order hB m i) (Q.center_difference P hA hB h i)
    hn (Q.slope_gap P hA hB h₀ i z)
  rw [show n+1+1 = 2+n by omega]
  apply h₁.congr
  filter_upwards [he,hg] with x hx hx'
  unfold correctedSite
  simp only [G,F] at hx hx'
  simp only [← hx,← hx',map_sub,G]
  ring

end KS.Tile.ShellChart
