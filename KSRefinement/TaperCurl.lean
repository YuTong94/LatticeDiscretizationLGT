import KSRefinement.TaperField

/-!
# Curvature of the tapered input for the Gaussian minimizer
-/
noncomputable section
namespace KS.Flat
open Axial Cube Cover Grid
open scoped Classical

variable {N T : ℕ} [NeZero N] [NeZero T] {U : Links} {z : Center N T} {R d δ : ℝ}

theorem TreePatch.curl (h : TreePatch z R d U) (hR : 1 ≤ R) (hd : 0 ≤ d)
    (hc : coordCost*d < logRadius) (hδ : 0 ≤ δ) (hu : Axial.Regular δ U)
    (x : Site) (i j l : Fin 3) :
    |angleCurl (taper z R U) x i j l| ≤
      (4*Axial.logCost*(4*d)^2+coordCost*δ) + 2*(1/R*(coordCost*d)) := by
  have hr := zero_lt_one.trans_le hR
  have hp := coordCost_nonneg
  have hl := Axial.logCost_pos
  have ht := h.angle hr hd hc
  by_cases hx : radialDistance z x < 3*R
  · have ha (i : Fin 3) : radialDistance z (step x i) < 4*R := by
      linarith only [hx,hR,(abs_le.mp (radius_step z x i)).2]
    have hb : FaceBox U x i j d :=
      ⟨h (x,i) (by dsimp; linarith),h (step x i,j) (ha i),
        h (step x j,i) (ha j),h (x,j) (by dsimp; linarith)⟩
    have he (i j : Fin 3) : |(taperWeight z R (step x i)-taperWeight z R x) *
        Cube.angle (U (step x i,j)) l| ≤ 1/R*(coordCost*d) := by
      rw [abs_mul,← Real.norm_eq_abs (Cube.angle _ _)]
      exact mul_le_mul (taper_step z hr x i)
        ((norm_le_pi_norm _ _).trans ((angle_le _).trans
          (mul_le_mul_of_nonneg_left (h (step x i,j) (ha i)) hp))) (norm_nonneg _) (by positivity)
    have hh := hb.linear (hu x i j) l
    have hw : |taperWeight z R x * angleCurl U x i j l| ≤
        4*Axial.logCost*(4*d)^2+coordCost*δ := by
      rw [abs_mul,abs_of_nonneg (taper_weight _ _ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (taper_weight _ _ _).2).trans hh
    have hm : angleCurl (taper z R U) x i j l = taperWeight z R x * angleCurl U x i j l +
        ((taperWeight z R (step x i)-taperWeight z R x) * Cube.angle (U (step x i,j)) l -
         (taperWeight z R (step x j)-taperWeight z R x) * Cube.angle (U (step x j,i)) l) := by
      simp only [angleCurl,ht]
      ring
    rw [hm,two_mul]
    exact (abs_add_le _ _).trans (add_le_add hw ((abs_sub _ _).trans (add_le_add (he i j) (he j i))))
  have ha (i : Fin 3) : taperWeight z R (step x i) = 0 :=
    taper_zero hr (by linarith only [hx,hR,(abs_le.mp (radius_step z x i)).1])
  have hb : taperWeight z R x = 0 := taper_zero hr (by linarith only [hx,hR])
  simp only [angleCurl,ht,ha,hb,zero_mul,add_zero,sub_zero,abs_zero]
  positivity

def patchCurlCost := 1+17*coordCost

theorem patchCurlCost_pos : 0 < patchCurlCost := by
  have := coordCost_nonneg
  unfold patchCurlCost
  positivity

theorem TreePatch.linear_input (h : TreePatch z R (8*R*δ) U) (hR : 1 ≤ R)
    (hc : coordCost*(8*R*δ) < logRadius) (hδ : 0 ≤ δ)
    (hd : 4*Axial.logCost*(4*(8*R*δ))^2 ≤ δ)
    (hp : Repeats N T U) (hu : Axial.Regular δ U) :
    ∀ f, |baseCurl (coarseAngles N T (taper z R U)) f| ≤ patchCurlCost*δ := by
  intro f
  rw [curl_angles (taper_repeats hp z R)]
  have hr := zero_lt_one.trans_le hR
  refine (h.curl hR (by positivity) hc hδ hu _ _ _ _).trans ?_
  have ht : 1/R*(coordCost*(8*R*δ)) = 8*coordCost*δ := by field_simp; ring
  rw [ht,patchCurlCost]
  linarith only [hd]

end KS.Flat
