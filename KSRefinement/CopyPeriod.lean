import KSRefinement.AlternatingCopy

/-!
# Distinct copies on the periodic lattice

Evenness of the number of supercells guarantees periodicity of the
orientation. For the converse direction, two congruent lower corners
that fit their supercells force the supercell indices to be congruent.
-/

noncomputable section
namespace KS.Tile
open Grid Cover Torus

variable {M L s : ℕ} {x y v w : Site}

theorem copy_congr (he : EvenSizes M L) (h : project M L x = project M L y)
    (s : ℕ) (v w : Site) : project (M*s) (L*s) (copy s v w x) =
      project (M*s) (L*s) (copy s v w y) := by
  apply mod_site.mpr
  intro i
  have hc := mod_site.mp h i
  have h₂ : (2:ℤ) ∣ x i-y i := dvd_trans (by rw [← he.twice]; exact dvd_mul_right _ _) hc
  have hm : x i % 2 = y i % 2 := by omega
  have hr := mul_dvd_mul_right hc (s:ℤ)
  rw [Grid.length_mul,Nat.cast_mul]
  simp only [copy,hm]
  split <;> convert hr using 1 <;> ring

theorem cell_unique {S a b p u x y : ℤ} (hs : 0 < S)
    (ha : u + S*x ≤ a) (ha' : a < u + S*(x+1))
    (hb : u + S*y ≤ b) (hb' : b < u + S*(y+1))
    (he : p*S ∣ a-b) : p ∣ x-y := by
  obtain ⟨q,hq⟩ := he
  refine ⟨q,?_⟩
  by_contra! h
  rcases lt_or_gt_of_ne h with h|h
  · have hh := mul_le_mul_of_nonneg_left (show x+1 ≤ p*q+y by omega) hs.le
    linarith only [hh,ha',hb,hq]
  have hh := mul_le_mul_of_nonneg_left (show p*q+y+1 ≤ x by omega) hs.le
  linarith only [hh,ha,hb',hq]

theorem Fits.unique (hw : Fits s v w) (hs : 0 < s)
    (h : project (M*s) (L*s) (copy s v w x) = project (M*s) (L*s) (copy s v w y)) :
    project M L x = project M L y := by
  apply mod_site.mpr
  intro i
  have he := mod_site.mp h i
  rw [Grid.length_mul,Nat.cast_mul] at he
  have ha := hw.locate x i
  have hb := hw.locate y i
  simp only [Pi.add_apply,Pi.smul_apply] at ha hb
  simp only [nsmul_eq_mul] at ha hb
  exact cell_unique (u := v i) (by positivity) ha.1 (by linarith only [ha.2])
    hb.1 (by linarith only [hb.2]) he

end KS.Tile
