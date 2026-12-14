import KSRefinement.TileCover

/-!
# Dissemination costs one plaquette per tile

The bases selected in the inner cubes remain distinct on the torus.
No independence or probability estimate enters this energy bound.
-/

noncomputable section
namespace KS.Tile
open Grid Cover Axial Finset
open scoped Classical

variable {N T : ℕ}

theorem coordinate_mod {n : ℕ} {x y : ℤ} (h : (x : ZMod (n*8)) = y) :
    (8:ℤ) ∣ x-y := by
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (x-y) (n*8)).mp (by
    rw [Int.cast_sub,h,sub_self])
  exact dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left 8 _) hh

theorem site_mod {x y : Site} (he : project (N*8) (T*8) x = project (N*8) (T*8) y)
    (i : Fin 3) : (8:ℤ) ∣ x i-y i := by
  fin_cases i
  · exact coordinate_mod (n := T) (congrArg Prod.fst he)
  · exact coordinate_mod (n := N) (congrArg (fun z => z.2.1) he)
  exact coordinate_mod (n := N) (congrArg (fun z => z.2.2) he)

variable [NeZero N] [NeZero T]

theorem distinct {x y : Site} {z w : Point N T} {a : Phase}
    (hx : x ∈ innerCube (corner a z)) (hy : y ∈ innerCube (corner a w))
    (he : project (N*8) (T*8) x = project (N*8) (T*8) y) : z = w := by
  have hd : x-y = 8 • (site z-site w) := by
    funext i
    have h₁ := hx i
    have h₂ := hy i
    have hh := site_mod he i
    simp only [corner,origin_apply] at h₁ h₂
    simp only [Pi.sub_apply,Pi.smul_apply]
    norm_num [nsmul_eq_mul]
    omega
  have hh := project_cancel (N := N) (T := T) (v := site z-site w) (s := 8)
    (by decide) (by rw [← hd,project_sub,he,sub_self])
  rwa [project_sub,project_site,project_site,sub_eq_zero] at hh

theorem disseminated {d : ℝ} {U : Links} (hu : Repeats (N*8) (T*8) U)
    {a : Phase} (h : ∀ z : Point N T, U ∈ bad d (corner a z)) :
    d * Fintype.card (Point N T) ≤ totalCost (N*8) (T*8) U := by
  have hh (z : Point N T) : ∃ x, x ∈ innerCube (corner a z) ∧ d ≤ siteCost U x := by
    obtain ⟨x,i,j,hs,he⟩ := h z
    exact ⟨x,hs.1,he.trans (cost_at _ _ _ _)⟩
  choose x hx he using hh
  let p := fun z => project (N*8) (T*8) (x z)
  have hp : Function.Injective p := fun z w hw => distinct (hx z) (hx w) hw
  calc
    _ = ∑ _ : Point N T, d := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ z, siteCost U (site (p z)) := sum_le_sum fun z _ =>
      (he z).trans_eq (hu.cost (project_site _).symm)
    _ = ∑ y ∈ univ.image p, siteCost U (site y) := by rw [sum_image hp.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => siteCost_nonneg _ _

end KS.Tile
