import KSRefinement.AveragingBracketSum

/-!
# A coefficient bound closed under spatial smoothing

The area grows from p² to max(U,p)², while the maximum entry gains
the factor min(1,p/U)². Their product is unchanged. This permits
another smoothing after multiplying two rows.
-/
noncomputable section
namespace KS.Reconstruction.Averaging
open Finset Real
open scoped Classical
variable {X Y Z I J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
  {F : X → Y → ℝ} {G : Y → Z → ℝ} {r s c d a b : ℝ}
open KS.Tile.Route
variable {t p q C D H U V g h : ℝ}


structure Kernel (F : X → Y → ℝ) (t U H : ℝ) : Prop where
  mesh : 0 < t
  scale : 0 < U
  cost : 0 ≤ H
  row : Rows F H
  column : Cols F H
  entry : MaxEntry F (H*(t/U)^2)

structure Profile (F : X → Y → ℝ) (t p C g : ℝ) : Prop where
  mesh : 0 < t
  scale : 0 < p
  cost : 0 ≤ C
  attenuation : 0 ≤ g
  row : Rows F C
  column : Cols F (C*g^2*(p/t)^2)
  entry : MaxEntry F (C*g^2)

theorem profile_of_rows (ht : 0 < t) (hp : 0 < p) (hc : 0 ≤ C)
    (hr : Rows F C) (he : Cols F (C*(p/t)^2)) :
    Profile F t p C 1 := by
  refine ⟨ht,hp,hc,zero_le_one,hr,?_,?_⟩
  · simpa only [one_pow,mul_one] using he
  simpa only [one_pow,mul_one] using hr.maxEntry

theorem Profile.square (h : Profile F t p C g) (x : X) :
    Shell.squares (F x) ≤ (C*g)^2 :=
  (h.row.squares h.entry (mul_nonneg h.cost (sq_nonneg _)) x).trans_eq (by ring)

theorem Profile.smooth (a : Profile G t p C g) (k : Kernel F t U H) :
    Profile (compose F G) t (max U p) (H*C) (g * gain p U) := by
  have ht := k.mesh
  have hu := k.scale
  have hh := k.cost
  have hc := a.cost
  have hp := a.scale
  have ha := a.attenuation
  refine ⟨ht,lt_max_of_lt_left hu,mul_nonneg hh hc,
    mul_nonneg ha (gain_nonneg hp.le hu),k.row.compose a.row hc,?_,?_⟩
  · have he : H*(C*g^2*(p/t)^2) =
        H*C*(g * gain p U)^2 * (max U p/t)^2 := by
      rcases le_total U p with h|h
      · rw [max_eq_right h,gain,min_eq_left ((one_le_div hu).mpr h)]
        ring
      rw [max_eq_left h,gain,min_eq_right ((div_le_one hu).mpr h)]
      field_simp
      ring
    rw [← he]
    exact k.column.compose a.column hh
  rcases le_total U p with h|h
  · rw [gain,min_eq_left ((one_le_div hu).mpr h)]
    intro x z
    exact (a.entry.right k.row (by positivity) x z).trans_eq (by ring)
  rw [gain,min_eq_right ((div_le_one hu).mpr h)]
  intro x z
  apply (k.entry.left a.column (by positivity) x z).trans_eq
  field_simp
  ring

theorem Profile.tensor {P : X → I → ℝ} {Q : X → J → ℝ}
    (a : Profile P t p C g) (b : Profile Q t q D h) :
    Profile (tensor P Q) t p (C*D) (g*h) := by
  have hc := a.cost
  have hd := b.cost
  refine ⟨a.mesh,a.scale,mul_nonneg hc hd,mul_nonneg a.attenuation b.attenuation,
    a.row.tensor b.row hc,fun e => ?_,fun x e => ?_⟩
  · exact (a.column.tensor b.entry (by positivity) e).trans_eq (by ring)
  exact (a.entry.tensor b.entry (by positivity) x e).trans_eq (by ring)

end KS.Reconstruction.Averaging
