import KSRefinement.TileEvent

/-!
# Plaquette cost under affine coordinate reflections

A reflected square is based at the coordinatewise lower corner of its
image. Changing the starting vertex conjugates its holonomy, and an
odd number of reflected directions also inverts it.
-/

noncomputable section
namespace KS.Tile
open Cover Axial Binary Grid

theorem commute (x : Site) (i j : Fin 3) : step (step x i) j = step (step x j) i :=
  add_right_comm _ _ _

def lower (s : Signs) (x : Site) (i j : Fin 3) : Site :=
  if s i then
    if s j then mirror s (step (step x i) j) else mirror s (step x i)
  else if s j then mirror s (step x j) else mirror s x

theorem cost_mirror (s : Signs) (U : Links) (x : Site) (i j : Fin 3) :
    cost (face (reverse s U) x i j) = cost (face U (lower s x i j) i j) := by
  cases hi : s i <;> cases hj : s j
  · simp only [lower,hi,hj,Bool.false_eq_true,ite_false,face,reverse,mirror_step _ hi,mirror_step _ hj]
  · let y := mirror s (step x j)
    have he : face (reverse s U) x i j =
        (U (y,j))⁻¹ * (face U y i j)⁻¹ * ((U (y,j))⁻¹)⁻¹ := by
      unfold y
      simp only [face,reverse,hi,hj,Bool.false_eq_true,ite_false,ite_true,commute x i j,
        mirror_step _ hi,mirror_back x hj]
      group
    rw [he,cost_conj,cost_inv]
    simp [lower,hi,hj,y]
  · let y := mirror s (step x i)
    have he : face (reverse s U) x i j =
        (U (y,i))⁻¹ * (face U y i j)⁻¹ * ((U (y,i))⁻¹)⁻¹ := by
      unfold y
      simp only [face,reverse,hi,hj,Bool.false_eq_true,ite_false,ite_true,commute x j i,
        mirror_step _ hj,mirror_back x hi]
      group
    rw [he,cost_conj,cost_inv]
    simp [lower,hi,hj,y]
  let y := mirror s (step (step x i) j)
  let g := (U (y,i) * U (step y i,j))⁻¹
  have h₁ : step y i = mirror s (step x j) := by
    rw [show y = mirror s (step (step x i) j) from rfl,commute x i j,mirror_back _ hi]
  have h₂ : step y j = mirror s (step x i) := mirror_back _ hj
  have he : face (reverse s U) x i j = g * face U y i j * g⁻¹ := by
    unfold g
    simp only [face,reverse,hi,hj,ite_true,h₁,h₂]
    unfold y
    rw [commute x j i]
    group
  rw [he,cost_conj]
  simp [lower,hi,hj,y]

def bias (s : Signs) (b : ℤ) : Site := fun i => if s i then b else 0

def image (s : Signs) (v c : Site) (b : ℤ) := v + mirror s c - bias s b

theorem image_add (s : Signs) (v c : Site) (b : ℤ) :
    v + image s 0 c b = image s v c b := by
  simp [image,add_sub_assoc]

theorem image_cube {x c : Site} {l r : ℤ} (s : Signs) (v : Site) (h : x ∈ cube c l r) :
    v + mirror s x ∈ cube (image s v c (l+r)) l r := by
  intro i
  have hh := h i
  simp only [image,Pi.add_apply,Pi.sub_apply,bias,mirror,sign]
  split <;> omega

theorem square_image (s : Signs) {x c : Site} {i j : Fin 3}
    (h : Square (innerCube c) x i j) :
    Square (innerCube (image s 0 c 8)) (lower s x i j) i j := by
  have hm {z} (hz : z ∈ innerCube c) : mirror s z ∈ innerCube (image s 0 c 8) :=
    by simpa only [zero_add,show (2:ℤ)+6 = 8 by decide] using! image_cube s 0 hz
  obtain ⟨h₀,hi,hj,hij⟩ := h
  have hji : step (step x j) i ∈ innerCube c := by rw [commute]; exact hij
  cases hsi : s i <;> cases hsj : s j
  · simp only [lower,hsi,hsj,Bool.false_eq_true,ite_false,Square,← mirror_step _ hsi,
      ← mirror_step _ hsj]
    exact ⟨hm h₀,hm hi,hm hj,hm hij⟩
  · simp only [lower,hsi,hsj,Bool.false_eq_true,ite_false,ite_true,Square,mirror_back _ hsj]
    rw [← mirror_step _ hsi,commute x j i,mirror_back _ hsj]
    exact ⟨hm hj,hm hij,hm h₀,hm hi⟩
  · simp only [lower,hsi,hsj,Bool.false_eq_true,ite_false,ite_true,Square,mirror_back _ hsi,
      ← mirror_step _ hsj]
    exact ⟨hm hi,hm h₀,hm hij,hm hj⟩
  have he : step (mirror s (step (step x i) j)) i = mirror s (step x j) := by
    rw [commute x i j,mirror_back _ hsi]
  simp only [lower,hsi,hsj,ite_true,Square,he,mirror_back _ hsj]
  exact ⟨hm hij,hm hj,hm hi,hm h₀⟩

theorem bad_act {s : Signs} {v c : Site} {d : ℝ} {U : Links} (h : act s v U ∈ bad d c) :
    U ∈ bad d (image s v c 8) := by
  obtain ⟨x,i,j,hs,he⟩ := h
  rw [act,cost_mirror,translate_face] at he
  rw [← image_add]
  exact ⟨_,i,j,(square_image s hs).add v,he⟩

end KS.Tile
