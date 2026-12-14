import KSRefinement.SingleBoard

/-!
# Reflected copies inside supercells

Start with a tile of side 8 at w in the supercell based at v with
integer side s. Copy it by alternating reflections independently in
each coordinate. The resulting lower corners respect every reflection
in a supercell face, including faces away from the starting supercell.
-/

noncomputable section
namespace KS.Tile
open Cover Grid Torus

def copy (s : ℕ) (v w x : Site) : Site := fun i =>
  if x i % 2 = 0 then w i + (s:ℤ)*x i
  else 2*v i + (s:ℤ)*(x i+1) - w i - 8

def Fits (s : ℕ) (v w : Site) := ∀ i, v i ≤ w i ∧ w i + 8 ≤ v i + s

variable {s : ℕ} {v w x y : Site}

@[simp] theorem copy_zero (s : ℕ) (v w : Site) : copy s v w 0 = w := by
  funext i
  simp [copy]

theorem copy_box (s : ℕ) (v w x : Site) (P : Plane) :
    (P.placed v s).box 8 (copy s v w x) = copy s v w (P.box 1 x) := by
  funext i
  rw [Plane.box_apply]
  simp only [copy,Plane.placed,Plane.box_apply]
  by_cases hi : i = P.dir
  · subst i
    simp only [if_pos rfl]
    split_ifs <;> first | omega | ring
  simp only [if_neg hi]

theorem Fits.locate (h : Fits s v w) (x : Site) : Fits s (v+s • x) (copy s v w x) := by
  intro i
  have hh := h i
  simp only [Pi.add_apply,Pi.smul_apply,copy]
  rw [nsmul_eq_mul]
  split <;> constructor <;> linarith only [hh.1,hh.2]

theorem Fits.inside (h : Fits s v w) : cube w 0 8 ⊆ cube v 0 s := by
  intro z hz i
  have hh := h i
  have hj := hz i
  omega

theorem Fits.dilate (h : Fits s v w) (r : ℕ) : cube (r • w) 0 (8*(r:ℤ)) ⊆
    cube (r • v) 0 ((s*r:ℕ):ℤ) := by
  intro z hz i
  have hr := Int.natCast_nonneg r
  have hh := hz i
  simp only [Pi.smul_apply] at hh ⊢
  simp only [nsmul_eq_mul,Nat.cast_mul] at hh ⊢
  constructor <;> linarith only [hh.1,hh.2,mul_le_mul_of_nonneg_left (h i).1 hr,
    mul_le_mul_of_nonneg_left (h i).2 hr]

theorem Fits.fine (h : Fits s v w) (x : Site) (r : ℕ) :
    cube (r • copy s v w x) 0 (8*(r:ℤ)) ⊆ cube (r • v+(s*r) • x) 0 ((s*r:ℕ):ℤ) := by
  have he := (h.locate x).dilate r
  rw [smul_add,smul_comm r s,← mul_smul s r] at he
  exact he

theorem copy_same_phase (hs : 8 ∣ s) (hv : ∀ i, (4:ℤ) ∣ v i)
    (a : Phase) (t x : Site) : ∃ y, copy s v (origin a t) x = origin a y := by
  have hl : (8:ℤ) ∣ s := by exact_mod_cast hs
  have h (i : Fin 3) : ∃ y : ℤ, copy s v (origin a t) x i - 4*(a i).val = 8*y := by
    have h₀ := hv i
    have h₁ := dvd_mul_of_dvd_left hl (x i)
    have h₂ := dvd_mul_of_dvd_left hl (x i+1)
    change (8:ℤ) ∣ _
    simp only [copy,origin_apply]
    split <;> omega
  choose y hy using h
  refine ⟨y,?_⟩
  funext i
  rw [origin_apply]
  have := hy i
  omega

end KS.Tile
