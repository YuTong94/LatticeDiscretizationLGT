import KSRefinement.TreePolynomial

/-!
# Plaquette control in the nonlinear tree gauge

In the tree frame each vertical plaquette is the difference of two
parallel links. Summing downwards to the reference face, then along
that face, proves the maximal-coordinate bound even on a periodic
lift with arbitrary holonomies.
-/

noncomputable section
namespace KS.Axial
open Wilson Cover

def gap (q : SU2) := ‖(q:Q)-1‖

@[simp] theorem gap_one : gap 1 = 0 := by change ‖(1:Q)-1‖ = 0; simp

theorem gap_conj (g q : SU2) : gap (g*q*g⁻¹) = gap q := by
  simpa only [gap,Submonoid.coe_mul,Unitary.coe_inv,adj] using adj_dist g (q:Q)

theorem gap_ratio (p q : SU2) : gap (p*q⁻¹) = ‖(p:Q)-(q:Q)‖ := by
  have he : (p:Q) * (q:Q)⁻¹ - 1 = ((p:Q)-q) * (q:Q)⁻¹ := by
    rw [sub_mul,mul_inv_cancel₀ (unit_ne q)]
  rw [gap,Submonoid.coe_mul,Unitary.coe_inv,he,norm_mul,norm_inv,unit_norm,inv_one,mul_one]

theorem gap_diff (p q : SU2) : |gap p - gap q| ≤ gap (p*q⁻¹) := by
  rw [gap_ratio]
  simpa only [sub_sub_sub_cancel_right] using! abs_norm_sub_norm_le ((p:Q)-1) ((q:Q)-1)

def face (U : Links) (x : Site) (i j : Fin 3) :=
  U (x,i) * U (step x i,j) * (U (step x j,i))⁻¹ * (U (x,j))⁻¹

theorem face_gauge (g : Frame) (U : Links) (x : Site) (i j : Fin 3) :
    face (gauge g U) x i j = g x * face U x i j * (g x)⁻¹ := by
  have he : step (step x i) j = step (step x j) i := by
    rw [step,step,step,step,add_right_comm]
  simp only [face,gauge,he]
  group

def Regular (δ : ℝ) (U : Links) := ∀ x i j, gap (face U x i j) ≤ δ

variable {δ : ℝ} {U : Links}

theorem Regular.gauge (h : Regular δ U) (g : Frame) : Regular δ (gauge g U) := by
  intro x i j
  rw [face_gauge,gap_conj]
  exact h x i j

theorem loop_face (z : Site) (U : Links) (x : Site) (i j : Fin 3) :
    face (loop z U) x i j = face (gauge (treeFrame z U) U) (z+x) i j := by
  simp only [face,← tree_gauge,shift_apply,shift_step]

theorem Regular.tree_field (h : Regular δ U) (z : Site) : Regular δ (loop z U) := by
  intro x i j
  rw [loop_face]
  exact h.gauge _ _ _ _

theorem Regular.change (h : Regular δ U) (z x : Site) (i j : Fin 3)
    (hx : onTree (x,j)) (hy : onTree (step x i,j)) :
    |gap (loop z U (step x j,i)) - gap (loop z U (x,i))| ≤ δ := by
  have hh := h.tree_field z x i j
  rw [face,tree_identity hx,tree_identity hy,inv_one,mul_one,mul_one] at hh
  rw [abs_sub_comm]
  exact (gap_diff _ _).trans hh

theorem strip {f : ℤ → ℝ} (a : ℤ) (h : ∀ i, |f (i+1)-f i| ≤ δ) :
    f a ≤ f 0 + a.natAbs * δ := by
  have hh := (abs_line a (fun i => f (i+1)-f i)).trans
    (Finset.sum_le_sum (s := Cover.segment a) (fun i _ => h i))
  rw [line_diff,Finset.sum_const,card_segment,nsmul_eq_mul] at hh
  linarith only [(abs_le.mp hh).2]

theorem Regular.vertical (h : Regular δ U) (z : Site) (a b c : ℤ) (i : Fin 3) :
    gap (loop z U (point a b c,i)) ≤ gap (loop z U (point a b 0,i)) + c.natAbs * δ := by
  apply strip (f := fun k => gap (loop z U (point a b k,i)))
  intro j
  simpa only [step2] using h.change z (point a b j) i 2 (Or.inl rfl) (Or.inl rfl)

theorem Regular.horizontal (h : Regular δ U) (z : Site) (a b : ℤ) :
    gap (loop z U (point a b 0,0)) ≤ b.natAbs * δ := by
  have hh := strip (δ := δ) (f := fun k => gap (loop z U (point a k 0,0))) b (by
    intro j
    simpa only [step1] using h.change z (point a j 0) 0 1 (Or.inr (Or.inl ⟨rfl,rfl⟩))
      (by rw [step0]; exact Or.inr (Or.inl ⟨rfl,rfl⟩)))
  have ht : onTree (point a 0 0,0) := Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
  simpa only [tree_identity ht,gap_one,zero_add] using hh

theorem Regular.tree (h : Regular δ U) (hn : 0 ≤ δ) (z : Site) (e : Edge) :
    gap (loop z U e) ≤ 2 * (edgeRadius e : ℝ) * δ := by
  rcases e with ⟨x,i⟩
  change gap (loop z U (x,i)) ≤ 2 * (size x : ℝ) * δ
  have hv := h.vertical z (x 0) (x 1) (x 2) i
  rw [point_eta] at hv
  have hl (j : Fin 3) := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (coord_le x j)) hn
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · linarith only [hv,h.horizontal z (x 0) (x 1),hl 1,hl 2]
  · have ht : onTree (point (x 0) (x 1) 0,1) := Or.inr (Or.inl ⟨rfl,rfl⟩)
    rw [tree_identity ht,gap_one,zero_add] at hv
    linarith only [hv,hl 2,mul_nonneg (Nat.cast_nonneg (α := ℝ) (size x)) hn]
  rw [tree_identity (show onTree (x,2) from Or.inl rfl),gap_one]
  positivity

end KS.Axial
